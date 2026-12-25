package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// The path of an alias through the nodes of the heap (alias.go). q := &p.next.n is
// p.next.n only while p.next is the same node. Another pointer to the node of p can
// write p.next, also in a called function. So the root of the place and its steps
// do not tell which write changes the path, and the check compares fields.

// pathFields gives the fields of nodes that the place of the alias a depends on: for
// &p.next.n the field next, and for &p.xs[i] the field xs.
func (t *translator) pathFields(a *alias) []nodeField {
	if a.kind == aliasPtr {
		return t.nodeFieldsIn(a.place)
	}
	for e := ast.Unparen(a.place); ; {
		switch x := e.(type) {
		case *ast.SelectorExpr:
			if ty := t.typeOf(x.X); ty != nil {
				if _, ok := ty.Underlying().(*types.Pointer); ok {
					return t.nodeFieldsIn(x.X)
				}
			}
			e = ast.Unparen(x.X)
		case *ast.StarExpr:
			return t.nodeFieldsIn(x.X)
		case *ast.IndexExpr:
			return t.nodeFieldsIn(x.X)
		case *ast.SliceExpr:
			return t.nodeFieldsIn(x.X)
		default:
			return nil
		}
	}
}

// nodeField is a field of a //lean:heap type, or "*" for the whole node.
type nodeField struct {
	of   *types.TypeName
	name string
}

// nodeFieldsIn gives the fields of nodes that n names.
func (t *translator) nodeFieldsIn(n ast.Node) []nodeField {
	var out []nodeField
	ast.Inspect(n, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.SelectorExpr:
			if tn := heapPtrElem(t.typeOf(x.X)); tn != nil {
				out = append(out, nodeField{tn.Obj(), x.Sel.Name})
			}
		case *ast.StarExpr:
			if tn := heapPtrElem(t.typeOf(x.X)); tn != nil {
				out = append(out, nodeField{tn.Obj(), "*"})
			}
		}
		return true
	})
	return out
}

// writesPath tells if the write of the place l can change one of the fields. A write
// of an element that holds no memory and no node leaves the slice where it is.
func (t *translator) writesPath(l ast.Expr, fields []nodeField) bool {
	l = ast.Unparen(l)
	if x, ok := l.(*ast.IndexExpr); ok {
		if ty := t.typeOf(x); ty != nil && !mayShare(ty) && len(heapReach(ty, map[types.Type]bool{})) == 0 {
			return false
		}
	}
	tn, name := t.heapWriteTarget(l)
	for _, f := range fields {
		if tn == f.of && (name == f.name || name == "*" || f.name == "*") {
			return true
		}
	}
	return false
}

// callWritesPath tells if a call of fn can change one of the fields. It runs before
// findHeapEffects, so it looks at the code of fn and of the functions that fn names.
func (t *translator) callWritesPath(fn *types.Func, fields []nodeField) bool {
	if len(fields) == 0 {
		return false
	}
	for _, f := range fields {
		if f.of.Pkg() != t.pkg {
			return true // the code of the other package is not here
		}
	}
	seen := map[*types.Func]bool{}
	var visit func(fn *types.Func) bool
	visit = func(fn *types.Func) bool {
		fd := t.declOf(fn)
		if seen[fn] || fd == nil || fd.Body == nil {
			return false
		}
		seen[fn] = true
		if docHas(fd.Doc, "//lean:trusted") {
			// It can give a node to the library.
			for _, p := range allParams(fn.Type().(*types.Signature)) {
				for _, tn := range heapReach(p.Type(), map[types.Type]bool{}) {
					for _, f := range fields {
						if f.of == tn {
							return true
						}
					}
				}
			}
		}
		found := false
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			var ls []ast.Expr
			switch n := n.(type) {
			case *ast.CallExpr:
				// delete(p.m, k), clear(p.m) and copy(p.a[:], v).
				if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) > 0 {
					if b, ok := t.info.Uses[id].(*types.Builtin); ok {
						switch b.Name() {
						case "delete", "clear", "copy":
							ls = n.Args[:1]
						}
					}
				}
			case *ast.AssignStmt:
				ls = n.Lhs
			case *ast.IncDecStmt:
				ls = []ast.Expr{n.X}
			case *ast.RangeStmt:
				ls = []ast.Expr{n.Key, n.Value}
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					ls = []ast.Expr{n.X}
				}
			case *ast.SelectorExpr:
				// p.c.set() with a pointer receiver writes p.c.
				if s := t.info.Selections[n]; s != nil && s.Kind() == types.MethodVal {
					ls = []ast.Expr{n.X}
				}
			case *ast.Ident:
				if f, ok := t.info.Uses[n].(*types.Func); ok && f.Pkg() == t.pkg {
					found = found || visit(f.Origin())
				}
			}
			for _, l := range ls {
				found = found || l != nil && t.writesPath(l, fields)
			}
			return !found
		})
		return found
	}
	return visit(fn.Origin())
}

// checkTrustedAddr rejects a //lean:trusted function whose result, or another value
// that lives after the call, can hold the address of a place in a node: the code of
// the function gets no translation, so returnedAddr does not see it. It looks at the
// body and at the functions of the package that the body names:
//
//   - it follows each address of a place in a node (bodyFlow);
//   - a copy of a node with a slice or a map is an error, since the copy has the
//     memory of the node (copiesNode);
//   - bodyFlow does not follow a value through some code (losesAddr). A function with
//     such code is an error if a value that lives after the call can hold memory.
func (f *funcCtx) checkTrustedAddr() {
	t := f.t
	if len(t.heapStores) == 0 {
		return
	}
	seen := map[*types.Func]bool{}
	copied, lost, usesNode, found := false, "", false, false
	var visit func(fn *types.Func)
	visit = func(fn *types.Func) {
		fd := t.declOf(fn)
		if seen[fn] || fd == nil || fd.Body == nil {
			return
		}
		seen[fn] = true
		b := t.newBodyFlow(fd)
		escapes := func(use memUse, ty types.Type) {
			if use&(usedResult|usedHidden|opaqueResult|usedLater) != 0 ||
				use&usedKeep != 0 && t.keepsShared(f.sig, types.NewVar(fd.Pos(), t.pkg, "", ty)) != "" {
				found = true
			}
		}
		ast.Inspect(fd, func(n ast.Node) bool {
			if e, ok := n.(ast.Expr); ok {
				usesNode = usesNode || t.isHeapPtrExpr(e)
				copied = copied || t.copiesNode(e, b.parent)
				if what := t.losesAddr(e); what != "" {
					lost = what
				}
			}
			switch n := n.(type) {
			case *ast.UnaryExpr:
				if n.Op == token.AND && t.throughHeap(n.X) {
					escapes(b.memory(n, flowState{direct: true, whole: true}), t.typeOf(n))
				}
			case *ast.SliceExpr:
				if _, ok := t.typeOf(n.X).Underlying().(*types.Array); ok && t.throughHeap(n.X) {
					escapes(b.memory(n, flowState{direct: true, whole: true}), t.typeOf(n))
				}
			case *ast.SelectorExpr:
				// p.c.m() with a pointer receiver.
				if s := t.info.Selections[n]; s != nil && s.Kind() == types.MethodVal && t.throughHeap(n.X) {
					m := s.Obj().(*types.Func)
					recv := m.Type().(*types.Signature).Recv().Type()
					if _, ok := recv.Underlying().(*types.Pointer); ok && !isHeapPtr(recv) {
						escapes(t.paramUse(m, 0), recv)
					}
				}
			case *ast.Ident:
				if g, ok := t.info.Uses[n].(*types.Func); ok && g.Pkg() == t.pkg {
					visit(g.Origin())
				}
			}
			return true
		})
	}
	visit(t.funcObj(f.fd))
	name := "the //lean:trusted function " + f.fd.Name.Name
	switch {
	case found:
		what := name + " can give back the address of a place in a //lean:heap node"
		t.unsupportedFix(f.fd, what,
			what+": it is a second name for the place, and the model gives a copy",
			"Return the value or the node.")
	case copied && usesNode:
		what := name + " copies a //lean:heap node that has a slice or a map"
		t.unsupportedFix(f.fd, what,
			what+": the copy has the memory of the node, and go2lean does not follow it",
			"Copy the fields that you need, and the elements of a slice in a loop.")
	case lost != "" && usesNode && f.holdsAfter():
		what := name + " uses a //lean:heap node and " + lost + ", and gives back or keeps a value that can hold memory"
		t.unsupportedFix(f.fd, what,
			what+": go2lean does not see if the value has the address of a place in the node",
			"Do this in a function that gets the values it needs and not the node, or that gives back no pointer, slice, map, function or interface.")
	}
}

// copiesNode tells if e gives a copy of a node that has memory of the value model (a
// slice or a map), or can: *p, *x for a pointer to a type parameter, and the call of a
// method with a value receiver.
func (t *translator) copiesNode(e ast.Expr, parent map[ast.Node]ast.Node) bool {
	switch e := e.(type) {
	case *ast.StarExpr:
		tv, ok := t.info.Types[e]
		if !ok || tv.IsType() {
			return false
		}
		if n := heapPtrElem(t.typeOf(e.X)); n == nil && !isTypeParam(tv.Type) || n != nil && !mayShare(n.Underlying()) {
			return false
		}
		var at ast.Node = e
		for {
			if _, ok := parent[at].(*ast.ParenExpr); !ok {
				break
			}
			at = parent[at]
		}
		switch up := parent[at].(type) {
		case *ast.AssignStmt:
			for _, l := range up.Lhs {
				if ast.Node(l) == at {
					return false // *p = v writes the node
				}
			}
		case *ast.SelectorExpr:
			return mayShare(t.typeOf(up)) // (*p).n is a number
		}
		return true
	case *ast.SelectorExpr:
		s := t.info.Selections[e]
		if s == nil {
			return false
		}
		if fn, ok := s.Obj().(*types.Func); ok {
			if n := heapNamed(fn.Type().(*types.Signature).Recv().Type()); n != nil && mayShare(n.Underlying()) {
				return true
			}
		}
	}
	return false
}

// losesAddr gives the code in e through which bodyFlow does not follow a value, or "".
func (t *translator) losesAddr(e ast.Expr) string {
	if id, ok := e.(*ast.Ident); ok {
		o := t.info.Uses[id]
		if b, ok := o.(*types.Builtin); ok && b.Name() == "recover" {
			return "calls recover"
		}
		if o != nil && o.Pkg() != nil && (o.Pkg().Path() == "unsafe" || o.Pkg().Path() == "reflect") {
			return "uses the package " + o.Pkg().Path()
		}
	}
	if c, ok := e.(*ast.CallExpr); ok {
		if fn := t.calledFunc(c); fn != nil && fn.Pkg() != nil && fn.Pkg() != t.pkg && (t.isDep(fn.Pkg()) || t.otherModule(fn.Pkg())) {
			for _, a := range c.Args {
				ty := t.typeOf(a)
				if ty != nil && (types.IsInterface(ty) || len(heapReach(ty, map[types.Type]bool{})) > 0) {
					return "gives it to a function of another package"
				}
			}
		}
	}
	if sel, ok := e.(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil {
		// The steps of a promoted field, other than the last one: throughHeap does not
		// see them.
		s := t.info.Selections[sel]
		ty := s.Recv()
		for _, i := range s.Index()[:len(s.Index())-1] {
			if p, ok := ty.Underlying().(*types.Pointer); ok {
				ty = p.Elem()
			}
			ty = ty.Underlying().(*types.Struct).Field(i).Type()
			if t.pointsToNode(ty) {
				return "reaches it through an embedded pointer"
			}
		}
	}
	ty := t.typeOf(e)
	if ty == nil {
		return ""
	}
	if t.pointsToNode(ty) && !isHeapPtr(ty) {
		return "gives its pointer another type"
	}
	if sig, ok := ty.Underlying().(*types.Signature); ok && sig.Params().Len() == 1 && sig.Results().Len() == 0 {
		// func(yield func(…) bool)
		if y, ok := sig.Params().At(0).Type().Underlying().(*types.Signature); ok && y.Results().Len() == 1 && types.Identical(y.Results().At(0).Type().Underlying(), types.Typ[types.Bool]) {
			return "uses an iterator"
		}
	}
	return ""
}

// pointsToNode tells if ty is a pointer to a node, or to a type with the same fields: a
// pointer to a node can be converted to it.
func (t *translator) pointsToNode(ty types.Type) bool {
	p, ok := ty.Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	for _, tn := range t.markedTypes() {
		if types.IdenticalIgnoreTags(p.Elem().Underlying(), tn.Type().Underlying()) {
			return true
		}
	}
	return false
}

// holdsAfter tells if a value that lives after a call of the function can hold memory
// that is not a node: a result, or a place in a parameter or in a package-level variable.
func (f *funcCtx) holdsAfter() bool {
	t := f.t
	for i := 0; i < f.sig.Results().Len(); i++ {
		if mayShare(f.sig.Results().At(i).Type()) {
			return true
		}
	}
	places := func(ty types.Type) bool {
		for _, s := range t.memPlaces(ty).slots {
			if mayShare(s.ty) {
				return true
			}
		}
		return false
	}
	for _, p := range allParams(f.sig) {
		if places(p.Type()) {
			return true
		}
	}
	for _, n := range t.pkg.Scope().Names() {
		if v, ok := t.pkg.Scope().Lookup(n).(*types.Var); ok && t.isStateObj(v) && places(types.NewPointer(v.Type())) {
			return true
		}
	}
	return false
}
