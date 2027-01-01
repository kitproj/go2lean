package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
)

// A string or a node that goes to the checked package through a third one (issue #1775).
//
// A package h can keep a value in a variable, and it need not know the checked package k. One
// package puts a string that unsafe made of a slice in it, and left-out code of k takes it from
// there: textPutIn looks at the packages that import h. Or one puts two //lean:heap nodes in any
// variables of h, and code that does not name the node copies one to the other with reflect:
// hidesNode finds the place that stores the node where its type does not show.

// stdKeepsText has what package variables and functions of the standard library give a string that
// other code put there. The others make a new string, or give one of an argument.
var stdKeepsText = map[string]bool{
	"os.Args": true, "log.Prefix": true, "log.Default": true, "log/slog.Default": true, "expvar.Get": true, "expvar.Do": true,
	"flag.CommandLine": true, "flag.Lookup": true, "flag.Visit": true, "flag.VisitAll": true, "flag.Args": true, "flag.Arg": true,
	"net/http.DefaultServeMux": true, "net/http.DefaultClient": true, "net/http.DefaultTransport": true,
	"time.Local": true, "runtime/pprof.Lookup": true, "runtime/pprof.Profiles": true,
	"mime.TypeByExtension": true, "mime.ExtensionsByType": true, "database/sql.Drivers": true,
}

// stdKeepsValue has the functions of the standard library that keep a value where other code finds
// it. Each function of a package in stdContainers does too.
var stdKeepsValue = map[string]bool{
	"flag.Var": true, "flag.TextVar": true, "flag.Func": true, "flag.BoolFunc": true, "log.SetOutput": true, "log/slog.SetDefault": true,
	"net/http.Handle": true, "net/http.HandleFunc": true, "database/sql.Register": true, "encoding/gob.Register": true, "encoding/gob.RegisterName": true,
	"runtime/pprof.NewProfile": true, "time.AfterFunc": true,
}

var stdContainers = []string{"sync", "sync/atomic", "container/list", "container/ring", "container/heap", "runtime", "expvar"}

// textPutIn says where a package of the module, other than this one, puts a string that shares
// memory in the package p, or gives "".
func (t *translator) textPutIn(p *types.Package) string {
	return t.textPutBy(func(g *importerGraph) map[string]bool {
		dir := g.dirs[p.Path()]
		if dir == "" {
			dir = p.Path()
		}
		out := reachNodes(map[string]bool{dir: true}, g.importers)
		delete(out, dir)
		return out
	},
		func(it *translator, holds func(types.Type) bool) bool { return it.givesTextTo(p.Path(), holds) })
}

// stdTextPut is textPutIn for the object o of stdKeepsText: any package can put the string there.
func (t *translator) stdTextPut(o types.Object) string {
	return t.textPutBy(func(g *importerGraph) map[string]bool { return g.inModule },
		func(it *translator, holds func(types.Type) bool) bool {
			for _, x := range it.usesInCode() {
				if x.Pkg() == nil || x.Pkg().Path() != o.Pkg().Path() {
					continue
				}
				switch x := x.(type) {
				case *types.Var:
					if holds(x.Type()) && (o.Pkg().Path() != "os" || x.Name() == "Args") {
						return true
					}
				case *types.Func:
					if holds(x.Signature().Params()) && o.Pkg().Path() != "os" {
						return true
					}
				}
			}
			return false
		})
}

// textPutBy looks at each package of from in the module, but this one, that can
// make a string that shares memory. gives tells if it gives something with a type that holds it on.
func (t *translator) textPutBy(from func(*importerGraph) map[string]bool, gives func(it *translator, holds func(types.Type) bool) bool) string {
	if t.opts.Dir == "" || t.opts.source || t.opts.looks.off {
		return ""
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return ""
	}
	g, own := t.importerGraphOf(root), realPath(t.opts.Dir)
	makers := t.textMakersOf(g)
	for _, x := range slices.Sorted(maps.Keys(from(g))) {
		if x == own || !g.inModule[x] || !makers[x] {
			continue
		}
		it, name, why := t.lookAtImporter(x)
		if it == nil {
			if why != "" {
				return why
			}
			continue
		}
		if it.sharedTexts().lost != nil && gives(it, holdsText) || it.textMethod(t.opts.sourcePkgPath) != "" && gives(it, hidesType) {
			return "the package in " + name + " gives it such a string"
		}
	}
	return ""
}

// copiesElsewhere tells if a package that has no check for the nodes of this one can copy a value
// with no name of its type: it uses reflect or unsafe, and does not import this one.
func (t *translator) copiesElsewhere() bool {
	if t.opts.Dir == "" || t.opts.source || t.opts.looks.off {
		return false
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return false
	}
	g := t.importerGraphOf(root)
	checked := reachNodes(map[string]bool{realPath(t.opts.Dir): true}, g.importers)
	for dir := range g.unsafe {
		if !checked[dir] {
			return true
		}
	}
	return g.unsafe == nil
}

// hidesNode gives a place in the function fd, or in initCode, that gives a node to memory or to code
// whose type does not name it, or nil. result tells if the code returns one in a result with such
// a type: then each other function can get the node with no name of it.
func (t *translator) hidesNode(fd *ast.FuncDecl) (at ast.Node, result bool) {
	if fd == nil || fd.Body == nil {
		return nil, false
	}
	if t.paramUses == nil {
		t.findParamUses()
	}
	b := t.newBodyFlow(fd)
	// into records the store of the value e, or of the value i of a call, in a place of type ty.
	into := func(ty types.Type, e ast.Expr, i int) {
		if at == nil && t.hidesNodeIn(ty) && t.givesNode(b, e, i) {
			at = e
		}
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				if b.ownPlace(l) {
					continue
				}
				if len(n.Lhs) == len(n.Rhs) {
					into(t.placeType(l), n.Rhs[i], 0)
				} else {
					into(t.placeType(l), n.Rhs[0], i)
				}
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{n.Key, n.Value} {
				if l != nil && n.Tok == token.ASSIGN && !b.ownPlace(l) && t.hidesNodeIn(t.placeType(l)) && at == nil {
					at = n
				}
			}
		case *ast.SendStmt:
			if c, ok := t.typeOf(n.Chan).Underlying().(*types.Chan); ok && !b.ownMemory(n.Chan) {
				into(c.Elem(), n.Value, 0)
			}
		case *ast.ReturnStmt:
			var sig *types.Signature
			for p := b.parent[n]; p != nil && sig == nil; p = b.parent[p] {
				if lit, ok := p.(*ast.FuncLit); ok {
					sig, _ = t.typeOf(lit).Underlying().(*types.Signature)
				}
			}
			if sig == nil {
				sig = t.funcObj(fd).Signature()
			}
			for i := range sig.Results().Len() {
				if len(n.Results) == sig.Results().Len() {
					result = result || t.hidesNodeIn(sig.Results().At(i).Type()) && t.givesNode(b, n.Results[i], 0)
				} else {
					result = result || t.hidesNodeIn(sig.Results().At(i).Type())
				}
			}
		case *ast.CallExpr:
			t.hidesInCall(b, n, into)
		}
		return at == nil
	})
	return at, result
}

// hidesInCall calls into for each argument of the call c that other code can keep.
func (t *translator) hidesInCall(b *bodyFlow, c *ast.CallExpr, into func(ty types.Type, e ast.Expr, i int)) {
	fun := ast.Unparen(c.Fun)
	if _, isLit := fun.(*ast.FuncLit); isLit || t.info.Types[fun].IsType() {
		return
	}
	fn, _ := t.info.Uses[identOf(fun)].(*types.Func)
	if bi, ok := t.info.Uses[identOf(fun)].(*types.Builtin); ok {
		switch bi.Name() {
		case "panic":
			if !b.fromRecover(c.Args[0]) {
				into(types.Universe.Lookup("any").Type(), c.Args[0], 0)
			}
		case "append", "copy":
			if !b.ownMemory(c.Args[0]) {
				for _, a := range c.Args[1:] {
					into(elemOf(t.typeOf(c.Args[0])), a, 0)
				}
			}
		}
		return
	}
	var recv ast.Expr
	if sel, ok := fun.(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil && t.info.Selections[sel].Kind() == types.MethodVal {
		recv = sel.X
	}
	switch {
	case fn == nil: // a function value
	case fn.Pkg() == nil, fn.Pkg() == t.pkg && !types.IsInterface(recvTypeOf(fn)):
		return // see sharedNode for the functions of the package
	case t.isStd(fn):
		// A method, as of a *flag.FlagSet or a *http.ServeMux, keeps it in the receiver.
		name := fn.Pkg().Path() + "." + fn.Name()
		if recv != nil && b.ownMemory(recv) || !slices.Contains(stdContainers, fn.Pkg().Path()) && !stdKeepsValue[name] {
			return // it keeps no argument where other code finds it
		}
	}
	sig, ok := t.typeOf(fun).Underlying().(*types.Signature)
	if !ok {
		return
	}
	for i, a := range c.Args {
		into(sig.Params().At(min(i, sig.Params().Len()-1)).Type(), a, 0)
	}
}

// recvTypeOf gives the type of the receiver of fn, or an empty struct if it has none.
func recvTypeOf(fn *types.Func) types.Type {
	if r := fn.Signature().Recv(); r != nil {
		return r.Type()
	}
	return types.NewStruct(nil, nil)
}

// fromRecover tells if e is a variable that only recover() gives its value: a panic with it goes on.
func (b *bodyFlow) fromRecover(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return false
	}
	v, found, other := b.t.info.Uses[id], false, false
	ast.Inspect(b.fd.Body, func(n ast.Node) bool {
		as, ok := n.(*ast.AssignStmt)
		if !ok {
			return true
		}
		for i, l := range as.Lhs {
			if x, ok := l.(*ast.Ident); ok && b.t.info.ObjectOf(x) == v {
				var c *ast.CallExpr
				if len(as.Lhs) == len(as.Rhs) {
					c, _ = ast.Unparen(as.Rhs[i]).(*ast.CallExpr)
				}
				if c != nil && isBuiltinCall(b.t.info, c, "recover") {
					found = true
				} else {
					other = true
				}
			}
		}
		return true
	})
	return found && !other
}

// ownPlace tells if the place e is the blank identifier, or is in a local variable, in itself or in
// memory that only the body has.
func (b *bodyFlow) ownPlace(e ast.Expr) bool {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok && id.Name == "_" {
		return true
	}
	return b.rootVar(e) != nil || b.ownBase(e)
}

// ownMemory is ownPlace for the memory of a slice, a map, a channel or a pointer.
func (b *bodyFlow) ownMemory(e ast.Expr) bool {
	switch b.t.typeOf(e).Underlying().(type) {
	case *types.Struct, *types.Array: // m.Store(x), for a sync.Map m
		return b.ownPlace(e)
	}
	return b.newValue(e, nil) || b.ownBase(e)
}

// ownBase tells if the place e is in the memory of a local variable that no other code has.
func (b *bodyFlow) ownBase(e ast.Expr) bool {
	id := baseIdent(e)
	if id == nil {
		return false
	}
	v, ok := b.t.info.ObjectOf(id).(*types.Var)
	return ok && !isGlobalVar(v) && b.isFresh(v)
}

// placeType gives the type of the place e, also of one that an assignment declares.
func (t *translator) placeType(e ast.Expr) types.Type {
	if ty := t.typeOf(e); ty != nil {
		return ty
	}
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		if o := t.info.ObjectOf(id); o != nil {
			return o.Type()
		}
	}
	return nil
}

// stdHolds tells if a value of the named type of the standard library can have a value of any type,
// which other code put in it.
func stdHolds(n *types.Named) bool {
	switch n.Obj().Pkg().Path() {
	case "sync":
		return n.Obj().Name() == "Map" || n.Obj().Name() == "Pool"
	case "sync/atomic":
		return n.Obj().Name() == "Value"
	case "container/list", "container/ring", "reflect", "iter":
		return true
	}
	return false
}

// hidesNodeIn tells if a place of type ty can have a node that the type does not name.
func (t *translator) hidesNodeIn(ty types.Type) bool {
	return t.nodeTypes(ty, false)
}

// nodeTypes tells if a value of type ty can have a node in an interface, a function or an
// unsafe.Pointer, or, if named is true, in a pointer to a node too. Of the types of the standard
// library only those of stdHolds count.
func (t *translator) nodeTypes(ty types.Type, named bool) bool {
	seen := map[types.Type]bool{}
	var look func(ty types.Type) bool
	look = func(ty types.Type) bool {
		if ty = types.Unalias(ty); ty == nil || seen[ty] || isContext(ty) {
			return false
		}
		seen[ty] = true
		if t.nodePtr(ty) && !isTypeParam(ty) {
			return named
		}
		if n, ok := ty.(*types.Named); ok && n.Obj().Pkg() != nil && isStdPath(n.Obj().Pkg().Path()) && !types.IsInterface(ty) {
			if stdHolds(n) {
				return true
			}
			if args := n.TypeArgs(); args != nil {
				return slices.ContainsFunc(slices.Collect(args.Types()), look)
			}
			if _, isFunc := ty.Underlying().(*types.Signature); !isFunc {
				return false
			}
		}
		if isTypeParam(ty) {
			return true
		}
		switch u := ty.Underlying().(type) {
		case *types.Basic:
			return u.Kind() == types.UnsafePointer
		case *types.Interface:
			return !isError(ty) || t.errorHasNode()
		case *types.Signature:
			return slices.ContainsFunc(slices.Collect(u.Results().Variables()), func(v *types.Var) bool {
				return look(v.Type())
			})
		case *types.Pointer:
			return look(u.Elem())
		case *types.Slice:
			return look(u.Elem())
		case *types.Array:
			return look(u.Elem())
		case *types.Chan:
			return look(u.Elem())
		case *types.Map:
			return look(u.Key()) || look(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				if look(f.Type()) {
					return true
				}
			}
		}
		return false
	}
	return look(ty)
}

// givesNode tells if the value of e, or the value i if e is a call with more than one, can have a node
// in it, or a method or a function that gives one.
func (t *translator) givesNode(b *bodyFlow, e ast.Expr, i int) bool {
	e = ast.Unparen(e)
	if tv := t.info.Types[e]; isNil(t.info, e) || tv.Value != nil {
		return false
	}
	ty := t.typeOf(e)
	if tup, ok := ty.(*types.Tuple); ok {
		if i >= tup.Len() {
			return false
		}
		ty = tup.At(i).Type()
	}
	if ty == nil {
		ty = t.placeType(e)
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND && !t.nodePtr(ty) {
			return t.givesNode(b, lit, 0) || t.methodGivesNode(ty)
		}
	case *ast.CompositeLit:
		return t.methodGivesNode(ty) || slices.ContainsFunc(x.Elts, func(el ast.Expr) bool {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			return t.givesNode(b, el, 0)
		})
	case *ast.CallExpr:
		if t.info.Types[x.Fun].IsType() {
			return t.givesNode(b, x.Args[0], 0) || t.methodGivesNode(ty)
		}
		if isBuiltinCall(t.info, x, "make") || isBuiltinCall(t.info, x, "new") || isBuiltinCall(t.info, x, "recover") {
			return false
		}
		// Code that does not import the package of the node has one only if it got it.
		if fn := t.callee(x); fn != nil && fn.Pkg() != nil && fn.Pkg() != t.pkg && !t.seesNodes(fn.Pkg()) && !types.IsInterface(recvTypeOf(fn)) {
			return slices.ContainsFunc(recvArgs(t, x), func(a ast.Expr) bool { return t.givesNode(b, a, 0) })
		}
	}
	return t.nodeTypes(ty, true) || t.methodGivesNode(ty)
}

// seesNodes tells if the package p declares a marked type, or imports one that does.
func (t *translator) seesNodes(p *types.Package) bool {
	return slices.ContainsFunc(t.markedTypes(), func(tn *types.TypeName) bool {
		return tn.Pkg() != nil && (tn.Pkg().Path() == p.Path() || slices.ContainsFunc(t.importsOf(p), func(q *types.Package) bool { return q.Path() == tn.Pkg().Path() }))
	})
}

// methodGivesNode tells if a method of a value of type ty, of a package that can have a node, gives
// something that can have one.
func (t *translator) methodGivesNode(ty types.Type) bool {
	if ty == nil || types.IsInterface(ty) {
		return false
	}
	ms := types.NewMethodSet(ty)
	for i := range ms.Len() {
		m, ok := ms.At(i).Obj().(*types.Func)
		if !ok || m.Pkg() == nil || m.Pkg() != t.pkg && !t.seesNodes(m.Pkg()) {
			continue
		}
		if slices.ContainsFunc(slices.Collect(m.Signature().Results().Variables()), func(v *types.Var) bool { return t.nodeTypes(v.Type(), true) }) {
			return true
		}
	}
	return false
}
