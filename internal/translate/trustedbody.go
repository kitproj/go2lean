package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// What a //lean:trusted body does to the memory of its parameters
// (issue #892).
//
// go2lean does not translate the body of a //lean:trusted function, so no
// rule of the translator rejects the Go code in it that the analyses do not
// follow: a write in a call of a function literal, through reflect, in a
// clear, through a pointer in a slice. findInOut looks for writes and
// misses these, and the model then said that the argument is the same after the
// call. So for a trusted body the question is the other way around: a
// parameter is written unless each use of it is one that is known only to
// read (paramUses). Else the function gives its final value back, as each
// function that writes a parameter does (findInOut), and only its contract
// says what the value is.
//
// The functions that a trusted body calls may have no translation either,
// so paramUses reads the body of each function of the program in this way.

// memUse is what a function can do with the memory of a parameter.
type memUse uint8

const (
	usedWrite   memUse = 1 << iota // it can write it, or keep it
	usedResult                     // a result can share it
	usedCalls                      // the library can call a method of it (libraryCalls)
	usedDynamic                    // as dynamicUse says, if each value in an interface of the package has a type of the package
)

// bodyFlow follows the values in the body of a function.
type bodyFlow struct {
	t      *translator
	fd     *ast.FuncDecl
	parent map[ast.Node]ast.Node
	uses   map[*types.Var][]*ast.Ident
	// results are the named results, which a return with no value gives.
	results map[*types.Var]bool
}

func (t *translator) newBodyFlow(fd *ast.FuncDecl) *bodyFlow {
	b := &bodyFlow{t: t, fd: fd, parent: map[ast.Node]ast.Node{}, uses: map[*types.Var][]*ast.Ident{}, results: map[*types.Var]bool{}}
	var stack []ast.Node
	ast.Inspect(fd, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) > 0 {
			b.parent[n] = stack[len(stack)-1]
		}
		stack = append(stack, n)
		if id, ok := n.(*ast.Ident); ok {
			if v, ok := t.info.Uses[id].(*types.Var); ok {
				b.uses[v] = append(b.uses[v], id)
			}
		}
		return true
	})
	res := t.funcObj(fd).Type().(*types.Signature).Results()
	for i := 0; i < res.Len(); i++ {
		b.results[res.At(i)] = true
	}
	return b
}

// findParamUses computes paramUses: for each function of the package and
// each parameter (the receiver is 0), what it can do with its memory. It is
// the least fixed point over the calls.
func (t *translator) findParamUses() {
	t.paramUses = map[*types.Func][]memUse{}
	var flows []*bodyFlow
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		if fd.Body != nil {
			flows = append(flows, t.newBodyFlow(fd))
			t.paramUses[fn] = make([]memUse, len(allParams(fn.Type().(*types.Signature))))
		}
	})
	for changed := true; changed; {
		changed = false
		for _, b := range flows {
			fn := t.funcObj(b.fd)
			for i, p := range allParams(fn.Type().(*types.Signature)) {
				if use := b.param(p); use != t.paramUses[fn][i] {
					t.paramUses[fn][i], changed = use, true
				}
			}
		}
	}
}

// hasTrusted tells if the package has a function with //lean:trusted.
func (t *translator) hasTrusted() (found bool) {
	t.eachFunc(func(fd *ast.FuncDecl, _ *types.Func) {
		found = found || docHas(fd.Doc, "//lean:trusted")
	})
	return found
}

// checkTrustedWrites rejects a trusted function that can write memory in a
// parameter that is not a slice, a map or a pointer: the function gives back
// only the final value of one of those.
func (f *funcCtx) checkTrustedWrites() {
	t := f.t
	fn := t.funcObj(f.fd)
	for i, p := range allParams(f.sig) {
		if t.paramUses[fn][i]&usedWrite == 0 || slices.Contains(t.inout[fn], i) {
			continue
		}
		what := "the //lean:trusted function " + f.fd.Name.Name + " can write the memory in its parameter " + p.Name() + " of type " + types.TypeString(p.Type(), t.qualifier)
		t.unsupportedFix(f.fd, what,
			what+": go2lean does not know that each use of the parameter in the body only reads it, and the model gives back the final value only of a slice, a map or a pointer (issue #892)",
			"Give the function the slice, the map or a pointer, or the parts that it needs (numbers and strings).")
		return
	}
}

// paramUse gives what the function fn does with the memory of its argument
// j (the receiver is 0).
func (t *translator) paramUse(fn *types.Func, j int) memUse {
	fn = fn.Origin()
	sig := fn.Type().(*types.Signature)
	if n := len(allParams(sig)); sig.Variadic() && j >= n {
		j = n - 1
	}
	uses := t.paramUses[fn]
	if t.isDep(fn.Pkg()) {
		t.depInOut(fn) // analyses the package
		if s := t.opts.depSum[fn.Pkg().Path()][funcKey(fn)]; s != nil {
			uses = s.uses
		}
	}
	if j >= len(uses) {
		return usedWrite | usedResult // not known: it has no body
	}
	return uses[j]
}

// param gives what the body does with the memory of the parameter p: with p,
// and with each local variable that can take a value from its memory.
func (b *bodyFlow) param(p *types.Var) (use memUse) {
	if !holdsVisible(p.Type()) {
		return 0
	}
	for _, id := range b.uses[p] {
		use |= b.memory(id, false, p)
	}
	return use
}

// memory gives what the body does with the memory of e, a use of the
// parameter p or, with p nil, an expression: with e, and with each local
// variable that can take a value from it. See use for shared.
func (b *bodyFlow) memory(e ast.Expr, shared bool, p *types.Var) (use memUse) {
	seen := map[*types.Var]bool{}
	var todo []*types.Var
	flow := func(v *types.Var) {
		if v != p && !seen[v] {
			seen[v] = true
			todo = append(todo, v)
		}
	}
	use = b.use(e, shared, flow)
	for len(todo) > 0 {
		v := todo[0]
		todo = todo[1:]
		if b.results[v] {
			use |= usedResult
		}
		for _, id := range b.uses[v] {
			use |= b.use(id, false, flow)
		}
	}
	return use
}

// holdsVisible tells if a value of type ty can hold memory that the caller
// sees: a slice, a map or a pointer, also in a struct, an array or an
// interface. An address of the heap is not one (the heap has the memory:
// trustedstate.go), and neither is an error or a value of the standard library
// that nothing writes.
func holdsVisible(ty types.Type) bool {
	seen := map[types.Type]bool{}
	var holds func(ty types.Type) bool
	holds = func(ty types.Type) bool {
		if ty == nil {
			return true
		}
		ty = types.Unalias(ty)
		if seen[ty] || isHeapPtr(ty) || isError(ty) || neverWritten(ty) {
			return false
		}
		seen[ty] = true
		if isTypeParam(ty) {
			return true
		}
		switch u := ty.Underlying().(type) {
		case *types.Basic:
			return u.Kind() == types.UnsafePointer
		case *types.Signature:
			return false // a function value that the translated code makes writes nothing
		case *types.Interface:
			n, ok := ty.(*types.Named)
			return !ok || n.Obj().Pkg() == nil || !isStdPath(n.Obj().Pkg().Path())
		case *types.Array:
			return holds(u.Elem())
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				if holds(u.Field(i).Type()) {
					return true
				}
			}
			return false
		case *types.Tuple:
			for i := 0; i < u.Len(); i++ {
				if holds(u.At(i).Type()) {
					return true
				}
			}
			return false
		}
		return true
	}
	return holds(ty)
}

// neverWritten: a type of the standard library with pointers whose methods
// write nothing that a program sees.
func neverWritten(ty types.Type) bool {
	if p, ok := ty.(*types.Pointer); ok {
		ty = types.Unalias(p.Elem())
		n, ok := ty.(*types.Named)
		return ok && n.Obj().Pkg() != nil && slices.Contains([]string{"regexp.Regexp", "time.Location", "strings.Replacer", "os.File", "log.Logger"}, n.Obj().Pkg().Path()+"."+n.Obj().Name())
	}
	n, ok := ty.(*types.Named)
	return ok && n.Obj().Pkg() != nil && slices.Contains([]string{"time.Time", "net/netip.Addr", "net/netip.AddrPort", "net/netip.Prefix"}, n.Obj().Pkg().Path()+"."+n.Obj().Name())
}

// use gives what the code does with the memory of the value of e, a use of a
// variable: it goes from e to the expressions around it as long as they can
// hold the memory. It calls flow for each local variable that takes such a
// value. A use that it does not know is a write. shared tells if the place e
// is in the memory, and not only in the variable.
func (b *bodyFlow) use(e ast.Expr, shared bool, flow func(*types.Var)) (use memUse) {
	t := b.t
	for {
		up := b.parent[e]
		// The place itself: a part of it, its address, or a write of it.
		switch p := up.(type) {
		case *ast.ParenExpr:
			e = p
			continue
		case *ast.SelectorExpr:
			s := t.info.Selections[p]
			if s == nil {
				return usedWrite
			}
			if s.Kind() != types.FieldVal {
				return use | b.method(p, e, shared, flow)
			}
			if t.isHeapPtrExpr(e) {
				return use // a node of the heap: trustedstate.go
			}
			shared = shared || s.Indirect()
			e = p
			continue
		case *ast.IndexExpr:
			if p.X != e {
				if holdsVisible(t.typeOf(e)) {
					return usedWrite // a key, which m[k] = v keeps
				}
				return use
			}
			if _, isArray := t.typeOf(e).Underlying().(*types.Array); !isArray {
				shared = true
			}
			e = p
			continue
		case *ast.StarExpr:
			if t.isHeapPtrExpr(e) {
				return use
			}
			shared = true
			e = p
			continue
		case *ast.SliceExpr:
			if p.X != e {
				return use
			}
			shared = true
			e = p
			continue
		case *ast.UnaryExpr:
			if p.Op == token.AND {
				shared = true
				e = p
				continue
			}
		case *ast.IncDecStmt:
			if shared {
				return usedWrite
			}
			return use
		case *ast.AssignStmt:
			if slices.Contains(p.Lhs, e) {
				if shared {
					return usedWrite
				}
				return use
			}
		case *ast.RangeStmt:
			if p.X != e {
				if shared {
					return usedWrite
				}
				return use
			}
		}
		// The value of e.
		if !holdsVisible(t.typeOf(e)) {
			return use
		}
		switch p := up.(type) {
		case *ast.AssignStmt:
			return use | b.into(p.Lhs, slices.Index(p.Rhs, e), len(p.Rhs), flow)
		case *ast.ValueSpec:
			var lhs []ast.Expr
			for _, id := range p.Names {
				lhs = append(lhs, id)
			}
			return use | b.into(lhs, slices.Index(p.Values, e), len(p.Values), flow)
		case *ast.KeyValueExpr:
			lit, ok := b.parent[p].(*ast.CompositeLit)
			if !ok {
				return usedWrite
			}
			e = lit
		case *ast.CompositeLit:
			e = p
		case *ast.TypeAssertExpr:
			if p.Type != nil {
				e = p
				continue
			}
			// switch x := e.(type): x has a variable for each case.
			as, ok := b.parent[p].(*ast.AssignStmt)
			if !ok {
				return use
			}
			sw, ok := b.parent[as].(*ast.TypeSwitchStmt)
			if !ok {
				return usedWrite
			}
			for _, cc := range sw.Body.List {
				if v, ok := t.info.Implicits[cc].(*types.Var); ok {
					flow(v)
				}
			}
			return use
		case *ast.CallExpr:
			u, result := b.arg(p, e)
			use |= u
			if !result || use&usedWrite != 0 {
				return use
			}
			e = p
		case *ast.ReturnStmt:
			if b.inLit(p) {
				return usedWrite // the caller of the function literal gets it
			}
			return use | usedResult
		case *ast.RangeStmt:
			switch t.typeOf(e).Underlying().(type) {
			case *types.Slice, *types.Array, *types.Map, *types.Pointer:
			default:
				return usedWrite
			}
			for _, x := range []ast.Expr{p.Key, p.Value} {
				if x != nil && holdsVisible(t.typeOf(x)) {
					use |= b.into([]ast.Expr{x}, 0, 1, flow)
				}
			}
			return use
		case *ast.BinaryExpr, *ast.ExprStmt, *ast.CaseClause, *ast.SwitchStmt:
			return use // a comparison
		default:
			return usedWrite
		}
		shared = true
	}
}

// into gives the use of the value i of n values, for an assignment to lhs:
// a local variable takes it, or a field of one. Any other place keeps it.
func (b *bodyFlow) into(lhs []ast.Expr, i, n int, flow func(*types.Var)) (use memUse) {
	t := b.t
	if len(lhs) == n {
		lhs = lhs[i : i+1]
	}
	for _, l := range lhs {
		if id, ok := l.(*ast.Ident); ok && id.Name == "_" {
			continue
		}
		if !holdsVisible(t.typeOf(l)) {
			continue
		}
		for done := false; !done; {
			switch x := ast.Unparen(l).(type) {
			case *ast.SelectorExpr:
				if s := t.info.Selections[x]; s == nil || s.Indirect() {
					return usedWrite
				}
				l = x.X
			case *ast.IndexExpr:
				if _, ok := t.typeOf(x.X).Underlying().(*types.Array); !ok {
					return usedWrite
				}
				l = x.X
			case *ast.Ident:
				v, _ := t.info.ObjectOf(x).(*types.Var)
				if v == nil || isGlobalVar(v) {
					return usedWrite
				}
				flow(v)
				done = true
			default:
				return usedWrite
			}
		}
	}
	return use
}

// inLit tells if n is in a function literal of the body.
func (b *bodyFlow) inLit(n ast.Node) bool {
	for ; n != nil; n = b.parent[n] {
		if _, ok := n.(*ast.FuncLit); ok {
			return true
		}
	}
	return false
}

// method gives the use of e in the method e.M: sel. A value of the method
// that is not called is a use that is not known.
func (b *bodyFlow) method(sel *ast.SelectorExpr, e ast.Expr, shared bool, flow func(*types.Var)) memUse {
	var fun ast.Expr = sel
	for {
		p, ok := b.parent[fun].(*ast.ParenExpr)
		if !ok {
			break
		}
		fun = p
	}
	c, ok := b.parent[fun].(*ast.CallExpr)
	if !ok || c.Fun != fun {
		return usedWrite
	}
	// A method with a pointer receiver on a value gets its address.
	if !holdsVisible(b.t.typeOf(e)) && !shared {
		return 0
	}
	use, result := b.callUse(c, e, 0)
	if result && use&usedWrite == 0 {
		use |= b.use(c, true, flow)
	}
	return use
}

// arg gives the use of e, an argument of the call c, and whether the result
// can hold the memory of e.
func (b *bodyFlow) arg(c *ast.CallExpr, e ast.Expr) (use memUse, result bool) {
	t := b.t
	i := slices.Index(c.Args, e)
	if i < 0 {
		return usedWrite, false
	}
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		return 0, true
	}
	if id := identOf(c.Fun); id != nil {
		if bi, ok := t.info.Uses[id].(*types.Builtin); ok {
			switch bi.Name() {
			case "len", "cap", "print", "println", "panic":
				return 0, false
			case "append":
				if i > 0 {
					return 0, !c.Ellipsis.IsValid() || b.elemsHold(e)
				}
				if _, ok := ast.Unparen(e).(*ast.Ident); ok {
					if _, param := b.paramIndex(e); param {
						return 0, true // it writes only past the end of e
					}
				}
			case "copy":
				if i == 1 && !b.elemsHold(e) {
					return 0, false
				}
			}
			return usedWrite, false
		}
	}
	fn := t.callee(c)
	if fn != nil && fn.Type().(*types.Signature).Recv() != nil {
		i++
	}
	return b.callUse(c, e, i)
}

// paramIndex gives the index of the parameter e of the function.
func (b *bodyFlow) paramIndex(e ast.Expr) (int, bool) {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return 0, false
	}
	for i, p := range allParams(b.t.funcObj(b.fd).Type().(*types.Signature)) {
		if b.t.info.Uses[id] == p {
			return i, true
		}
	}
	return 0, false
}

// callUse gives the use of e, the argument j (the receiver is 0) of a call
// that is not a builtin or a conversion, and whether the result can hold
// the memory of e.
func (b *bodyFlow) callUse(c *ast.CallExpr, e ast.Expr, j int) (use memUse, result bool) {
	t := b.t
	fn := t.callee(c)
	if fn == nil {
		return usedWrite, false // a function value or a function literal
	}
	fn = fn.Origin()
	recv := fn.Type().(*types.Signature).Recv()
	if fn.Pkg() == nil {
		return 0, false // err.Error()
	}
	if fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
		if recv != nil && types.IsInterface(recv.Type()) {
			use = b.dynamicUse(c, fn, j)
		} else {
			use = t.paramUse(fn, j)
			if use&usedDynamic != 0 && fn.Pkg() != t.pkg {
				return usedWrite, false
			}
		}
		if use&usedCalls != 0 && t.methodWrites(t.typeOf(e)) {
			return usedWrite, false
		}
		return use &^ usedResult, use&usedResult != 0
	}
	if t.otherModule(fn.Pkg()) || t.callsBack(c, e) {
		return usedWrite, false
	}
	if t.takesInterface(c) && t.holdsInterface(t.typeOf(e)) {
		use = usedCalls // the caller can know the type of the value
	}
	r, ok := stdReadsOf(fn)
	switch {
	case ok && j < r.from:
		return usedWrite, false
	case recv != nil && types.IsInterface(recv.Type()) && t.namedUse(fn.Name(), j)&usedWrite != 0:
		return usedWrite, false // io.Writer.Write of a type of the program
	case ok && r.elems && b.elemsHold(e):
		if !holdsVisible(t.typeOf(c)) {
			return usedWrite, false // an iterator over the elements
		}
		return use, true
	case ok:
		return use, r.alias
	case !t.modelsCall(c) || strings.HasPrefix(fn.Name(), "Append"):
		return usedWrite, false
	}
	for _, a := range t.inoutArgs(c) {
		if a.Pos() <= e.Pos() && e.End() <= a.End() {
			return usedWrite, false
		}
	}
	return use, true
}

// dynamicUse gives what the call c of the interface method fn can do with its
// argument j. The call is known if the value is a parameter of the function
// and its type is an interface of the package. In the
// translated code the value then has a type of the package (there is no other
// case in the model), so the method is one of the methods of the package and
// of its imports with that name. A trusted body can make other values: one
// of this package needs a conversion that opensMethod finds, and one of a
// package that imports this one sees usedDynamic.
func (b *bodyFlow) dynamicUse(c *ast.CallExpr, fn *types.Func, j int) memUse {
	t := b.t
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return usedWrite
	}
	n, ok := types.Unalias(t.typeOf(sel.X)).(*types.Named)
	if !ok || n.Obj().Pkg() != t.pkg || t.opensMethod(fn.Name()) {
		return usedWrite
	}
	if _, ok := b.paramIndex(sel.X); !ok {
		return usedWrite
	}
	for _, id := range b.uses[t.info.Uses[ast.Unparen(sel.X).(*ast.Ident)].(*types.Var)] {
		if b.assigned(id) {
			return usedWrite
		}
	}
	return usedDynamic | t.namedUse(fn.Name(), j)
}

// namedUse gives what the methods with the name in the program that this
// package sees can do with their argument j.
func (t *translator) namedUse(name string, j int) (use memUse) {
	for _, p := range append(t.programImports(), t.pkg) {
		for _, n := range p.Scope().Names() {
			ty, ok := types.Unalias(p.Scope().Lookup(n).Type()).(*types.Named)
			if !ok || types.IsInterface(ty) {
				continue
			}
			for i := 0; i < ty.NumMethods(); i++ {
				if m := ty.Method(i); m.Name() == name {
					use |= t.paramUse(m, j)
				}
			}
		}
	}
	return use
}

// assigned tells if the variable id gets a value there or can get one through
// its address.
func (b *bodyFlow) assigned(id *ast.Ident) bool {
	var e ast.Expr = id
	for {
		switch p := b.parent[e].(type) {
		case *ast.ParenExpr:
			e = p
		case *ast.AssignStmt:
			return slices.Contains(p.Lhs, e)
		case *ast.UnaryExpr:
			return p.Op == token.AND
		case *ast.RangeStmt:
			return p.X != e
		default:
			return false
		}
	}
}

// opensMethod tells if the package can make a value of one of its
// interfaces with the method name from a value of a type that it does not
// know: with a type assertion or a type switch, or from an interface of the
// standard library, an interface with no name or a type parameter that has the
// method.
func (t *translator) opensMethod(name string) bool {
	if t.openMethods == nil {
		t.openMethods = map[string]bool{}
		open := func(ty types.Type) {
			if ty == nil {
				return
			}
			if i, ok := ty.Underlying().(*types.Interface); ok {
				for k := 0; k < i.NumMethods(); k++ {
					t.openMethods[i.Method(k).Name()] = true
				}
			}
		}
		for e, tv := range t.info.Types {
			switch e := e.(type) {
			case *ast.TypeAssertExpr:
				if e.Type != nil {
					open(t.typeOf(e.Type))
				}
				continue
			case *ast.InterfaceType:
				continue // the declaration of an interface
			}
			if tv.Type == nil {
				continue
			}
			ty := types.Unalias(tv.Type)
			if n, ok := ty.(*types.Named); isError(ty) || ok && n.Obj().Pkg() != nil && (n.Obj().Pkg() == t.pkg || t.isDep(n.Obj().Pkg())) {
				continue
			}
			open(ty)
		}
		for _, f := range t.files {
			ast.Inspect(f, func(n ast.Node) bool {
				if s, ok := n.(*ast.TypeSwitchStmt); ok {
					for _, c := range s.Body.List {
						for _, e := range c.(*ast.CaseClause).List {
							open(t.typeOf(e))
						}
					}
				}
				return true
			})
		}
	}
	return t.openMethods[name]
}

// stdReadsOf gives the entry of stdReads of fn.
func stdReadsOf(fn *types.Func) (readOnly, bool) {
	r, ok := stdReads[fn.Pkg().Path()+"."+funcKey(fn)]
	if !ok && fn.Type().(*types.Signature).Recv() == nil {
		r, ok = stdReads[fn.Pkg().Path()+".*"]
	}
	return r, ok
}

// elemsHold tells if the elements of the slice or the map e hold memory: a
// copy of it then shares that memory.
func (b *bodyFlow) elemsHold(e ast.Expr) bool {
	switch u := b.t.typeOf(e).Underlying().(type) {
	case *types.Slice:
		return holdsVisible(u.Elem())
	case *types.Map:
		return holdsVisible(u.Key()) || holdsVisible(u.Elem())
	}
	return true
}

// modelsCall tells if go2lean has a model of the call c of a function of
// the standard library: then inoutArgs gives what it writes.
func (t *translator) modelsCall(c *ast.CallExpr) bool {
	if t.stateOpOf(c) != nil {
		return true
	}
	if _, ok := t.bigMethodOf(c); ok {
		return true
	}
	fn := t.callee(c)
	m, ok := t.stdModel(fn)
	return ok && !m.sortIface
}

// callsBack tells if the call c of a function of the standard library can
// give the memory of its argument e to code of the program: a function
// argument gets an element of e, or the function calls a method of a value
// in e (fmt.Sprint calls String).
func (t *translator) callsBack(c *ast.CallExpr, e ast.Expr) bool {
	for _, a := range c.Args {
		if s, ok := t.typeOf(a).Underlying().(*types.Signature); ok {
			for i := 0; i < s.Params().Len(); i++ {
				if holdsVisible(s.Params().At(i).Type()) {
					return true
				}
			}
		}
	}
	return t.takesInterface(c) && t.methodWrites(t.typeOf(e))
}

// methodWrites tells if a method of libraryCalls of a value in a value of type
// ty can write its receiver. In an interface the value can be of each type
// of the package.
func (t *translator) methodWrites(ty types.Type) (writes bool) {
	visit := func(m *types.Func) {
		writes = writes || libraryCalls[m.Name()] && t.paramUse(m, 0)&usedWrite != 0
	}
	t.dynMethods(ty, visit)
	if t.holdsInterface(ty) {
		for _, m := range t.allMethods() {
			visit(m)
		}
	}
	return writes
}

// libraryCalls are the methods of a value of the program that the functions
// of stdReads and the functions with a model can call.
var libraryCalls = map[string]bool{"Error": true, "Format": true, "GoString": true, "String": true, "Is": true, "As": true, "Unwrap": true,
	"MarshalJSON": true, "MarshalText": true, "MarshalXML": true, "MarshalXMLAttr": true, "IsZero": true,
	"Len": true, "Less": true, "Swap": true, "Read": true, "Write": true, "Set": true, "Lock": true, "Unlock": true}

// readOnly is an entry of stdReads.
type readOnly struct {
	alias bool // a result can share the memory of an argument
	elems bool // a result has the elements of an argument, but not its memory
	from  int  // the first argument that it only reads (the receiver is 0)
}

// stdReads are the functions of the standard library with no model, or not
// for each use, that write no memory of an argument and keep none:
// pkg.F, pkg.T.M or pkg.* for each function of the package.
var stdReads = map[string]readOnly{
	"bytes.*":                                 {alias: true},
	"bytes.Clone":                             {},
	"bytes.Join":                              {},
	"bytes.Map":                               {},
	"bytes.Repeat":                            {},
	"bytes.Replace":                           {},
	"bytes.ReplaceAll":                        {},
	"bytes.ToLower":                           {},
	"bytes.ToUpper":                           {},
	"bytes.ToValidUTF8":                       {},
	"crypto/ed25519.Sign":                     {},
	"crypto/ed25519.Verify":                   {},
	"crypto/hmac.Equal":                       {},
	"crypto/md5.Sum":                          {},
	"crypto/sha1.Sum":                         {},
	"crypto/sha256.Sum224":                    {},
	"crypto/sha256.Sum256":                    {},
	"crypto/sha512.Sum384":                    {},
	"crypto/sha512.Sum512":                    {},
	"crypto/subtle.ConstantTimeCompare":       {},
	"encoding/base32.Encoding.EncodeToString": {},
	"encoding/base64.Encoding.EncodeToString": {},
	"encoding/binary.Size":                    {},
	"encoding/binary.Uvarint":                 {},
	"encoding/binary.Varint":                  {},
	"encoding/binary.bigEndian.Uint16":        {},
	"encoding/binary.bigEndian.Uint32":        {},
	"encoding/binary.bigEndian.Uint64":        {},
	"encoding/binary.littleEndian.Uint16":     {},
	"encoding/binary.littleEndian.Uint32":     {},
	"encoding/binary.littleEndian.Uint64":     {},
	"encoding/hex.Dump":                       {},
	"encoding/hex.EncodeToString":             {},
	"encoding/json.Marshal":                   {},
	"encoding/json.MarshalIndent":             {},
	"encoding/json.Valid":                     {},
	"encoding/xml.Marshal":                    {},
	"encoding/xml.MarshalIndent":              {},
	"fmt.Errorf":                              {},
	"fmt.Fprint":                              {from: 1},
	"fmt.Fprintf":                             {from: 1},
	"fmt.Fprintln":                            {from: 1},
	"fmt.Print":                               {},
	"fmt.Printf":                              {},
	"fmt.Println":                             {},
	"fmt.Sprint":                              {},
	"fmt.Sprintf":                             {},
	"fmt.Sprintln":                            {},
	"hash/adler32.Checksum":                   {},
	"hash/crc32.Checksum":                     {},
	"hash/crc32.ChecksumIEEE":                 {},
	"hash/crc32.Update":                       {},
	"hash/crc64.Checksum":                     {},
	"hash/crc64.Update":                       {},
	"io.StringWriter.WriteString":             {},
	"io.Writer.Write":                         {},
	"log.Print":                               {},
	"log.Printf":                              {},
	"log.Println":                             {},
	"maps.All":                                {elems: true},
	"maps.Clone":                              {elems: true},
	"maps.Keys":                               {elems: true},
	"maps.Values":                             {elems: true},
	"os.File.Write":                           {},
	"os.WriteFile":                            {},
	"reflect.DeepEqual":                       {},
	"reflect.TypeOf":                          {},
	"regexp.Match":                            {},
	"regexp.Regexp.Find":                      {alias: true},
	"regexp.Regexp.FindAll":                   {alias: true},
	"regexp.Regexp.FindIndex":                 {},
	"regexp.Regexp.FindSubmatch":              {alias: true},
	"regexp.Regexp.Match":                     {},
	"regexp.Regexp.ReplaceAll":                {},
	"slices.All":                              {elems: true},
	"slices.BinarySearch":                     {},
	"slices.BinarySearchFunc":                 {},
	"slices.Clone":                            {elems: true},
	"slices.Compare":                          {},
	"slices.Concat":                           {elems: true},
	"slices.Contains":                         {},
	"slices.ContainsFunc":                     {},
	"slices.Equal":                            {},
	"slices.EqualFunc":                        {},
	"slices.Index":                            {},
	"slices.IndexFunc":                        {},
	"slices.IsSorted":                         {},
	"slices.IsSortedFunc":                     {},
	"slices.Max":                              {elems: true},
	"slices.MaxFunc":                          {elems: true},
	"slices.Min":                              {elems: true},
	"slices.MinFunc":                          {elems: true},
	"slices.Values":                           {elems: true},
	"sort.Float64sAreSorted":                  {},
	"sort.IntsAreSorted":                      {},
	"sort.SearchFloat64s":                     {},
	"sort.SearchInts":                         {},
	"sort.SearchStrings":                      {},
	"sort.StringsAreSorted":                   {},
	"strings.*":                               {},
	"unicode/utf8.DecodeLastRune":             {},
	"unicode/utf8.DecodeRune":                 {},
	"unicode/utf8.FullRune":                   {},
	"unicode/utf8.RuneCount":                  {},
	"unicode/utf8.Valid":                      {},
}
