package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Function values with a state that a //lean:trusted body gives to the translated code
// (issue #1077).
//
// A function value of the model is in GoM and has no state: it gives one result for the same
// arguments. The translator rejects a function literal that writes what it captures, but not
// in the body of a trusted function, which it does not translate:
//
//	//lean:trusted
//	func counter() func() int { n := 0; return func() int { n++; return n } }
//
// With the f of counter, f() == f() has a proof, and is false in Go. So a trusted function
// that can give the translated code a function must have no function with a state in its
// body. The check does not ask if that one is the function that it gives.

// checkTrustedStateful rejects a trusted function that can give the translated code a
// function with a state.
func (f *funcCtx) checkTrustedStateful() {
	t := f.t
	if !t.handsFuncs(f.fd) {
		return
	}
	t.statefulFuncs(f.fd, func(at ast.Node, what string) {
		who := "the //lean:trusted function " + f.fd.Name.Name + " can give the translated code a function with a state"
		t.unsupportedFix(at, who,
			who+", because of "+what+": a function value of the model gives the same result for the same arguments (issue #1077)",
			"Give the values, not a function, or keep the state in a struct that the caller has, and give a function that gets a pointer to it.")
	})
}

// findStateful finds the functions of the package that can give their caller a function with
// a state. As findWriters, it is for a package that another one imports.
func (t *translator) findStateful() {
	t.stateful = map[*types.Func]bool{}
	for changed := true; changed; {
		changed = false
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if !t.stateful[fn] && t.handsFuncs(fd) {
				t.statefulFuncs(fd, func(ast.Node, string) { t.stateful[fn], changed = true, true })
			}
		})
	}
}

// handsFuncs tells if the function fd can give its caller a function: in a result, in
// memory that a parameter leads to, in an argument of a function that it gets, or in a
// variable of the package.
func (t *translator) handsFuncs(fd *ast.FuncDecl) bool {
	// opens: the body can make a T, for a type parameter T, from a function.
	opens := false
	if fd.Body != nil {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.TypeAssertExpr:
				opens = opens || n.Type != nil && holdsTypeParam(t.typeOf(n.Type))
			case *ast.TypeSwitchStmt:
				opens = true
			case *ast.StarExpr:
				opens = opens || isTypeParam(t.typeOf(n)) // *(*T)(unsafe.Pointer(&f))
			}
			return true
		})
	}
	hands := func(ty types.Type, out bool) (found bool) {
		walkFlow(ty, out, func(ty types.Type, out bool) bool {
			found = found || out && (isIterator(ty) || opens && isTypeParam(ty))
			return found
		})
		return found
	}
	fn := t.funcObj(fd)
	sig := fn.Type().(*types.Signature)
	if hands(sig.Results(), true) {
		return true
	}
	for i, p := range allParams(sig) {
		if hands(p.Type(), false) || (slices.Contains(t.inout[fn], i) || holdsHeapPtr(p.Type())) && hands(p.Type(), true) {
			return true
		}
	}
	found := false
	if fd.Body != nil {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if as, ok := n.(*ast.AssignStmt); ok {
				for _, l := range as.Lhs {
					v := rootOf(t.info, l)
					found = found || v != nil && isGlobalVar(v) && holdsFuncOnly(t.typeOf(l))
				}
			}
			return !found
		})
	}
	return found
}

// holdsHeapPtr tells if a value of type ty leads to a //lean:heap node.
func holdsHeapPtr(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isHeapPtr(ty) })
	return found
}

// rootOf gives the variable x of the place x.f[i], or nil.
func rootOf(info *types.Info, e ast.Expr) *types.Var {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			v, _ := info.ObjectOf(x).(*types.Var)
			return v
		case *ast.SelectorExpr:
			if info.Selections[x] == nil { // pkg.V
				v, _ := info.Uses[x.Sel].(*types.Var)
				return v
			}
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		default:
			return nil
		}
	}
}

// statefulFuncs calls visit for each function value in the body of fd that can have a
// state, or that go2lean does not know.
func (t *translator) statefulFuncs(fd *ast.FuncDecl, visit func(at ast.Node, what string)) {
	if fd.Body == nil {
		visit(fd.Name, "its body, which go2lean does not see")
		return
	}
	b := t.newBodyFlow(fd)
	given := map[*types.Var]bool{} // the parameters that nothing assigns: values of the translated code
	for _, p := range allParams(t.funcObj(fd).Type().(*types.Signature)) {
		given[p] = !slices.ContainsFunc(b.uses[p], b.assigned)
	}
	fromCaller := func(e ast.Expr) bool {
		if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && len(c.Args) == 1 && t.info.Types[c.Fun].IsType() {
			e = c.Args[0] // any(x)
		}
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return false
		}
		v, ok := t.info.ObjectOf(id).(*types.Var)
		// A function in an error or in an interface of the library can come from another
		// trusted function.
		return ok && given[v] && (isTypeParam(v.Type()) || !types.IsInterface(v.Type()) || t.closedSum(v.Type()))
	}
	calls := map[ast.Expr]bool{}
	silent := b.silentVars()
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			if v := t.statefulLit(n, silent); v != nil {
				visit(n, "a function literal that can write "+v.Name()+", or give its memory away")
			}
		case *ast.RangeStmt:
			// The body of the loop is a function that n.X gets, and it must not get called
			// after it gives false.
			if isFuncType(t.typeOf(n.X)) && !t.rangesStd(n.X) && leavesLoop(n) {
				visit(n, "the body of a loop over a function, which can stop")
			}
		case *ast.TypeAssertExpr:
			if n.Type != nil && holdsFuncOnly(t.typeOf(n.Type)) && !fromCaller(n.X) {
				visit(n, "the function in an interface, which go2lean does not know")
			}
		case *ast.TypeSwitchStmt:
			var x ast.Expr
			switch s := n.Assign.(type) {
			case *ast.ExprStmt:
				x = s.X
			case *ast.AssignStmt:
				x = s.Rhs[0]
			}
			for _, c := range n.Body.List {
				for _, e := range c.(*ast.CaseClause).List {
					if ty := t.typeOf(e); ty != nil && holdsFuncOnly(ty) && !fromCaller(ast.Unparen(x).(*ast.TypeAssertExpr).X) {
						visit(e, "the function in an interface, which go2lean does not know")
					}
				}
			}
		case *ast.CallExpr:
			calls[ast.Unparen(n.Fun)] = true
			if t.info.Types[n.Fun].IsType() {
				return true
			}
			if fn := t.callee(n); fn != nil {
				if isPkgFunc(t.info, n, "errors", "As") && holdsFuncOnly(t.typeOf(n.Args[1])) {
					visit(n, "the function in an error, which go2lean does not know")
				}
				if what := t.givesStateful(fn, t.typeOf(n)); what != "" {
					visit(n, what)
				}
			}
		case *ast.SelectorExpr:
			s := t.info.Selections[n]
			if s != nil && s.Kind() == types.MethodVal && !calls[n] && b.statefulMethod(n, s.Obj().(*types.Func), fromCaller(n.X)) {
				visit(n, "the method "+n.Sel.Name+" of a value that it can write")
			}
			if v, ok := t.info.Uses[n.Sel].(*types.Var); ok && s == nil && v.Pkg() != t.pkg && !isStdPath(v.Pkg().Path()) && holdsFuncOnly(v.Type()) && !b.onlyCalled(n) {
				visit(n, "the function in "+v.Name()+", which go2lean does not know")
			}
		}
		return true
	})
}

// givesStateful tells why the call of fn with the result type ty can give a function with
// a state, or gives "".
func (t *translator) givesStateful(fn *types.Func, ty types.Type) string {
	name := "a function from " + fn.Name()
	if fn.Pkg() != nil {
		name = "a function from " + fn.Pkg().Name() + "." + fn.Name()
	}
	sig := fn.Type().(*types.Signature)
	switch {
	case t.isStd(fn) || t.otherModule(fn.Pkg()):
		// The functions that these give have the state of their arguments only: slices.Values(s),
		// sync.OnceValue(f), json.Marshal.
		if !holdsFuncOnly(ty) || t.isStd(fn) && t.isSameStd(fn) && !slices.Contains([]string{"context", "errors", "reflect"}, fn.Pkg().Path()) {
			return ""
		}
		return name + ", which go2lean does not know"
	case sig.Recv() != nil && types.IsInterface(sig.Recv().Type()):
		if holdsFuncOnly(ty) {
			return name + ", which go2lean does not know"
		}
	case t.isDep(fn.Pkg()):
		t.depInOut(fn) // analyses the package
		if s := t.opts.depSum[fn.Pkg().Path()][funcKey(fn)]; s == nil && holdsFuncOnly(ty) || s != nil && s.stateful {
			return name + ", which can have a state"
		}
	case t.stateful[fn.Origin()]:
		return name + ", which can have a state"
	}
	return ""
}

// statefulLit gives a variable out of the function literal lit that lit can write, or
// whose memory it can write or give away, or nil. It looks at lit as at a function of the
// package that has the variable as a parameter. silent are from silentVars.
func (t *translator) statefulLit(lit *ast.FuncLit, silent map[*types.Var]bool) *types.Var {
	name := &ast.Ident{NamePos: lit.Pos(), Name: "func"}
	t.info.Defs[name] = types.NewFunc(lit.Pos(), t.pkg, name.Name, t.typeOf(lit).(*types.Signature))
	defer delete(t.info.Defs, name)
	b := t.newBodyFlow(&ast.FuncDecl{Name: name, Type: lit.Type, Body: lit.Body})
	var vars []*types.Var
	for v := range b.uses {
		if !v.IsField() && !isGlobalVar(v) && !silent[v] && (v.Pos() < lit.Pos() || lit.End() <= v.Pos()) {
			vars = append(vars, v)
		}
	}
	slices.SortFunc(vars, func(v, w *types.Var) int { return int(v.Pos() - w.Pos()) })
	for _, v := range vars {
		hasChan := false
		typesIn(v.Type(), func(ty types.Type) {
			_, ok := ty.Underlying().(*types.Chan)
			hasChan = hasChan || ok
		})
		if hasChan || slices.ContainsFunc(b.uses[v], func(id *ast.Ident) bool {
			return b.isTarget(id) || b.methodWrites(id)
		}) {
			return v
		}
		// A function that lit captures holds no memory for param. It is one of the body, with its
		// own check, or of the caller.
		if b.param(v)&givesOrWrites != 0 {
			return v
		}
	}
	return nil
}

// silentVars gives the variables that the function literals of the body write and never look
// at: n in g(func(x int) { n += x }). No result of a call of the literal shows them.
func (b *bodyFlow) silentVars() map[*types.Var]bool {
	t := b.t
	silent := map[*types.Var]bool{}
	addressed := (&funcCtx{t: t, fd: b.fd}).addressedVars()
	for v, ids := range b.uses {
		silent[v] = !addressed[v] && !slices.ContainsFunc(ids, func(id *ast.Ident) bool {
			lit := b.litAround(id)
			return lit != nil && (v.Pos() < lit.Pos() || lit.End() <= v.Pos()) && !b.onlyAdds(id)
		})
	}
	return silent
}

// litAround gives the innermost function literal around n, or nil.
func (b *bodyFlow) litAround(n ast.Node) *ast.FuncLit {
	for n = b.parent[n]; n != nil; n = b.parent[n] {
		if lit, ok := n.(*ast.FuncLit); ok {
			return lit
		}
	}
	return nil
}

// onlyAdds tells if the use id of a variable is one of v = x, v += x for an operator that
// cannot panic, v++ and v = append(v, x).
func (b *bodyFlow) onlyAdds(id *ast.Ident) bool {
	switch p := b.parent[id].(type) {
	case *ast.IncDecStmt:
		return true
	case *ast.AssignStmt:
		return slices.Contains(p.Lhs, ast.Expr(id)) && slices.Contains([]token.Token{token.ASSIGN, token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN}, p.Tok)
	case *ast.CallExpr:
		as, ok := b.parent[p].(*ast.AssignStmt)
		if !ok || !isBuiltinCall(b.t.info, p, "append") || p.Args[0] != ast.Expr(id) || len(as.Lhs) != 1 || as.Tok != token.ASSIGN {
			return false
		}
		l, ok := as.Lhs[0].(*ast.Ident)
		return ok && b.t.info.Uses[l] == b.t.info.Uses[id]
	}
	return false
}

// onlyCalled tells if the body, out of its function literals, only calls the function in
// the variable e of another package, or looks at another part of e.
func (b *bodyFlow) onlyCalled(e ast.Expr) bool {
	if b.litAround(e) != nil {
		return false
	}
	for {
		switch p := b.parent[e].(type) {
		case *ast.ParenExpr:
			e = p
		case *ast.StarExpr:
			e = p
		case *ast.IndexExpr:
			if p.X != e {
				return false
			}
			e = p
		case *ast.SelectorExpr:
			if s := b.t.info.Selections[p]; s != nil && s.Kind() == types.MethodVal {
				c, ok := b.parent[p].(*ast.CallExpr)
				return ok && c.Fun == ast.Expr(p) // givesStateful has the call
			}
			e = p
		case *ast.CallExpr:
			return p.Fun == e && !holdsFuncOnly(b.t.typeOf(p)) || isBuiltinCall(b.t.info, p, "len")
		default:
			return false
		}
		if !holdsFuncOnly(b.t.typeOf(e)) {
			return true // a number in it
		}
	}
}

// methodWrites tells if e, a variable, is the receiver of a method that gets its address
// and can write it: e.f.Add(1), for an atomic.Int64.
func (b *bodyFlow) methodWrites(e ast.Expr) bool {
	t := b.t
	for {
		switch p := b.parent[e].(type) {
		case *ast.ParenExpr:
			e = p
		case *ast.IndexExpr:
			if p.X != e {
				return false
			}
			e = p
		case *ast.UnaryExpr:
			return p.Op == token.AND
		case *ast.SelectorExpr:
			s := t.info.Selections[p]
			if s == nil || s.Kind() == types.FieldVal {
				e = p
				continue
			}
			fn := s.Obj().(*types.Func)
			_, ptr := types.Unalias(fn.Type().(*types.Signature).Recv().Type()).(*types.Pointer)
			return ptr && t.writesReceiver(fn)
		default:
			return false
		}
	}
}

// writesReceiver tells if the method fn can write the memory of its receiver.
func (t *translator) writesReceiver(fn *types.Func) bool {
	if t.isStd(fn) || t.otherModule(fn.Pkg()) {
		r, ok := stdReadsOf(fn)
		return !ok || r.from > 0
	}
	return t.paramUse(fn, 0)&givesOrWrites != 0
}

// statefulMethod tells if the method value sel, for the method fn, can have a state: its
// receiver has memory that it can write or give away.
func (b *bodyFlow) statefulMethod(sel *ast.SelectorExpr, fn *types.Func, fromCaller bool) bool {
	recv := fn.Type().(*types.Signature).Recv().Type()
	if types.IsInterface(recv) {
		return !fromCaller
	}
	return holdsVisible(recv) && b.t.writesReceiver(fn)
}

// rangesStd tells if x is a call of the standard library, which gives an iterator.
func (t *translator) rangesStd(x ast.Expr) bool {
	c, ok := ast.Unparen(x).(*ast.CallExpr)
	return ok && t.isStdCall(c)
}

// leavesLoop tells if the body of the loop can stop the loop before its end.
func leavesLoop(loop *ast.RangeStmt) (found bool) {
	var stack []ast.Node
	ast.Inspect(loop.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if _, ok := n.(*ast.FuncLit); ok {
			return false
		}
		stack = append(stack, n)
		switch n := n.(type) {
		case *ast.ReturnStmt:
			found = true
		case *ast.BranchStmt:
			inner := slices.ContainsFunc(stack, func(n ast.Node) bool {
				switch n.(type) {
				case *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
					return true
				}
				return false
			})
			found = found || n.Label != nil || n.Tok == token.BREAK && !inner
		}
		return true
	})
	return found
}
