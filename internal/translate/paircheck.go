package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// pairCheck is what checkPairs needs to give the errors of a body.
type pairCheck struct {
	f      *funcCtx
	lc     *localCopies
	writes map[ast.Node][]writeAt // by the statement
	seen   map[token.Position]bool
	lit    bool
}

const (
	pairWrite = "a write to memory that has a second name"
	pairWhy   = "in Go the write is seen through both names, and the model writes only one of two copies (use one name, or copy the memory)"
)

// checkPairs rejects the writes of a body to memory with two names that the
// other checks of copies do not follow (issue #913): two results of a call,
// two fields of a literal, or two copies of one place. writes are the writes
// of the body, and seen the positions that have an error.
func (f *funcCtx) checkPairs(lc *localCopies, writes []writeAt, seen map[token.Position]bool) {
	t := f.t
	body := lc.body
	c := &pairCheck{f: f, lc: lc, writes: map[ast.Node][]writeAt{}, seen: seen}
	for _, w := range writes {
		c.writes[w.at] = append(c.writes[w.at], w)
	}
	fd := f.fd
	sig, ft, fn := f.sig, fd.Type, (*types.Func)(nil)
	var inout []int
	if body != fd.Body {
		c.lit = true
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if lit, ok := n.(*ast.FuncLit); ok && lit.Body == body {
				sig, _ = t.info.Types[lit].Type.(*types.Signature)
				ft = lit.Type
			}
			return true
		})
	} else {
		fn = t.funcObj(fd)
		inout = t.inout[fn]
	}
	fl := t.newPairFlow(body, sig, ft, inout)
	fl.check = c
	fl.run(t.globalPairs())
	f.checkFuncPairs(fl, fn)
	fl.checkPacked()
}

// checkPacked rejects a call of a variadic function that writes the memory
// behind the elements of its ... parameter, as func Set(a ...*T) { a[0].n =
// 5 } does: Go puts the arguments in a new slice, but the memory behind them
// is that of the caller, and the model does not give it back.
func (fl *pairFlow) checkPacked() {
	t := fl.t
	ast.Inspect(fl.body, func(n ast.Node) bool {
		if _, ok := n.(*ast.FuncLit); ok {
			return false // checked on its own
		}
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		fn := t.calledFunc(c)
		if fn == nil {
			return true
		}
		k := packedParam(c, fn)
		if k < 0 || !fl.writesArg(c, k) || !t.deepWrites(fn, k) {
			return true
		}
		for _, a := range c.Args[min(fn.Type().(*types.Signature).Params().Len()-1, len(c.Args)):] {
			pos := t.fset.Position(a.Pos())
			if v := fl.value(a); (len(v.leaves) > 0 || len(v.rels) > 0) && !fl.check.seen[pos] {
				fl.check.seen[pos] = true
				t.unsupportedShared(a, "an argument of a ... parameter, where the function writes the memory behind the argument: in Go the caller sees the write, and the model loses it (give the function a slice, f(a...), or a parameter of its own)", RuleSummary)
			}
		}
		return true
	})
}

// writes checks the writes of the statement at in the state before it.
func (fl *pairFlow) writes(at ast.Node, s shareState) {
	if fl.check == nil || fl.quiet > 0 || s == nil {
		return
	}
	c := fl.check
	for _, w := range c.writes[at] {
		fl.write(w, s, false)
	}
	// A function literal can run at any time after this statement: its
	// writes to the memory of a variable around it.
	inspectHead(at, func(n ast.Node) {
		lit, ok := n.(*ast.FuncLit)
		if !ok {
			return
		}
		for st, ws := range c.writes {
			if !in(lit.Body, st) {
				continue
			}
			for _, w := range ws {
				if r := c.f.rootVar(w.e); r != nil && !in(lit, posNode(r.Pos())) {
					fl.write(w, s, true)
				}
			}
		}
	})
}

// inspectHead visits the expressions of the statement n that run before the
// statements in it.
func inspectHead(n ast.Node, visit func(ast.Node)) {
	ast.Inspect(n, func(m ast.Node) bool {
		if m == nil {
			return false
		}
		if _, ok := m.(*ast.BlockStmt); ok {
			return false
		}
		if st, ok := m.(ast.Stmt); ok && m != n {
			_ = st
			return false
		}
		visit(m)
		_, lit := m.(*ast.FuncLit)
		return !lit
	})
}

// write checks the write w in the state s. later: it can run at any time
// after s.
func (fl *pairFlow) write(w writeAt, s shareState, later bool) {
	c := fl.check
	f := c.f
	t := fl.t
	p, ok := fl.writePlace(w.e)
	if !ok {
		return
	}
	pos := t.fset.Position(w.n.Pos())
	if c.seen[pos] {
		return
	}
	call, isCall := w.n.(ast.Expr)
	isCall = isCall && w.elem && !w.appends && !isPlaceWrite(w)
	for _, r := range s.sorted() {
		for _, r := range []sharePair{r, r.flip()} {
			if r.a.v != p.v || !comparablePaths(r.a.path, p.path) {
				continue
			}
			// The write reaches the memory past a, not only a itself.
			if n := refSteps(r.a.path); n > w.level || n == w.level && !r.cell {
				continue
			}
			if w.appends && !r.bLong {
				continue // only a longer slice sees an append
			}
			u := r.b.v
			switch g, ghost := fl.ghostOf[u]; {
			case ghost && (fl.params[g] == p.v || fl.inout[fl.params[g]]):
				// The memory of the parameter that the caller gets back.
				continue
			case ghost, later, isGlobalVar(u):
			case u == p.v && fl.inout[u]:
			case isCall && in(w.at, call) && usesVar(t, w.at, u):
				// The call can read it.
			case u.Pos() == token.NoPos:
				continue // the value of a range: checkRangeValue
			case !f.liveAfter(u, w.at):
				continue
			}
			c.seen[pos] = true
			t.unsupportedShared(w.n, pairWrite+", "+fl.name(r.b)+": "+pairWhy, RuleHeap)
			return
		}
	}
}

// isPlaceWrite: the write is an assignment, not a call.
func isPlaceWrite(w writeAt) bool {
	_, assign := w.at.(*ast.AssignStmt)
	_, inc := w.at.(*ast.IncDecStmt)
	return (assign || inc) && w.n == w.e
}

func usesVar(t *translator, n ast.Node, v *types.Var) bool {
	found := false
	ast.Inspect(n, func(m ast.Node) bool {
		if id, ok := m.(*ast.Ident); ok && t.info.Uses[id] == v {
			found = true
		}
		return !found
	})
	return found
}

// name gives a place as text, for an error.
func (fl *pairFlow) name(p sharePlace) string {
	var b strings.Builder
	b.WriteString(p.v.Name())
	for _, s := range p.path {
		switch {
		case s == "*":
		case isIndexStep(s):
			b.WriteString("[…]")
		default:
			b.WriteString(s)
		}
	}
	return b.String()
}

// checkGlobals rejects an assignment that gives a variable of the package
// memory with another name.
func (fl *pairFlow) checkGlobals(s shareState, dests map[int]pairDest, at ast.Node) {
	c := fl.check
	if c == nil || fl.quiet > 0 || s == nil {
		return
	}
	pos := fl.t.fset.Position(at.Pos())
	for _, d := range dests {
		if !isGlobalVar(d.at.v) || c.seen[pos] {
			continue
		}
		for _, r := range s.sorted() {
			for _, r := range []sharePair{r, r.flip()} {
				if r.a.v != d.at.v || !comparablePaths(r.a.path, d.at.path) {
					continue
				}
				u := r.b.v
				if _, ghost := fl.ghostOf[u]; !ghost && !isGlobalVar(u) && !fl.inout[u] && !c.f.liveAfter(u, at) {
					continue
				}
				if c.seen[pos] {
					continue
				}
				c.seen[pos] = true
				fl.t.unsupportedShared(at, "a variable of the package gets memory that has a second name, "+fl.name(r.b)+": in Go a write through one name is seen through the other, and the model has two copies (store a new value)", RuleHeap)
			}
		}
	}
}

// checkLeave rejects a parameter that the caller gets back with memory that
// has a second name.
func (fl *pairFlow) checkLeave(s shareState, at ast.Node) {
	c := fl.check
	if c == nil || fl.quiet > 0 {
		return
	}
	pos := fl.t.fset.Position(at.Pos())
	if _, end := at.(*ast.BlockStmt); end {
		at = c.f.fd.Name
		pos = fl.t.fset.Position(at.Pos())
	}
	for _, r := range s.sorted() {
		for _, r := range []sharePair{r, r.flip()} {
			if !fl.inout[r.a.v] || c.seen[pos] {
				continue
			}
			u := r.b.v
			g, ghost := fl.ghostOf[u]
			if ghost && fl.params[g] == r.a.v {
				continue // its own memory
			}
			if !ghost && !fl.inout[u] && !isGlobalVar(u) {
				continue
			}
			if !isGlobalVar(u) && fl.onlyParam(r) {
				continue // only for some types T: the caller knows (stores)
			}
			c.seen[pos] = true
			fl.t.unsupportedShared(at, "the parameter "+fl.name(r.a)+", which the caller gets back, holds memory that has a second name, "+fl.name(r.b)+": in Go a write through one name is seen through the other, and the model gives the caller two copies (store a new value)", RuleHeap)
		}
	}
}

// onlyParam tells whether the memory of the pair r is in values whose type is
// a type parameter.
func (fl *pairFlow) onlyParam(r sharePair) bool {
	return r.param || !r.cell && !fl.holdsNow(r.a) && !fl.holdsNow(r.b)
}

// holdsNow tells whether the value at p holds memory for each type that a
// type parameter can stand for.
func (fl *pairFlow) holdsNow(p sharePlace) bool {
	ty := fl.typeAt(p)
	if ty == nil {
		return true
	}
	_, param := types.Unalias(ty).(*types.TypeParam)
	return !param && fl.holds(ty)
}

// checkFuncPairs rejects a function whose results share memory with each
// other where the caller does not know the function: a function literal, a
// function or a method used as a value, and a method that an interface can
// call.
func (f *funcCtx) checkFuncPairs(fl *pairFlow, fn *types.Func) {
	t := f.t
	c := fl.check
	const what = " whose results share memory with each other: the caller cannot know it, and the model gives it two copies (return a copy of the memory)"
	reject := func(at ast.Node, s string) {
		if pos := t.fset.Position(at.Pos()); !c.seen[pos] {
			c.seen[pos] = true
			t.unsupportedShared(at, s+what, RuleSummary)
		}
	}
	if c.lit {
		if _, _, ok := selfShares(fl.sum); ok {
			reject(fl.body, "a function literal")
		}
		return
	}
	calls := map[ast.Expr]bool{}
	use := func(id *ast.Ident) {
		g, ok := t.info.Uses[id].(*types.Func)
		if !ok || calls[id] || g.Pkg() == nil {
			return
		}
		if sum, ok := t.shareSumOf(g); ok {
			if _, _, ok := selfShares(sum); ok {
				reject(id, "the function value "+id.Name)
			}
		}
	}
	scan := func(n ast.Node) {
		ast.Inspect(n, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CallExpr:
				fun := ast.Unparen(n.Fun)
				switch x := fun.(type) {
				case *ast.IndexExpr:
					fun = ast.Unparen(x.X)
				case *ast.IndexListExpr:
					fun = ast.Unparen(x.X)
				}
				calls[fun] = true
				if sel, ok := fun.(*ast.SelectorExpr); ok {
					calls[sel.Sel] = true
				}
			case *ast.Ident:
				use(n)
			}
			return true
		})
	}
	scan(f.fd.Body)
	f.checkDepPairs(reject)
	if fn == nil {
		return
	}
	if _, _, ok := selfShares(t.shareSums[fn]); !ok {
		return
	}
	if f.fd.Recv != nil && t.interfaceMethod(fn.Name()) {
		reject(f.fd.Name, "a method that an interface can call,")
	}
	// A function value in the declaration of a variable of the package.
	for _, file := range t.files {
		for _, d := range file.Decls {
			if gd, ok := d.(*ast.GenDecl); ok {
				ast.Inspect(gd, func(n ast.Node) bool {
					if call, ok := n.(*ast.CallExpr); ok {
						calls[ast.Unparen(call.Fun)] = true
					}
					if id, ok := n.(*ast.Ident); ok && !calls[id] && t.info.Uses[id] == fn {
						reject(f.fd.Name, "a function used as a value,")
					}
					return true
				})
			}
		}
	}
}

// checkDepPairs rejects a call through an interface that a method of another
// package can implement, if the results of the method share memory with each
// other: that package does not know the interface.
func (f *funcCtx) checkDepPairs(reject func(ast.Node, string)) {
	t := f.t
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		if !ok {
			return true
		}
		s, ok := t.info.Selections[sel]
		if !ok || s.Kind() != types.MethodVal || !types.IsInterface(s.Recv()) || !t.depSelfMethod(sel.Sel.Name) {
			return true
		}
		reject(c, "a call through an interface that can call a method "+sel.Sel.Name+" of another package")
		return true
	})
}

// depSelfMethod tells whether a type of another package of the program has a
// method with this name whose results share memory with each other.
func (t *translator) depSelfMethod(name string) bool {
	seen := map[*types.Package]bool{}
	found := false
	var scan func(p *types.Package)
	scan = func(p *types.Package) {
		if seen[p] || found || p != t.pkg && !t.isDep(p) {
			return
		}
		seen[p] = true
		if p != t.pkg {
			for _, n := range p.Scope().Names() {
				tn, ok := p.Scope().Lookup(n).(*types.TypeName)
				if !ok {
					continue
				}
				named, ok := types.Unalias(tn.Type()).(*types.Named)
				if !ok {
					continue
				}
				for i := 0; i < named.NumMethods(); i++ {
					if m := named.Method(i); m.Name() == name {
						if sum, ok := t.shareSumOf(m); ok {
							_, _, self := selfShares(sum)
							found = found || self
						}
					}
				}
			}
		}
		for _, q := range p.Imports() {
			scan(q)
		}
	}
	scan(t.pkg)
	return found
}

// interfaceMethod tells whether an interface that the package can see has a
// method with this name.
func (t *translator) interfaceMethod(name string) bool {
	if t.ifaceNames == nil {
		t.ifaceNames = map[string]bool{}
		add := func(ty types.Type) {
			if it, ok := ty.Underlying().(*types.Interface); ok {
				for i := 0; i < it.NumMethods(); i++ {
					t.ifaceNames[it.Method(i).Name()] = true
				}
			}
		}
		for _, tv := range t.info.Types {
			if tv.IsType() && tv.Type != nil {
				add(tv.Type)
			}
		}
		seen := map[*types.Package]bool{}
		var scan func(p *types.Package)
		scan = func(p *types.Package) {
			if seen[p] {
				return
			}
			seen[p] = true
			if p != t.pkg && !t.isDep(p) {
				return
			}
			for _, n := range p.Scope().Names() {
				if tn, ok := p.Scope().Lookup(n).(*types.TypeName); ok {
					add(tn.Type())
				}
			}
			for _, q := range p.Imports() {
				scan(q)
			}
		}
		scan(t.pkg)
	}
	return t.ifaceNames[name]
}
