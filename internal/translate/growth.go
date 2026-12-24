package translate

import (
	"go/ast"
	"go/types"
)

// What a function does to the length of the slices that its caller gives it
// (issue #980).
//
// append(x, v) writes the memory of x past its length, so only a longer
// slice of that memory sees the write. deepWrites does not count it. But the
// slice can be shorter than another name of its memory: the caller, or a
// function that it called before, can have cut it.
//
//	b := p.a; p.a = p.a[:0]; p.add(5); return b[0]   // add appends to p.a
//
// So a call of add is a write past the length of p.a for the checks of
// copies (checkSharedCopies), which know which names can be longer. A
// function that both cuts a slice and appends to it writes the elements that
// the slice had, as p.a[0] = v does: deepWrites is true for it.

// growth is what a function does with the memory of its parameters (the
// receiver is 0). -1 stands for memory that the check cannot follow, and
// then each parameter counts.
type growth struct {
	// appends: the function can append to a slice of that memory.
	appends map[int]bool
	// shrinks: it can give a place a slice of that memory that ends before
	// the memory does (x[:i]).
	shrinks map[int]bool
}

func newGrowth() *growth {
	return &growth{appends: map[int]bool{}, shrinks: map[int]bool{}}
}

// growthHas tells whether the set, appends or shrinks of a growth, has the
// parameter k.
func growthHas(set map[int]bool, k int) bool { return set[k] || set[-1] }

// findGrowth computes growth for the functions of the package, to a fixed
// point over the calls.
func (t *translator) findGrowth() {
	t.growth = map[*types.Func]*growth{}
	type item struct {
		fd *ast.FuncDecl
		fn *types.Func
		fl *shareFlow
	}
	var items []item
	for _, file := range t.files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			fn, ok := t.info.Defs[fd.Name].(*types.Func)
			if !ok {
				continue
			}
			g := newGrowth()
			t.growth[fn] = g
			if docHas(fd.Doc, "//lean:trusted") {
				for i, use := range t.paramUses[fn] {
					if use&usedWrite != 0 {
						g.appends[i], g.shrinks[i] = true, true
					}
				}
			}
			items = append(items, item{fd, fn, t.newShareFlow(fd, fn)})
		}
	}
	for changed := true; changed; {
		changed = false
		for _, it := range items {
			g := t.growth[it.fn]
			// mark adds the parameters whose memory e can share to set.
			mark := func(set map[int]bool, e ast.Expr, lit bool) {
				out := map[int]bool{}
				if id, _ := t.placeRoot(e); lit && id != nil && !it.fl.outsideLits(it.fl.obj(id)) {
					out[-1] = true // a variable of a function literal
				}
				it.fl.shares(e, 0, out, map[*types.Var]bool{})
				for k := range out {
					if k < 0 {
						k = -1
					}
					if !set[k] {
						set[k], changed = true, true
					}
				}
			}
			t.eachGrowth(it.fd.Body, func(e ast.Expr, appends, shrinks, lit bool) {
				if appends {
					mark(g.appends, e, lit)
				}
				if shrinks {
					mark(g.shrinks, e, lit)
				}
			})
		}
	}
}

// outsideLits tells whether v is not a variable of a function literal of the
// body: the flow does not have the values of those.
func (fl *shareFlow) outsideLits(v *types.Var) bool {
	if v == nil {
		return false
	}
	out := true
	ast.Inspect(fl.body, func(n ast.Node) bool {
		if l, ok := n.(*ast.FuncLit); ok && in(l, posNode(v.Pos())) {
			out = false
		}
		return out
	})
	return out
}

// eachGrowth calls f for each slice that the body appends to or cuts, itself
// or in a call. lit: in a function literal.
func (t *translator) eachGrowth(body ast.Node, f func(e ast.Expr, appends, shrinks, lit bool)) {
	lits := 0
	var stack []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			if _, ok := stack[len(stack)-1].(*ast.FuncLit); ok {
				lits--
			}
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		switch n := n.(type) {
		case *ast.FuncLit:
			lits++
		case *ast.SliceExpr:
			if _, ok := t.typeOf(n.X).Underlying().(*types.Slice); ok && truncated(t, n) && !t.readsPart(stack) {
				f(n.X, false, true, lits > 0)
			}
		case *ast.CallExpr:
			if t.isBuiltinAppend(n) && len(n.Args) > 0 {
				if !newSlice(t, n.Args[0]) {
					f(n.Args[0], true, false, lits > 0)
				}
				return true
			}
			if a, _ := t.appendArg(n); a != nil {
				if !newSlice(t, a) {
					f(a, true, false, lits > 0)
				}
			}
			for _, a := range t.callGrowth(n) {
				f(a.e, a.appends, a.shrinks, lits > 0)
			}
		}
		return true
	})
}

// readsPart tells whether the slice expression at the top of the stack is
// only read where it is: append(a, x[:i]...), copy(a, x[:i]), len(x[:i]),
// string(x[:i]), x[:i][k] or a range over it.
func (t *translator) readsPart(stack []ast.Node) bool {
	e := stack[len(stack)-1].(ast.Expr)
	i := len(stack) - 2
	for ; i > 0; i-- {
		p, ok := stack[i].(*ast.ParenExpr)
		if !ok {
			break
		}
		e = p
	}
	if i < 0 {
		return false
	}
	switch p := stack[i].(type) {
	case *ast.RangeStmt:
		// The value of the loop does not hold the slice itself.
		return p.X == e
	case *ast.CallExpr:
		if tv, ok := t.info.Types[p.Fun]; ok && tv.IsType() {
			return isString(tv.Type)
		}
		for _, b := range []string{"len", "cap"} {
			if isBuiltinCall(t.info, p, b) {
				return true
			}
		}
		if isBuiltinCall(t.info, p, "copy") {
			return true // it writes only the elements of the part
		}
		return t.isBuiltinAppend(p) && p.Ellipsis.IsValid() && p.Args[0] != e
	}
	return false
}

// argGrowth is what a call does with the argument e.
type argGrowth struct {
	e                ast.Expr
	appends, shrinks bool
}

// callGrowth gives the arguments of a call (the receiver first) that the
// called function appends to or cuts. A function that is not known, such as
// a function value, can append to each one: the check of its body rejects
// other writes.
func (t *translator) callGrowth(c *ast.CallExpr) []argGrowth {
	if tv, ok := t.info.Types[c.Fun]; ok && (tv.IsType() || tv.IsBuiltin()) {
		return nil
	}
	args := c.Args
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if s, ok := t.info.Selections[sel]; ok && s.Kind() == types.MethodVal {
			args = append([]ast.Expr{sel.X}, args...)
		}
	}
	var gs []*growth
	params := len(args)
	fn := t.callee(c)
	switch {
	case fn == nil:
		gs = []*growth{{appends: map[int]bool{-1: true}}}
	case !t.isProgramFunc(fn):
		return nil // appendArg has the ones that append
	default:
		sig := fn.Type().(*types.Signature)
		params = len(allParams(sig))
		if sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
			if it, _ := t.ifaceCall(c); it == nil {
				gs = []*growth{{appends: map[int]bool{-1: true}}}
			}
			for _, m := range t.implMethods(c) {
				gs = append(gs, t.growthOf(m))
			}
		} else {
			gs = []*growth{t.growthOf(fn)}
		}
	}
	var out []argGrowth
	for i, a := range args {
		k := min(i, params-1) // the arguments of a ... parameter
		r := argGrowth{e: a}
		for _, g := range gs {
			r.appends = r.appends || growthHas(g.appends, k)
			r.shrinks = r.shrinks || growthHas(g.shrinks, k)
		}
		if ty := t.typeOf(a); (r.appends || r.shrinks) && ty != nil && !types.IsInterface(ty) && mayHold(ty) {
			out = append(out, r)
		}
	}
	return out
}

// growthOf gives the growth of a function of the program.
func (t *translator) growthOf(fn *types.Func) *growth {
	fn = fn.Origin()
	var g *growth
	if t.isDep(fn.Pkg()) {
		t.depInOut(fn) // analyses the package
		g = t.opts.depGrow[fn.Pkg().Path()][funcKey(fn)]
	} else {
		if t.growth == nil {
			t.findGrowth()
		}
		g = t.growth[fn]
	}
	if g == nil {
		return &growth{appends: map[int]bool{-1: true}, shrinks: map[int]bool{-1: true}}
	}
	return g
}

// bodyShrinks tells whether the body can cut a slice, itself or in a call.
func (t *translator) bodyShrinks(body ast.Node) bool {
	found := false
	t.eachGrowth(body, func(_ ast.Expr, _, shrinks, _ bool) { found = found || shrinks })
	return found
}
