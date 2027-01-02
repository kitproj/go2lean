package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// A write through a pointer that comes out of an interface value (issue #1962):
//
//	var errF error = &failure{1}
//
//	func pick() error { return errF }
//
//	f := pick().(*failure)
//	f.code = 2 // also the code of errF
//
// The checks of shared memory do not follow an interface value through each call, so a function can give
// one that a variable, a field or another value has too. So go2lean permits such a write only if it sees
// that the value is new: each place where the pointer can come from is a literal, a new, or a call of a
// function of the package that gives one. A parameter is fine here: the other checks know its names.

// madeHere tells where the values of the variables of one function come from.
type madeHere struct {
	t      *translator
	srcs   map[*types.Var][]varSrc
	params map[*types.Var]bool
	lit    map[*types.Var]bool // the parameters of the function literals
	// returns are the values of each return, and named the named results.
	returns []*ast.ReturnStmt
	named   []*types.Var
	busy    map[*types.Var]bool
	// ptrs: only a pointer to an error type counts in a value, and not an interface in it.
	ptrs bool
}

// varSrc is a value that a variable takes: the result res of e. part: it goes in a field or an element,
// or is an element of e. With no e, a call can put any value in the variable.
type varSrc struct {
	e    ast.Expr
	res  int
	part bool
	from bool // the variable is an element of e
	own  bool // the call is of a function of the package with a body, which store checks
}

func (t *translator) newMadeHere(fd *ast.FuncDecl) *madeHere {
	m := &madeHere{t: t, srcs: map[*types.Var][]varSrc{}, params: map[*types.Var]bool{}, lit: map[*types.Var]bool{}, busy: map[*types.Var]bool{}}
	for _, p := range allParams(t.funcObj(fd).Signature()) {
		m.params[p] = true
	}
	if fd.Type.Results != nil {
		for _, f := range fd.Type.Results.List {
			for _, id := range f.Names {
				m.named = append(m.named, m.obj(id))
			}
		}
	}
	add := func(l ast.Expr, s varSrc) {
		id, path := t.placeRoot(l)
		if id == nil {
			return
		}
		if v := m.obj(id); v != nil {
			s.part = s.part || path
			m.srcs[v] = append(m.srcs[v], s)
		}
	}
	values := func(ls, rs []ast.Expr) {
		for i, l := range ls {
			if len(ls) == len(rs) {
				add(l, varSrc{e: rs[i]})
			} else if len(rs) == 1 {
				add(l, varSrc{e: rs[0], res: i})
			}
		}
	}
	lits := 0
	var walk func(n ast.Node) bool
	walk = func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			for _, p := range allParams(t.typeOf(n).(*types.Signature)) {
				m.lit[p] = true
			}
			lits++
			ast.Inspect(n.Body, walk)
			lits--
			return false
		case *ast.ReturnStmt:
			if lits == 0 {
				m.returns = append(m.returns, n)
			}
		case *ast.AssignStmt:
			values(n.Lhs, n.Rhs)
		case *ast.ValueSpec:
			ids := make([]ast.Expr, len(n.Names))
			for i, id := range n.Names {
				ids[i] = id
			}
			values(ids, n.Values)
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{n.Key, n.Value} {
				if l != nil {
					add(l, varSrc{e: n.X, from: true})
				}
			}
		case *ast.TypeSwitchStmt:
			if a, ok := n.Assign.(*ast.AssignStmt); ok {
				for _, c := range n.Body.List {
					if v, ok := t.info.Implicits[c].(*types.Var); ok {
						m.srcs[v] = append(m.srcs[v], varSrc{e: a.Rhs[0]})
					}
				}
			}
		case *ast.CallExpr:
			for _, a := range t.inoutArgs(n) {
				add(a, varSrc{part: true, own: t.ownBody(t.callee(n))})
			}
			if isBuiltinCall(t.info, n, "copy") && len(n.Args) == 2 {
				add(n.Args[0], varSrc{e: n.Args[1], part: true})
			}
		}
		return true
	}
	ast.Inspect(fd.Body, walk)
	return m
}

func (m *madeHere) obj(id *ast.Ident) *types.Var {
	v, _ := m.t.info.ObjectOf(id).(*types.Var)
	return v
}

// isNew tells if the memory that the result res of e points to is new, or comes from a parameter. deep asks it
// of the memory in that memory too.
func (m *madeHere) isNew(e ast.Expr, res int, deep bool) bool {
	t := m.t
	e = ast.Unparen(e)
	ty := resultAt(t.typeOf(e), res)
	if isNil(t.info, e) || ty != nil && (!mayHold(ty) || m.ptrs && types.IsInterface(ty)) {
		return true
	}
	// within is for the value that has e in it.
	within := func(x ast.Expr) bool {
		ptrs := m.ptrs
		m.ptrs = ptrs || t.errorPtr(ty)
		defer func() { m.ptrs = ptrs }()
		return m.isNew(x, 0, true)
	}
	switch x := e.(type) {
	case *ast.Ident:
		v := m.obj(x)
		if v == nil || isGlobalVar(v) || m.lit[v] {
			return false
		}
		if m.busy[v] {
			return true
		}
		m.busy[v] = true
		defer delete(m.busy, v)
		return !slices.ContainsFunc(m.srcs[v], func(s varSrc) bool {
			if s.part && (!deep || m.params[v] || m.ptrs && s.own) {
				return false
			}
			return s.e == nil || !m.isNew(s.e, s.res, deep || s.from)
		})
	case *ast.SelectorExpr:
		sel := t.info.Selections[x]
		return sel != nil && sel.Kind() == types.FieldVal && within(x.X)
	case *ast.IndexExpr:
		return within(x.X)
	case *ast.StarExpr:
		return within(x.X)
	case *ast.SliceExpr:
		return m.isNew(x.X, 0, deep)
	case *ast.TypeAssertExpr:
		ptrs := m.ptrs
		m.ptrs = false
		defer func() { m.ptrs = ptrs }()
		return m.isNew(x.X, 0, deep)
	case *ast.UnaryExpr:
		return x.Op == token.AND && m.isNew(x.X, 0, deep)
	case *ast.CompositeLit:
		return !deep || !slices.ContainsFunc(x.Elts, func(el ast.Expr) bool {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			return !m.isNew(el, 0, true)
		})
	case *ast.CallExpr:
		return m.callIsNew(x, res, deep)
	}
	return false
}

// callIsNew is isNew for a call.
func (m *madeHere) callIsNew(c *ast.CallExpr, res int, deep bool) bool {
	t := m.t
	if t.info.Types[c.Fun].IsType() {
		return m.isNew(c.Args[0], 0, deep)
	}
	args := func(all bool, which map[int]bool) bool {
		for i, a := range recvArgs(t, c) {
			if (all || which[i]) && !m.isNew(a, 0, deep) {
				return false
			}
		}
		return true
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if b, ok := t.info.Uses[id].(*types.Builtin); ok {
			return b.Name() == "new" || b.Name() == "make" || b.Name() == "append" && args(true, nil)
		}
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Signature().Recv() != nil && types.IsInterface(fn.Signature().Recv().Type()) {
		return false
	}
	fn = fn.Origin()
	if fn.Pkg() == t.pkg {
		if !t.givesNew(fn, res, deep) {
			return false
		}
		shares, ok := t.resSharesOf(fn)
		if deep || !ok || res >= len(shares) {
			return args(true, nil)
		}
		return args(false, shares[res])
	}
	if t.isStd(fn) && fn.FullName() == "(*sync.Pool).Get" {
		return true // the model of a pool has its rules
	}
	ty := fn.Signature().Results().At(res).Type()
	if mayHaveInterface(ty) && (deep || types.IsInterface(ty)) {
		return false
	}
	if t.isStd(fn) {
		return args(true, nil)
	}
	shares, ok := t.resSharesOf(fn)
	return ok && res < len(shares) && !shares[res][-1] && args(false, shares[res])
}

// ownBody tells if fn is a function of the package whose body go2lean reads.
func (t *translator) ownBody(fn *types.Func) bool {
	if fn == nil || fn.Pkg() != t.pkg {
		return false
	}
	fd := t.declOf(fn.Origin())
	return fd != nil && fd.Body != nil && !docHas(fd.Doc, "//lean:trusted")
}

// mayHaveInterface tells if a value of type ty can have an interface value in it.
func mayHaveInterface(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || types.IsInterface(ty) || isTypeParam(ty) })
	return found
}

// newKey is for givesNew: a result of a function.
type newKey struct {
	fn   *types.Func
	res  int
	deep bool
}

// givesNew is isNew for the result res of the function fn of the package, in each return.
func (t *translator) givesNew(fn *types.Func, res int, deep bool) bool {
	k := newKey{fn, res, deep}
	if ok, done := t.newResults[k]; done {
		return ok
	}
	if t.newResults == nil {
		t.newResults = map[newKey]bool{}
	}
	t.newResults[k] = true // for a function that calls itself: the other returns decide
	fd := t.declOf(fn)
	ok := t.ownBody(fn)
	if ok {
		m := t.newMadeHere(fd)
		for _, r := range m.returns {
			switch {
			case len(r.Results) == fn.Signature().Results().Len():
				ok = ok && m.isNew(r.Results[res], 0, deep)
			case len(r.Results) == 1:
				ok = ok && m.isNew(r.Results[0], res, deep)
			case res < len(m.named) && m.named[res] != nil:
				for _, s := range m.srcs[m.named[res]] {
					ok = ok && (s.part && !deep || s.e != nil && m.isNew(s.e, s.res, deep || s.from))
				}
			}
		}
	}
	t.newResults[k] = ok
	return ok
}

// asserted tells if the value of e, or what it is a part of, comes out of an interface.
func (m *madeHere) asserted(e ast.Expr) (found bool) {
	t := m.t
	ast.Inspect(e, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.TypeAssertExpr:
			found = true
		case *ast.Ident:
			if v := m.obj(n); v != nil && !m.busy[v] && len(m.srcs[v]) > 0 {
				m.busy[v] = true
				found = found || slices.ContainsFunc(m.srcs[v], func(s varSrc) bool { return s.e != nil && mayHold(v.Type()) && m.asserted(s.e) })
				delete(m.busy, v)
			}
		case *ast.CallExpr:
			if fn := t.callee(n); fn != nil && fn.Pkg() == t.pkg && !found {
				found = t.givesAsserted(fn.Origin())
			}
		}
		return !found
	})
	return found
}

// givesAsserted is asserted for the results of a function of the package.
func (t *translator) givesAsserted(fn *types.Func) bool {
	if ok, done := t.assertedResults[fn]; done {
		return ok
	}
	if t.assertedResults == nil {
		t.assertedResults = map[*types.Func]bool{}
	}
	t.assertedResults[fn] = false
	fd := t.declOf(fn)
	if fd == nil || fd.Body == nil || !mayHold(fn.Signature().Results()) {
		return false
	}
	m := t.newMadeHere(fd)
	out := slices.ContainsFunc(m.returns, func(r *ast.ReturnStmt) bool { return slices.ContainsFunc(r.Results, m.asserted) }) ||
		slices.ContainsFunc(m.named, func(v *types.Var) bool {
			return slices.ContainsFunc(m.srcs[v], func(s varSrc) bool { return s.e != nil && m.asserted(s.e) })
		})
	t.assertedResults[fn] = out
	return out
}

// errorPtr tells if ty is a pointer to an error type of the program.
func (t *translator) errorPtr(ty types.Type) bool {
	if ty == nil {
		return false
	}
	p, ok := ty.Underlying().(*types.Pointer)
	return ok && !types.IsInterface(p.Elem()) && t.isErrorType(p.Elem())
}

// checkAssertedWrites rejects a write through a pointer that comes out of an interface, or that is an
// error, if the memory can have another name that the other checks do not see.
func (t *translator) checkAssertedWrites(fd *ast.FuncDecl) {
	if docHas(fd.Doc, "//lean:trusted") {
		return
	}
	var m *madeHere
	check := func(q ast.Expr, res int, deep bool) {
		if m == nil {
			m = t.newMadeHere(fd)
		}
		if id, _ := t.placeRoot(q); id != nil {
			if v := m.obj(id); v == nil || isGlobalVar(v) {
				return // the other checks know its names
			}
		}
		m.ptrs = deep
		if (t.errorPtr(resultAt(t.typeOf(q), res)) || deep || m.asserted(q)) && !m.isNew(q, res, deep) {
			t.assertedWrite(q)
		}
	}
	// write is for a write of the place l: it goes through the last pointer in it.
	write := func(l ast.Expr) {
		for {
			var x ast.Expr
			switch l := ast.Unparen(l).(type) {
			case *ast.SelectorExpr:
				if sel := t.info.Selections[l]; sel == nil || sel.Kind() != types.FieldVal {
					return
				}
				x = l.X
			case *ast.IndexExpr:
				x = l.X
			case *ast.StarExpr:
				x = l.X
			case *ast.SliceExpr:
				x = l.X
			default:
				return
			}
			switch t.typeOf(x).Underlying().(type) {
			case *types.Pointer, *types.Slice, *types.Map:
				check(x, 0, false)
				return
			}
			l = x
		}
	}
	// store is for the value r that goes in the place l, which can live after the function.
	store := func(l, r ast.Expr, res int) {
		if !t.errorPtr(resultAt(t.typeOf(r), res)) {
			return
		}
		if id, path := t.placeRoot(l); path && id != nil {
			if m == nil {
				m = t.newMadeHere(fd)
			}
			if v := m.obj(id); v != nil && (m.params[v] || m.lit[v] || isGlobalVar(v)) {
				check(r, res, false)
			}
		}
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				write(l)
				if len(n.Lhs) == len(n.Rhs) {
					store(l, n.Rhs[i], 0)
				} else {
					store(l, n.Rhs[0], i)
				}
			}
		case *ast.IncDecStmt:
			write(n.X)
		case *ast.CallExpr:
			out := t.inoutArgs(n)
			fields := false
			for _, a := range out {
				if t.errorPtr(t.typeOf(a)) {
					check(a, 0, false)
					continue
				}
				if t.hasErrorPtr(t.typeOf(a)) { // s.bump(), which writes s.f.code
					check(a, 0, true)
					fields = true
				}
				write(a)
				if u, ok := ast.Unparen(a).(*ast.UnaryExpr); ok && u.Op == token.AND {
					write(u.X)
				}
			}
			for _, a := range recvArgs(t, n) { // s.take(err), which can keep the pointer in err
				if ty := t.typeOf(a); fields && ty != nil && !slices.Contains(out, a) && (mayHaveInterface(ty) || t.hasErrorPtr(ty)) {
					m.ptrs = false
					if !m.isNew(a, 0, false) {
						t.assertedWrite(a)
					}
				}
			}
		}
		return true
	})
}

func (t *translator) assertedWrite(q ast.Expr) {
	t.unsupportedFix(q, "a write through a pointer from an interface value that can have a second name",
		"a write through "+types.ExprString(q)+", a pointer from an interface value that can have a second name: in Go the write is seen through both names, and the model writes a copy (issue #1962)",
		"Write a new value: one that the function makes with a literal.")
}

// hasErrorPtr tells if a value of type ty can have a pointer to an error type of the program in it.
func (t *translator) hasErrorPtr(ty types.Type) (found bool) {
	if ty != nil {
		typesIn(ty, func(ty types.Type) { found = found || t.errorPtr(ty) })
	}
	return found
}

// resultAt gives the type of the result i of a call with more than one, and else ty.
func resultAt(ty types.Type, i int) types.Type {
	if tup, ok := ty.(*types.Tuple); ok {
		if i >= tup.Len() {
			return nil
		}
		return tup.At(i).Type()
	}
	return ty
}
