package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// sharedCopies checks the copies of a body that share memory with the place
// they were copied from (issue #100): a local slice or map, or a local
// struct or array value with a slice, a map or a pointer in it, that takes
// the value of a place. The place can be a variable, a field (x := t.items),
// an element (r := rows[i], t := ss[i]), *p (t := *p), the value of a
// range, a field of a composite literal (s := S{items: t.items}), or an
// argument of a call whose result can share memory with it (x := t.Items()).
// In the model the copy is a value with one owner. In Go the copy and the
// place share the memory past the value: the elements of a slice, the
// entries of a map, the memory that a pointer points to. So the model and
// Go differ:
//
//   - after a write through the place to that memory, if the copy is read
//     after the write (x := t.items; t.items[0] = 1; return x[0]); and
//   - after a write through a copy of a slice or a map to its elements, if
//     the place is read after the write or its memory lives on (x :=
//     t.items; x[0] = 1, with t a parameter). For a struct or an array
//     copy, localCopies checks this direction (issue #98).
//
// A copy of a slice or map variable (b := a) is an error of its own
// (checkAliasing), and so is a copy of a pointer in a function that writes
// through a pointer; this check does not follow them. Two places share
// memory here only if they have the same root variable and no two fields on
// their paths differ.
type sharedCopies struct {
	lc     *localCopies
	vars   map[*types.Var]bool       // the locals that the check follows
	order  []*types.Var              // the same, in the order of the text
	kills  map[*types.Var][]ast.Node // the statements that give a local a new value
	sets   map[string][]ast.Node     // the assignments to each place, by its text
	copies map[*types.Var][]copyFrom // the places each local is a copy of
	memo   map[*types.Var][]copyFrom // the origins of each local, by chains
	busy   map[*types.Var]bool
}

// copyFrom is a place that a local is a copy of, at the statement at (a
// range statement for the value of a range).
type copyFrom struct {
	at    ast.Node
	root  *types.Var
	path  []string // the fields of the place (".f"), and "[]" for an element
	level int      // the steps of the place through a pointer, a slice or a map
	call  bool     // the place is an argument of a call that gives the copy
	src   ast.Expr // the place
}

// writeAt is a write to the place e at the statement at, to its memory at
// the given level (see levels). elem: a write to an element of a slice or
// a map, or by a call, and not to a field or a variable.
type writeAt struct {
	n     ast.Node // where the error goes
	e     ast.Expr
	at    ast.Node
	level int
	elem  bool
}

// shareType: a type whose copies share memory past the value, and that this
// check follows: a slice, a map, or a struct or an array value with a
// slice, a map or a pointer in it.
func shareType(ty types.Type) bool {
	switch ty.Underlying().(type) {
	case *types.Slice, *types.Map:
		return true
	}
	return copyType(ty)
}

func (f *funcCtx) checkSharedCopies(lc *localCopies) {
	t := f.t
	body := lc.body
	if body == nil {
		return
	}
	sc := &sharedCopies{
		lc:     lc,
		vars:   map[*types.Var]bool{},
		kills:  map[*types.Var][]ast.Node{},
		sets:   map[string][]ast.Node{},
		copies: map[*types.Var][]copyFrom{},
		memo:   map[*types.Var][]copyFrom{},
		busy:   map[*types.Var]bool{},
	}
	var writes []writeAt
	addWrite := func(n ast.Node, e ast.Expr, at ast.Node, level int, elem bool) {
		if f.rootVar(e) != nil {
			writes = append(writes, writeAt{n: n, e: e, at: at, level: level, elem: elem})
		}
	}
	isElem := func(e ast.Expr) bool {
		ix, ok := ast.Unparen(e).(*ast.IndexExpr)
		return ok && t.isSliceOrMap(ix.X)
	}
	defVar := func(id *ast.Ident, lits int) *types.Var {
		if id == nil || id.Name == "_" {
			return nil
		}
		v, ok := t.info.Defs[id].(*types.Var)
		if !ok {
			v, _ = t.info.Uses[id].(*types.Var)
		}
		if v == nil || lits > 0 || !lc.declared(v) || !shareType(v.Type()) {
			return nil
		}
		return v
	}
	lits := 0
	var stack []ast.Node
	stmt := func() ast.Node { return lc.stmtIn(stack) }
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
		case *ast.RangeStmt:
			if id, ok := n.Value.(*ast.Ident); ok && lits == 0 {
				if v := defVar(id, lits); v != nil {
					sc.addRange(v, n)
				}
			}
		case *ast.ValueSpec:
			if lits == 0 {
				for i, id := range n.Names {
					if v := defVar(id, lits); v != nil {
						switch {
						case len(n.Values) == len(n.Names):
							sc.add(v, n.Values[i], n, 0)
						case len(n.Values) == 1:
							sc.add(v, n.Values[0], n, i)
						}
					}
				}
			}
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				addWrite(l, l, n, t.levels(l), isElem(l))
				if k := placeKey(l); k != "" && n.Tok == token.ASSIGN {
					sc.sets[k] = append(sc.sets[k], n)
				}
				if lits > 0 || n.Tok != token.DEFINE && n.Tok != token.ASSIGN {
					continue
				}
				id, _ := ast.Unparen(l).(*ast.Ident)
				if v := defVar(id, lits); v != nil {
					switch {
					case len(n.Lhs) == len(n.Rhs):
						sc.add(v, n.Rhs[i], n, 0)
					case len(n.Rhs) == 1:
						sc.add(v, n.Rhs[0], n, i)
					}
				}
			}
		case *ast.IncDecStmt:
			addWrite(n.X, n.X, n, t.levels(n.X), isElem(n.X))
		case *ast.CallExpr:
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) > 0 {
				if b, ok := t.info.Uses[id].(*types.Builtin); ok {
					switch b.Name() {
					case "delete", "clear", "copy":
						addWrite(n.Args[0], n.Args[0], stmt(), t.levels(n.Args[0])+1, true)
					}
				}
			}
			if op := t.stateWrite(n); op != nil {
				// The bytes of a buffer are memory past the buffer.
				if op.recv != nil {
					addWrite(op.recv, op.recv, stmt(), t.levels(op.recv)+2, true)
				}
				if op.also != nil {
					addWrite(op.also, op.also, stmt(), t.levels(op.also)+1, true)
				}
				return true
			}
			for _, a := range t.inoutArgs(n) {
				addWrite(a, a, stmt(), t.argLevel(n, a), true)
			}
		}
		return true
	})
	// An error at a write that another check rejects already is not
	// repeated.
	seen := map[token.Position]bool{}
	for _, e := range t.errs {
		seen[e.Pos] = true
	}
	for _, w := range writes {
		pos := t.fset.Position(w.n.Pos())
		if seen[pos] {
			continue
		}
		if rule, through := sc.check(w); rule != "" {
			seen[pos] = true
			if through {
				t.unsupportedShared(w.n, "a write through a copy of a slice or a map: in Go the place that it was copied from sees the write, and the model writes only the copy (use one name)", rule)
			} else {
				t.unsupportedShared(w.n, "a write to memory that a copy made before shares: in Go the copy sees the write, and the model writes only the place (use one name, or a pointer)", rule)
			}
		}
	}
}

// add records that the local v takes the value e (its result res, for a
// call with more than one result) at the statement at.
func (sc *sharedCopies) add(v *types.Var, e ast.Expr, at ast.Node, res int) {
	sc.track(v)
	cs := sc.origins(e, res)
	if len(cs) == 0 {
		sc.kills[v] = append(sc.kills[v], at)
	}
	for _, c := range cs {
		c.at = at
		sc.copies[v] = append(sc.copies[v], c)
	}
}

func (sc *sharedCopies) track(v *types.Var) {
	if !sc.vars[v] {
		sc.vars[v] = true
		sc.order = append(sc.order, v)
	}
}

// addRange records that v is the value of the range statement r.
func (sc *sharedCopies) addRange(v *types.Var, r *ast.RangeStmt) {
	t := sc.lc.f.t
	ty := t.typeOf(r.X)
	if ty == nil {
		return
	}
	level := t.levels(r.X)
	switch u := ty.Underlying().(type) {
	case *types.Slice, *types.Map:
		level++
	case *types.Pointer:
		if _, ok := u.Elem().Underlying().(*types.Array); !ok {
			return
		}
		level++
	case *types.Array:
	default:
		return
	}
	root := sc.lc.f.rootVar(r.X)
	if root == nil {
		return
	}
	sc.track(v)
	sc.copies[v] = append(sc.copies[v], copyFrom{at: r, root: root, path: append(t.placePath(r.X), "[]"), level: level, src: r.X})
}

// origins gives the places that a value e (its result res, for a call)
// can share memory with, with no statement.
func (sc *sharedCopies) origins(e ast.Expr, res int) []copyFrom {
	f := sc.lc.f
	t := f.t
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if isNil(t.info, x) {
			return nil
		}
		// b := a for a slice or a map is an error of its own.
		if vt := t.typeOf(x); vt == nil || !shareType(vt) || isRefType(vt) {
			return nil
		}
		return sc.place(x)
	case *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
		if _, ok := t.info.Types[x]; !ok {
			return nil
		}
		if et := t.typeOf(x); et == nil || !shareType(et) {
			return nil
		}
		return sc.place(x)
	case *ast.CompositeLit:
		var out []copyFrom
		for _, el := range x.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			if et := t.typeOf(el); et != nil && shareType(et) {
				out = append(out, sc.origins(el, 0)...)
			}
		}
		return out
	case *ast.CallExpr:
		if tv, ok := t.info.Types[x.Fun]; ok && tv.IsType() {
			if len(x.Args) == 1 {
				return sc.origins(x.Args[0], 0) // a conversion
			}
			return nil
		}
		if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
			if _, ok := t.info.Uses[id].(*types.Builtin); ok {
				return nil // append has checks of its own
			}
		}
		args, set := t.sharedArgs(x, res)
		var out []copyFrom
		for j, a := range args {
			if !set[j] {
				continue
			}
			at := t.typeOf(a)
			if at == nil || types.IsInterface(at) || !mayShare(at) {
				continue
			}
			a = ast.Unparen(a)
			addr := false
			if u, ok := a.(*ast.UnaryExpr); ok && u.Op == token.AND {
				a, addr = u.X, true
			}
			for _, c := range sc.place(a) {
				if addr {
					c.level-- // &x: the result can point to x itself
				}
				c.call = true
				out = append(out, c)
			}
		}
		return out
	}
	return nil
}

// place gives the place e as an origin. Its root can be a local that is a
// copy itself: originsOf follows it.
func (sc *sharedCopies) place(e ast.Expr) []copyFrom {
	f := sc.lc.f
	root := f.rootVar(e)
	if root == nil {
		return nil
	}
	return []copyFrom{{root: root, path: f.t.placePath(e), level: f.t.levels(e), src: e}}
}

// originsOf gives the places that the local v is a copy of, and through
// the locals that it is a copy of, the places that they are copies of
// (t := *p; x := t.items: x is a copy of t.items and of p.items). It is
// called after all the copies of the body are known.
func (sc *sharedCopies) originsOf(v *types.Var) []copyFrom {
	if c, ok := sc.memo[v]; ok {
		return c
	}
	if sc.busy[v] {
		return nil
	}
	sc.busy[v] = true
	var out []copyFrom
	for _, c := range sc.copies[v] {
		if c.root == v {
			continue // s = f(s): the old value has no other name
		}
		out = append(out, c)
		if !sc.vars[c.root] {
			continue
		}
		for _, o := range sc.originsOf(c.root) {
			o.path = append(append([]string{}, o.path...), c.path...)
			o.level += c.level
			o.call = o.call || c.call
			o.at, o.src = c.at, c.src
			out = append(out, o)
		}
	}
	delete(sc.busy, v)
	sc.memo[v] = out
	return out
}

// placePath gives the fields of the place e from its root: ".f" for a
// field and "[]" for an element.
func (t *translator) placePath(e ast.Expr) []string {
	var rev []string
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if s, ok := t.info.Selections[x]; !ok || s.Kind() != types.FieldVal {
				return reverse(rev)
			}
			rev = append(rev, "."+x.Sel.Name)
			e = x.X
		case *ast.IndexExpr:
			rev = append(rev, "[]")
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.UnaryExpr:
			e = x.X
		default:
			return reverse(rev)
		}
	}
}

func reverse(s []string) []string {
	for i, j := 0, len(s)-1; i < j; i, j = i+1, j-1 {
		s[i], s[j] = s[j], s[i]
	}
	return s
}

// overlaps tells whether two paths from one root can reach the same
// memory: no two fields at the same step differ.
func overlaps(a, b []string) bool {
	for i := 0; i < len(a) && i < len(b); i++ {
		if a[i] != b[i] && a[i] != "[]" && b[i] != "[]" {
			return false
		}
	}
	return true
}

// after tells whether the write w can run after the copy c of v: later in
// the text, in the body of the range statement of the copy, or in a loop
// around both that does not declare v.
func (sc *sharedCopies) after(v *types.Var, c copyFrom, w writeAt) bool {
	if r, ok := c.at.(*ast.RangeStmt); ok && w.at.Pos() >= r.Body.Pos() && w.at.End() <= r.Body.End() {
		return !sc.killed(v, r.Body, w)
	}
	if !sc.lc.after(v, c.at, w.at) {
		return false
	}
	if w.at.Pos() < c.at.End() {
		return true // in a loop around both
	}
	return !sc.otherBranch(c.at, w.at) && !sc.killed(v, c.at, w) && !sc.placeSet(c, w)
}

// placeKey gives the text of a place of fields (p.items, *p, t.inner.m),
// or "" for a variable or a place with an index, whose value can change.
func placeKey(e ast.Expr) string {
	for x := e; ; {
		switch y := ast.Unparen(x).(type) {
		case *ast.SelectorExpr:
			x = y.X
		case *ast.StarExpr:
			x = y.X
		case *ast.Ident:
			if x == e {
				return ""
			}
			return types.ExprString(e)
		default:
			return ""
		}
	}
}

// placeSet tells whether the place that c copies takes another value after
// the copy and before the write w, in a statement of a block around w, as
// in x := d.m; d.m = nil: the place shares no memory with the copy then.
func (sc *sharedCopies) placeSet(c copyFrom, w writeAt) bool {
	k := placeKey(c.src)
	if k == "" {
		return false
	}
	return sc.inBlockBetween(sc.sets[k], c.at, w)
}

// inBlockBetween tells whether one of the statements ks is after the node
// at and before the write w, in a block around w.
func (sc *sharedCopies) inBlockBetween(ks []ast.Node, at ast.Node, w writeAt) bool {
	f := sc.lc.f
	if f.fd == nil || f.fd.Body == nil {
		return false
	}
	s := f.facts()
	for _, k := range ks {
		if k.Pos() < at.End() || k.End() > w.at.Pos() {
			continue
		}
		switch b := s.parent[k].(type) {
		case *ast.BlockStmt, *ast.CaseClause, *ast.CommClause:
			if w.at.Pos() >= b.Pos() && w.at.End() <= b.End() {
				return true
			}
		}
	}
	return false
}

// otherBranch tells whether n is in the else branch of an if statement
// whose body has at, so that n does not run after at (other than in a
// loop around both, which the caller checks).
func (sc *sharedCopies) otherBranch(at, n ast.Node) bool {
	f := sc.lc.f
	if f.fd == nil || f.fd.Body == nil {
		return false
	}
	in := func(x, y ast.Node) bool {
		return x != nil && y.Pos() >= x.Pos() && y.End() <= x.End()
	}
	s := f.facts()
	for p := s.parent[at]; p != nil; p = s.parent[p] {
		if is, ok := p.(*ast.IfStmt); ok && is.Else != nil && in(is.Body, at) && in(is.Else, n) {
			return true
		}
	}
	return false
}

// killed tells whether v takes a new value after the node at and before
// the write w, in a statement of a block around w: then w does not reach
// the memory of the copy.
func (sc *sharedCopies) killed(v *types.Var, at ast.Node, w writeAt) bool {
	return sc.inBlockBetween(sc.kills[v], at, w)
}

// check gives the rule for the write w if it writes memory that a copy
// shares and the model and Go can differ, else "". through: the write is
// through the copy.
func (sc *sharedCopies) check(w writeAt) (rule string, through bool) {
	f := sc.lc.f
	t := f.t
	root := f.rootVar(w.e)
	path := t.placePath(w.e)
	// A write through the place that a copy was copied from, where the
	// copy is read after the write.
	for _, v := range sc.order {
		if v == root {
			continue
		}
		for _, c := range sc.originsOf(v) {
			if c.root != root || w.level <= c.level || !overlaps(c.path, path) || !sc.after(v, c, w) {
				continue
			}
			// A copy with no pointer in it shares only the elements of
			// its slices and maps.
			if !w.elem && noPointers(v.Type()) {
				continue
			}
			if !sc.lc.live(v, w.at) {
				continue
			}
			if c.call {
				return RuleSummary, false
			}
			return RuleHeap, false
		}
	}
	// A write through a copy of a slice or a map to its elements, where
	// the place it was copied from is read after the write or lives on.
	if root == nil || !sc.vars[root] || !isRefType(root.Type()) || w.level < 1 {
		return "", false
	}
	for _, c := range sc.originsOf(root) {
		if !sc.after(root, c, w) {
			continue
		}
		r := c.root
		switch {
		case c.call:
			return RuleSummary, true // a fact about the function
		case isGlobalVar(r), sc.lc.params[r], f.isParamVar(r), !sc.lc.declared(r):
			return RuleHeap, true // the caller or the rest of the program has it
		case sc.lc.live(r, w.at):
			return RuleHeap, true
		}
	}
	return "", false
}

// sharedArgs gives the arguments of the call c (the receiver first) and
// the set of their indices whose memory its result res can share, with -1
// for the memory of the rest of the program. A function of the standard
// library gives new values (a result that shares memory, as
// bytes.TrimSpace, is an error of its own: aliasCall). For a function of
// the package, resultShares tells. The result of a function of another
// package of the program, of a function value or of a method of an
// interface can share the memory of each argument.
func (t *translator) sharedArgs(c *ast.CallExpr, res int) ([]ast.Expr, map[int]bool) {
	args := c.Args
	fn := t.callee(c)
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if s, ok := t.info.Selections[sel]; ok && s.Kind() == types.MethodVal {
			args = append([]ast.Expr{sel.X}, args...)
		}
	}
	all := func() map[int]bool {
		m := map[int]bool{-1: true}
		for i := range args {
			m[i] = true
		}
		return m
	}
	if fn == nil {
		return args, all()
	}
	fn = fn.Origin()
	if fn.Pkg() == nil || fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()) {
		return args, nil
	}
	sig, _ := fn.Type().(*types.Signature)
	if sig == nil || sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) || sig.Variadic() {
		return args, all()
	}
	var rs []map[int]bool
	ok := false
	if fn.Pkg() == t.pkg {
		if t.resShares == nil {
			t.findResShares()
		}
		rs, ok = t.resShares[fn]
	} else {
		t.depInOut(fn) // analyses the package
		rs, ok = t.opts.depRes[fn.Pkg().Path()][funcKey(fn)]
	}
	switch {
	case !ok:
		return args, all()
	case res < len(rs):
		return args, rs[res]
	}
	return args, nil
}

// findResShares computes resShares: for each function of the package and
// each of its results, the parameters (the receiver is 0) whose memory the
// result can share, and -1 for a variable of the package. A result shares
// memory if a return gives a place of a parameter (return t.items, return
// *p), a literal with one in it (return Iterator{list: l}), a local that
// takes such a value, or the result of a call that can share memory with
// such a value. It is the least fixed point over the calls of the package.
func (t *translator) findResShares() {
	t.resShares = map[*types.Func][]map[int]bool{}
	var fds []*ast.FuncDecl
	for _, file := range t.files {
		for _, d := range file.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil {
				if fn, ok := t.info.Defs[fd.Name].(*types.Func); ok {
					fds = append(fds, fd)
					n := fn.Type().(*types.Signature).Results().Len()
					rs := make([]map[int]bool, n)
					for i := range rs {
						rs[i] = map[int]bool{}
					}
					t.resShares[fn] = rs
				}
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range fds {
			fn := t.info.Defs[fd.Name].(*types.Func)
			rs := t.resShares[fn]
			for i, set := range t.returnsShared(fd, fn) {
				for k := range set {
					if !rs[i][k] {
						rs[i][k] = true
						changed = true
					}
				}
			}
		}
	}
}

// returnsShared gives, for each result of fd, the parameters (and -1) whose
// memory a return can share (see findResShares).
func (t *translator) returnsShared(fd *ast.FuncDecl, fn *types.Func) []map[int]bool {
	body := fd.Body
	sig := fn.Type().(*types.Signature)
	index := map[*types.Var]int{}
	for k, p := range allParams(sig) {
		index[p] = k
	}
	local := func(v *types.Var) bool { return v.Pos() >= body.Pos() && v.Pos() < body.End() }
	// The values that each local takes (with the result, for a call with
	// more than one); a range gives its X.
	type src struct {
		e   ast.Expr
		res int
	}
	srcs := map[*types.Var][]src{}
	obj := func(id *ast.Ident) *types.Var {
		if v, ok := t.info.Defs[id].(*types.Var); ok {
			return v
		}
		v, _ := t.info.Uses[id].(*types.Var)
		return v
	}
	nres := sig.Results().Len()
	out := make([]map[int]bool, nres)
	for i := range out {
		out[i] = map[int]bool{}
	}
	type ret struct {
		e      ast.Expr
		res, i int // the result res of e gives the result i of fd
	}
	var results []ret
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				id, ok := ast.Unparen(l).(*ast.Ident)
				if !ok {
					continue
				}
				if v := obj(id); v != nil {
					if len(n.Lhs) == len(n.Rhs) {
						srcs[v] = append(srcs[v], src{n.Rhs[i], 0})
					} else if len(n.Rhs) == 1 {
						srcs[v] = append(srcs[v], src{n.Rhs[0], i})
					}
				}
			}
		case *ast.ValueSpec:
			for i, id := range n.Names {
				if v := obj(id); v != nil {
					if len(n.Values) == len(n.Names) {
						srcs[v] = append(srcs[v], src{n.Values[i], 0})
					} else if len(n.Values) == 1 {
						srcs[v] = append(srcs[v], src{n.Values[0], i})
					}
				}
			}
		case *ast.RangeStmt:
			for _, e := range []ast.Expr{n.Key, n.Value} {
				if id, ok := e.(*ast.Ident); ok {
					if v := obj(id); v != nil {
						srcs[v] = append(srcs[v], src{n.X, 0})
					}
				}
			}
		case *ast.TypeSwitchStmt:
			// switch v := x.(type): each v takes the value of x.
			if a, ok := n.Assign.(*ast.AssignStmt); ok && len(a.Rhs) == 1 {
				for _, c := range n.Body.List {
					if v, ok := t.info.Implicits[c].(*types.Var); ok {
						srcs[v] = append(srcs[v], src{a.Rhs[0], 0})
					}
				}
			}
		case *ast.ReturnStmt:
			if len(n.Results) == nres {
				for i, r := range n.Results {
					results = append(results, ret{r, 0, i})
				}
			} else if len(n.Results) == 1 {
				for i := 0; i < nres; i++ {
					results = append(results, ret{n.Results[0], i, i}) // return f()
				}
			}
		}
		return true
	})
	// A bare return gives the named results.
	k := 0
	if fd.Type.Results != nil {
		for _, fl := range fd.Type.Results.List {
			if len(fl.Names) == 0 {
				k++
			}
			for _, id := range fl.Names {
				results = append(results, ret{id, 0, k})
				k++
			}
		}
	}
	var shares func(e ast.Expr, res int, out map[int]bool, busy map[*types.Var]bool)
	sharesVar := func(v *types.Var, out map[int]bool, busy map[*types.Var]bool) {
		switch {
		case v == nil || busy[v]:
			return
		case !local(v):
			if k, ok := index[v]; ok {
				out[k] = true
			} else if mayShare(v.Type()) {
				out[-1] = true // a variable of the package
			}
			return
		}
		busy[v] = true
		for _, s := range srcs[v] {
			shares(s.e, s.res, out, busy)
		}
	}
	shares = func(e ast.Expr, res int, out map[int]bool, busy map[*types.Var]bool) {
		if tv, ok := t.info.Types[e]; ok && tv.Type != nil {
			if _, tuple := tv.Type.(*types.Tuple); !tuple && !mayShare(tv.Type) {
				return
			}
		}
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			v, _ := t.info.Uses[x].(*types.Var)
			if v == nil {
				v, _ = t.info.Defs[x].(*types.Var)
			}
			sharesVar(v, out, busy)
		case *ast.SelectorExpr, *ast.IndexExpr, *ast.StarExpr:
			if sel, ok := x.(*ast.SelectorExpr); ok {
				if _, isVar := t.info.Uses[sel.Sel].(*types.Var); !isVar {
					return // a method value or a constant
				}
			}
			id, _ := t.placeRoot(x)
			if id == nil {
				out[-1] = true // a place in the result of a call
				return
			}
			v, _ := t.info.Uses[id].(*types.Var)
			sharesVar(v, out, busy)
		case *ast.SliceExpr:
			shares(x.X, 0, out, busy)
		case *ast.TypeAssertExpr:
			shares(x.X, 0, out, busy)
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				shares(x.X, 0, out, busy)
			}
		case *ast.CompositeLit:
			for _, el := range x.Elts {
				if kv, ok := el.(*ast.KeyValueExpr); ok {
					el = kv.Value
				}
				shares(el, 0, out, busy)
			}
		case *ast.CallExpr:
			if tv, ok := t.info.Types[x.Fun]; ok && tv.IsType() {
				if len(x.Args) == 1 {
					shares(x.Args[0], 0, out, busy)
				}
				return
			}
			if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
				if b, ok := t.info.Uses[id].(*types.Builtin); ok {
					if b.Name() == "append" && len(x.Args) > 0 {
						shares(x.Args[0], 0, out, busy)
					}
					return
				}
			}
			args, set := t.sharedArgs(x, res)
			if set[-1] {
				out[-1] = true
			}
			for j, a := range args {
				if set[j] {
					shares(a, 0, out, busy)
				}
			}
		}
	}
	for _, r := range results {
		if r.i < nres {
			// The type of the result: an error or a number shares no
			// memory.
			if mayShare(sig.Results().At(r.i).Type()) {
				shares(r.e, r.res, out[r.i], map[*types.Var]bool{})
			}
		}
	}
	return out
}

// noPointers: a type whose values hold no pointer, interface or function,
// only numbers, strings, slices, maps, structs and arrays of them.
func noPointers(ty types.Type) bool {
	return noPointersN(ty, 8)
}

func noPointersN(ty types.Type, depth int) bool {
	if depth == 0 {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() != types.UnsafePointer
	case *types.Slice:
		return noPointersN(u.Elem(), depth-1)
	case *types.Array:
		return noPointersN(u.Elem(), depth-1)
	case *types.Map:
		return noPointersN(u.Key(), depth-1) && noPointersN(u.Elem(), depth-1)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !noPointersN(u.Field(i).Type(), depth-1) {
				return false
			}
		}
		return true
	}
	return false
}
