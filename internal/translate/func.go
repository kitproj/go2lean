package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"path/filepath"
	"strings"
)

// funcCtx is the state of the translation of one function.
type funcCtx struct {
	t   *translator
	fd  *ast.FuncDecl
	sig *types.Signature

	names     map[types.Object]string // Lean name of each parameter and local variable
	usedNames map[string]bool
	mut       map[types.Object]bool // variables that are assigned after their declaration

	results     []types.Object // named results, or nil
	resultNames []string       // Lean names of the results in contracts and bare returns

	paramNames map[types.Object]string // the Lean parameter names: the values at the call
	inout      []types.Object          // slice parameters that the function writes
	finalNames []string                // names of their final values in //lean:ensures

	loops    int // depth of loops
	switches int // depth of switch statements in the current loop

	// pure makes / and % plain Lean operations and a[i] a plain element
	// access, for a loop condition in an invariant. See forStmt.
	pure bool

	b strings.Builder
}

type funcOut struct {
	name   string
	params []string
	text   string
}

func (t *translator) funcDecl(fd *ast.FuncDecl) funcOut {
	obj := t.info.Defs[fd.Name].(*types.Func)
	sig := obj.Type().(*types.Signature)
	f := &funcCtx{
		t:          t,
		fd:         fd,
		sig:        sig,
		names:      map[types.Object]string{},
		usedNames:  map[string]bool{},
		mut:        map[types.Object]bool{},
		paramNames: map[types.Object]string{},
	}
	for n := range t.funcNames {
		f.usedNames[leanName(n)] = true
	}
	if sig.Variadic() {
		t.unsupported(fd, "variadic functions", 3)
	}
	name := t.funcLeanName(obj)

	// Parameters, with the receiver first.
	var params, binders []string
	allPs := allParams(sig)
	for i, p := range allPs {
		n := f.declare(p, p.Name(), i)
		f.paramNames[p] = n
		params = append(params, n)
		binders = append(binders, fmt.Sprintf("(%s : %s)", n, t.leanType(p.Type(), fd)))
	}
	for _, i := range t.inout[obj] {
		f.inout = append(f.inout, allPs[i])
		f.finalNames = append(f.finalNames, f.paramNames[allPs[i]]+"'")
	}
	resTypes := []string{}
	for i := 0; i < sig.Results().Len(); i++ {
		resTypes = append(resTypes, t.leanType(sig.Results().At(i).Type(), fd.Type))
	}
	for _, p := range f.inout {
		resTypes = append(resTypes, t.leanType(p.Type(), fd))
	}
	resultType := "Unit"
	switch len(resTypes) {
	case 0:
	case 1:
		resultType = resTypes[0]
	default:
		resultType = "(" + strings.Join(resTypes, " × ") + ")"
	}

	f.findMutable()
	for _, p := range f.inout {
		f.mut[p] = true
	}
	f.checkAliasing()

	// Contracts. They must be read before the body, because the results
	// are added to the function scope.
	requires, ensures := f.contracts()

	// Body. A parameter that the function changes gets a mutable copy with
	// its own name, so that old(p) in a loop invariant can name the value at
	// the call.
	for i, p := range params {
		if f.mut[allPs[i]] {
			n := f.declare(allPs[i], allPs[i].Name(), i)
			f.line(1, fmt.Sprintf("let mut %s := %s", n, p))
		}
	}
	for i, r := range f.results {
		f.line(1, fmt.Sprintf("let mut %s : %s := %s", f.resultNames[i], t.leanType(r.Type(), fd), t.zero(r.Type(), fd)))
	}
	f.block(fd.Body.List, 1)
	if sig.Results().Len() == 0 {
		if len(f.inout) > 0 {
			f.line(1, "return "+tuple(f.inoutValues()))
		} else {
			f.line(1, "pure ()")
		}
	} else if !terminates(fd.Body.List) {
		f.line(1, `throw (.panic "unreachable")`)
	}

	var b strings.Builder
	recv := ""
	if sig.Recv() != nil {
		recv = fmt.Sprintf("(%s %s) ", sig.Recv().Name(), types.TypeString(sig.Recv().Type(), t.qualifier))
	}
	pos := t.fset.Position(fd.Pos())
	fmt.Fprintf(&b, "/-- `func %s%s%s` (%s:%d) -/\n", recv, fd.Name.Name,
		strings.TrimPrefix(types.TypeString(sig, t.qualifier), "func"), filepath.Base(pos.Filename), pos.Line)
	fmt.Fprintf(&b, "def %s", name)
	for _, bd := range binders {
		b.WriteString(" " + bd)
	}
	fmt.Fprintf(&b, " : GoM %s := do\n", atom(resultType))
	b.WriteString(f.b.String())

	// The contract.
	pre := conj(requires)
	post := conj(ensures)
	fmt.Fprintf(&b, "\n/-- The contract of `%s`. -/\n", fd.Name.Name)
	fmt.Fprintf(&b, "abbrev %s.spec : Prop :=\n", name)
	call := name
	for _, p := range params {
		call += " " + p
	}
	resPat := "_"
	pats := append(append([]string{}, f.resultNames...), f.finalNames...)
	switch len(pats) {
	case 0:
	case 1:
		resPat = pats[0]
	default:
		resPat = "(" + strings.Join(pats, ", ") + ")"
	}
	if post == "True" {
		resPat = "_"
	}
	if len(binders) > 0 {
		fmt.Fprintf(&b, "  ∀ %s,\n", strings.Join(binders, " "))
		fmt.Fprintf(&b, "    ⦃ %s ⦄ %s ⦃ fun %s => %s ⦄\n", pre, call, resPat, post)
	} else {
		fmt.Fprintf(&b, "  ⦃ %s ⦄ %s ⦃ fun %s => %s ⦄\n", pre, call, resPat, post)
	}
	return funcOut{name: name, params: params, text: b.String()}
}

// declare gives a variable a Lean name that is not used yet in the function.
// Go can shadow a name in an inner block, and Lean let-bindings do not end
// at the end of a Go block, so each Go variable gets its own Lean name.
func (f *funcCtx) declare(obj types.Object, goName string, index int) string {
	base := goName
	if base == "" || base == "_" {
		base = fmt.Sprintf("arg%d", index)
	}
	base = leanName(base)
	n := base
	for i := 1; f.usedNames[n]; i++ {
		n = fmt.Sprintf("%s_%d", strings.Trim(base, "«»"), i)
	}
	f.usedNames[n] = true
	if obj != nil {
		f.names[obj] = n
	}
	return n
}

// inoutValues gives the current values of the slice parameters that the
// function writes.
func (f *funcCtx) inoutValues() []string {
	var vs []string
	for _, p := range f.inout {
		vs = append(vs, f.names[p])
	}
	return vs
}

// tmp gives a new name for a temporary value.
func (f *funcCtx) tmp(base string) string { return f.declare(nil, base, 0) }

// findMutable finds the variables that are assigned after their declaration.
// They become `let mut` in Lean.
func (f *funcCtx) findMutable() {
	mark := func(e ast.Expr) {
		for {
			switch x := e.(type) {
			case *ast.Ident:
				if o := f.t.info.Uses[x]; o != nil {
					f.mut[o] = true
				}
				return
			case *ast.SelectorExpr:
				e = x.X
			case *ast.ParenExpr:
				e = x.X
			case *ast.IndexExpr:
				e = x.X
			default:
				return
			}
		}
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch s := n.(type) {
		case *ast.CallExpr:
			if callee := f.t.calledFunc(s); callee != nil {
				args := s.Args
				if sel, ok := ast.Unparen(s.Fun).(*ast.SelectorExpr); ok && callee.Type().(*types.Signature).Recv() != nil {
					args = append([]ast.Expr{sel.X}, args...)
				}
				for _, i := range f.t.inout[callee] {
					if i < len(args) {
						mark(args[i])
					}
				}
			}
		case *ast.AssignStmt:
			for _, l := range s.Lhs {
				if s.Tok == token.DEFINE {
					// := assigns to a variable that is already declared in the same scope.
					if id, ok := l.(*ast.Ident); ok && f.t.info.Defs[id] == nil {
						mark(id)
					}
					continue
				}
				mark(l)
			}
		case *ast.IncDecStmt:
			mark(s.X)
		}
		return true
	})
}

func (f *funcCtx) line(indent int, s string) {
	f.b.WriteString(strings.Repeat("  ", indent))
	f.b.WriteString(s)
	f.b.WriteString("\n")
}

// block translates a list of statements. An empty block becomes `pure ()`.
func (f *funcCtx) block(list []ast.Stmt, ind int) {
	start := f.b.Len()
	for _, s := range list {
		f.stmt(s, ind)
	}
	if f.b.Len() == start {
		f.line(ind, "pure ()")
	}
}

func (f *funcCtx) stmt(s ast.Stmt, ind int) {
	t := f.t
	switch s := s.(type) {
	case *ast.EmptyStmt:
	case *ast.BlockStmt:
		f.block(s.List, ind)
	case *ast.DeclStmt:
		f.declStmt(s, ind)
	case *ast.AssignStmt:
		f.assignStmt(s, ind)
	case *ast.IncDecStmt:
		op := token.ADD
		if s.Tok == token.DEC {
			op = token.SUB
		}
		f.assign(s.X, f.binop(op, s.X, &ast.BasicLit{Kind: token.INT, Value: "1"}, t.info.Types[s.X].Type, s), ind)
	case *ast.ExprStmt:
		call, ok := ast.Unparen(s.X).(*ast.CallExpr)
		if !ok {
			t.unsupported(s, "expression statement", 3)
			return
		}
		if id, ok := ast.Unparen(call.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "panic" {
				f.line(ind, "throw "+f.panicValue(call))
				return
			}
		}
		if n := len(f.t.inoutArgs(call)); n > 0 {
			f.callWithWriteBack(call, nil, ind)
			return
		}
		f.line(ind, "let _ ← "+f.callTerm(call))
	case *ast.ReturnStmt:
		f.returnStmt(s, ind)
	case *ast.IfStmt:
		f.ifStmt(s, ind)
	case *ast.ForStmt:
		f.forStmt(s, ind)
	case *ast.SwitchStmt:
		f.switchStmt(s, ind)
	case *ast.BranchStmt:
		switch {
		case s.Label != nil:
			t.unsupported(s, "labels", 3)
		case s.Tok == token.BREAK && f.switches > 0:
			t.unsupported(s, "break in a switch", 3)
		case (s.Tok == token.BREAK || s.Tok == token.CONTINUE) && f.loops > 0:
			f.line(ind, s.Tok.String())
		default:
			t.unsupported(s, s.Tok.String(), 3)
		}
	case *ast.RangeStmt:
		f.rangeStmt(s, ind)
	case *ast.GoStmt:
		t.unsupported(s, "go statements", 7)
	case *ast.SendStmt, *ast.SelectStmt:
		t.unsupported(s, "channels", 7)
	case *ast.DeferStmt:
		t.unsupported(s, "defer", 5)
	case *ast.LabeledStmt:
		t.unsupported(s, "labels", 3)
	case *ast.TypeSwitchStmt:
		t.unsupported(s, "type switches", 6)
	default:
		t.unsupported(s, fmt.Sprintf("statement %T", s), 3)
	}
}

func (f *funcCtx) declStmt(s *ast.DeclStmt, ind int) {
	g := s.Decl.(*ast.GenDecl)
	switch g.Tok {
	case token.CONST:
		return // folded where used
	case token.VAR:
	default:
		f.t.unsupported(s, "local type declarations", 3)
		return
	}
	for _, sp := range g.Specs {
		vs := sp.(*ast.ValueSpec)
		for i, id := range vs.Names {
			obj := f.t.info.Defs[id]
			if obj == nil || id.Name == "_" {
				if i < len(vs.Values) {
					f.line(ind, "let _ := "+f.value(vs.Values[i]))
				}
				continue
			}
			v := f.t.zero(obj.Type(), id)
			if i < len(vs.Values) {
				if len(vs.Values) != len(vs.Names) {
					f.t.unsupported(vs, "var with a multi-value call", 3)
					return
				}
				v = f.value(vs.Values[i])
			}
			f.let(obj, id, v, ind)
		}
	}
}

// let declares a new local variable.
func (f *funcCtx) let(obj types.Object, at ast.Node, value string, ind int) {
	n := f.declare(obj, obj.Name(), 0)
	kw := "let"
	if f.mut[obj] {
		kw = "let mut"
	}
	f.line(ind, fmt.Sprintf("%s %s : %s := %s", kw, n, f.t.leanType(obj.Type(), at), strip(value)))
}

func (f *funcCtx) assignStmt(s *ast.AssignStmt, ind int) {
	t := f.t
	switch s.Tok {
	case token.DEFINE, token.ASSIGN:
	default:
		// x op= e
		op := map[token.Token]token.Token{
			token.ADD_ASSIGN: token.ADD, token.SUB_ASSIGN: token.SUB, token.MUL_ASSIGN: token.MUL,
			token.QUO_ASSIGN: token.QUO, token.REM_ASSIGN: token.REM, token.AND_ASSIGN: token.AND,
			token.OR_ASSIGN: token.OR, token.XOR_ASSIGN: token.XOR, token.SHL_ASSIGN: token.SHL,
			token.SHR_ASSIGN: token.SHR, token.AND_NOT_ASSIGN: token.AND_NOT,
		}[s.Tok]
		f.assign(s.Lhs[0], f.binop(op, s.Lhs[0], s.Rhs[0], t.info.Types[s.Lhs[0]].Type, s), ind)
		return
	}

	if f.swapIdiom(s, ind) || f.appendStmt(s, ind) {
		return
	}
	if len(s.Rhs) == 1 {
		if call, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr); ok && len(t.inoutArgs(call)) > 0 {
			f.callWithWriteBack(call, s, ind)
			return
		}
	}

	// target i is new (declared here) or existing.
	isNew := func(l ast.Expr) types.Object {
		if s.Tok != token.DEFINE {
			return nil
		}
		if id, ok := l.(*ast.Ident); ok {
			return t.info.Defs[id]
		}
		return nil
	}
	isBlank := func(l ast.Expr) bool {
		id, ok := l.(*ast.Ident)
		return ok && id.Name == "_"
	}

	if len(s.Rhs) == 1 && len(s.Lhs) > 1 {
		// a, b := f(x)
		call, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
		if !ok {
			t.unsupported(s, "this multi-value assignment", 3)
			return
		}
		r := f.tmp("r")
		f.line(ind, fmt.Sprintf("let %s ← %s", r, f.callTerm(call)))
		for i, l := range s.Lhs {
			v := r + proj(i, len(s.Lhs))
			switch {
			case isBlank(l):
			case isNew(l) != nil:
				f.let(isNew(l), l, v, ind)
			default:
				f.assign(l, v, ind)
			}
		}
		return
	}

	if len(s.Lhs) == 1 {
		l := s.Lhs[0]
		switch {
		case isBlank(l):
			f.line(ind, "let _ := "+f.value(s.Rhs[0]))
		case isNew(l) != nil:
			f.let(isNew(l), l, f.value(s.Rhs[0]), ind)
		default:
			f.assign(l, f.value(s.Rhs[0]), ind)
		}
		return
	}

	allNew := true
	for _, l := range s.Lhs {
		if isNew(l) == nil && !isBlank(l) {
			allNew = false
		}
	}
	if allNew {
		// Each new variable has its own Lean name, so the right-hand sides
		// cannot name them.
		for i, l := range s.Lhs {
			if isBlank(l) {
				f.line(ind, "let _ := "+f.value(s.Rhs[i]))
			} else {
				f.let(isNew(l), l, f.value(s.Rhs[i]), ind)
			}
		}
		return
	}

	// a, b = b, a: Go evaluates all the right-hand sides first.
	vals := make([]string, len(s.Rhs))
	for i, r := range s.Rhs {
		tn := f.tmp("t")
		f.line(ind, fmt.Sprintf("let %s := %s", tn, f.value(r)))
		vals[i] = tn
	}
	for i, l := range s.Lhs {
		switch {
		case isBlank(l):
		case isNew(l) != nil:
			f.let(isNew(l), l, vals[i], ind)
		default:
			f.assign(l, vals[i], ind)
		}
	}
}

// assign translates an assignment to x, or to a field x.f.g.
func (f *funcCtx) assign(l ast.Expr, value string, ind int) {
	l = ast.Unparen(l)
	switch x := l.(type) {
	case *ast.Ident:
		f.line(ind, fmt.Sprintf("%s := %s", f.ident(x), strip(value)))
	case *ast.SelectorExpr:
		// p.a.b = v  →  p := { p with a := { p.a with b := v } }
		var path []string
		e := ast.Expr(x)
		for {
			sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
			if !ok {
				break
			}
			path = append([]string{leanName(sel.Sel.Name)}, path...)
			e = sel.X
		}
		root, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			f.t.unsupported(l, "assignment to this expression", 5)
			return
		}
		base := f.ident(root)
		v := value
		for i := len(path) - 1; i >= 0; i-- {
			obj := base
			if i > 0 {
				obj = base + "." + strings.Join(path[:i], ".")
			}
			v = fmt.Sprintf("{ %s with %s := %s }", obj, path[i], v)
		}
		f.line(ind, fmt.Sprintf("%s := %s", base, v))
	case *ast.IndexExpr:
		root, ok := ast.Unparen(x.X).(*ast.Ident)
		if !ok {
			f.t.unsupported(l, "assignment to an element of this expression", 5)
			return
		}
		a := f.ident(root)
		f.line(ind, fmt.Sprintf("%s ← %s.set %s %s", a, a, atom(f.value(x.Index)), atom(strip(value))))
	default:
		f.t.unsupported(l, "assignment to this expression", 3)
	}
}

// swapIdiom translates a[i], a[j] = a[j], a[i] to a swap, which keeps the
// fact that the result is a permutation.
func (f *funcCtx) swapIdiom(s *ast.AssignStmt, ind int) bool {
	if s.Tok != token.ASSIGN || len(s.Lhs) != 2 || len(s.Rhs) != 2 {
		return false
	}
	idx := func(e ast.Expr) (*ast.Ident, ast.Expr, bool) {
		ix, ok := ast.Unparen(e).(*ast.IndexExpr)
		if !ok {
			return nil, nil, false
		}
		id, ok := ast.Unparen(ix.X).(*ast.Ident)
		return id, ix.Index, ok
	}
	same := func(a, b ast.Expr) bool { return types.ExprString(a) == types.ExprString(b) }
	a1, i1, ok1 := idx(s.Lhs[0])
	a2, i2, ok2 := idx(s.Lhs[1])
	b1, j1, ok3 := idx(s.Rhs[0])
	b2, j2, ok4 := idx(s.Rhs[1])
	if !(ok1 && ok2 && ok3 && ok4) || a1.Name != a2.Name || a1.Name != b1.Name || a1.Name != b2.Name ||
		!same(i1, j2) || !same(i2, j1) || hasCall(f.t.info, i1) || hasCall(f.t.info, i2) {
		return false
	}
	a := f.ident(a1)
	f.line(ind, fmt.Sprintf("%s ← %s.swap %s %s", a, a, atom(f.value(i1)), atom(f.value(i2))))
	return true
}

// appendStmt translates a = append(a, x, y), with the same variable a, to
// pushes. Other uses of append can share memory between two slices.
func (f *funcCtx) appendStmt(s *ast.AssignStmt, ind int) bool {
	if s.Tok != token.ASSIGN || len(s.Lhs) != 1 || len(s.Rhs) != 1 {
		return false
	}
	call, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
	if !ok {
		return false
	}
	fn, ok := ast.Unparen(call.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	if b, ok := f.t.info.Uses[fn].(*types.Builtin); !ok || b.Name() != "append" {
		return false
	}
	l, ok := ast.Unparen(s.Lhs[0]).(*ast.Ident)
	if !ok || len(call.Args) == 0 || call.Ellipsis.IsValid() {
		f.t.unsupported(s, "this use of append", 5)
		return true
	}
	src, ok := ast.Unparen(call.Args[0]).(*ast.Ident)
	if !ok || f.t.info.Uses[src] != f.t.info.Uses[l] {
		f.t.unsupported(s, "append to a different slice: the two slices can share memory", 5)
		return true
	}
	if _, isParam := f.paramNames[f.t.info.Uses[l]]; isParam {
		f.t.unsupported(s, "append to a slice parameter: the result can share memory with the caller's slice", 5)
		return true
	}
	a := f.ident(l)
	for _, x := range call.Args[1:] {
		f.line(ind, fmt.Sprintf("%s ← %s.push %s", a, a, atom(f.value(x))))
	}
	return true
}

// inoutArgs gives the arguments of a call that the callee writes (see
// findInOut), with the receiver as argument 0.
func (t *translator) inoutArgs(call *ast.CallExpr) []ast.Expr {
	callee := t.calledFunc(call)
	if callee == nil {
		return nil
	}
	args := call.Args
	if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok && callee.Type().(*types.Signature).Recv() != nil {
		args = append([]ast.Expr{sel.X}, args...)
	}
	var out []ast.Expr
	for _, i := range t.inout[callee] {
		if i < len(args) {
			out = append(out, args[i])
		}
	}
	return out
}

// callWithWriteBack translates a call of a function that writes some of its
// slice arguments: the function returns their final values after its
// results, and they go back to the variables. as is the assignment of the
// results, or nil.
func (f *funcCtx) callWithWriteBack(call *ast.CallExpr, as *ast.AssignStmt, ind int) {
	t := f.t
	callee := t.calledFunc(call)
	nres := callee.Type().(*types.Signature).Results().Len()
	args := t.inoutArgs(call)
	total := nres + len(args)
	r := f.tmp("r")
	f.line(ind, fmt.Sprintf("let %s ← %s", r, f.callTerm(call)))
	for k, a := range args {
		id, ok := ast.Unparen(a).(*ast.Ident)
		if !ok {
			t.unsupported(a, "a slice argument that the function writes must be a variable", 3)
			continue
		}
		f.line(ind, fmt.Sprintf("%s := %s%s", f.ident(id), r, proj(nres+k, total)))
	}
	if as == nil {
		return
	}
	for i, l := range as.Lhs {
		if i >= nres {
			break
		}
		v := r + proj(i, total)
		id, isID := l.(*ast.Ident)
		switch {
		case isID && id.Name == "_":
		case as.Tok == token.DEFINE && isID && t.info.Defs[id] != nil:
			f.let(t.info.Defs[id], l, v, ind)
		default:
			f.assign(l, v, ind)
		}
	}
}

// checkAliasing rejects code where two slices can share memory, because the
// model treats a slice as a value. Stage C (issue #5) adds shared memory.
func (f *funcCtx) checkAliasing() {
	t := f.t
	isSliceVar := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return false
		}
		v, ok := t.info.Uses[id].(*types.Var)
		if !ok {
			return false
		}
		_, ok = v.Type().Underlying().(*types.Slice)
		return ok
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, r := range n.Rhs {
				if isSliceVar(r) {
					t.unsupported(r, "a copy of a slice shares its memory", 5)
				}
			}
		case *ast.ValueSpec:
			for _, r := range n.Values {
				if isSliceVar(r) {
					t.unsupported(r, "a copy of a slice shares its memory", 5)
				}
			}
		case *ast.ReturnStmt:
			for _, r := range n.Results {
				if isSliceVar(r) {
					if _, isParam := f.paramNames[t.info.Uses[ast.Unparen(r).(*ast.Ident)]]; isParam {
						t.unsupported(r, "return of a slice parameter shares memory with the caller", 5)
					}
				}
			}
		case *ast.SliceExpr:
			t.unsupported(n, "slice expressions share memory", 5)
		case *ast.CompositeLit:
			for _, e := range n.Elts {
				if kv, ok := e.(*ast.KeyValueExpr); ok {
					e = kv.Value
				}
				if isSliceVar(e) {
					t.unsupported(e, "a slice in a struct or a slice shares its memory", 5)
				}
			}
		case *ast.CallExpr:
			seen := map[types.Object]bool{}
			for _, a := range n.Args {
				if isSliceVar(a) {
					o := t.info.Uses[ast.Unparen(a).(*ast.Ident)]
					if seen[o] {
						t.unsupported(a, "the same slice two times in one call", 5)
					}
					seen[o] = true
				}
			}
		}
		return true
	})
}

func (f *funcCtx) returnStmt(s *ast.ReturnStmt, ind int) {
	if len(f.inout) > 0 {
		var vals []string
		switch {
		case len(s.Results) == 0:
			vals = append(vals, f.resultNames[:len(f.results)]...)
		case len(s.Results) == 1 && f.sig.Results().Len() > 1:
			f.t.unsupported(s, "return f() in a function that writes a slice parameter", 3)
			return
		default:
			for _, r := range s.Results {
				vals = append(vals, f.value(r))
			}
		}
		f.line(ind, "return "+tuple(append(vals, f.inoutValues()...)))
		return
	}
	switch {
	case len(s.Results) == 0 && len(f.results) > 0:
		f.line(ind, "return "+tuple(f.resultNames))
	case len(s.Results) == 0:
		f.line(ind, "return ()")
	case len(s.Results) == 1 && f.sig.Results().Len() > 1:
		call, ok := ast.Unparen(s.Results[0]).(*ast.CallExpr)
		if !ok {
			f.t.unsupported(s, "this return", 3)
			return
		}
		f.line(ind, "return (← "+f.callTerm(call)+")")
	default:
		vals := make([]string, len(s.Results))
		for i, r := range s.Results {
			vals[i] = f.value(r)
		}
		if len(vals) == 1 {
			vals[0] = strip(vals[0])
		}
		f.line(ind, "return "+tuple(vals))
	}
}

func (f *funcCtx) ifStmt(s *ast.IfStmt, ind int) {
	if s.Init != nil {
		f.stmt(s.Init, ind)
	}
	f.line(ind, "if "+f.cond(s.Cond)+" then")
	f.block(s.Body.List, ind+1)
	switch e := s.Else.(type) {
	case nil:
	case *ast.BlockStmt:
		f.line(ind, "else")
		f.block(e.List, ind+1)
	case *ast.IfStmt:
		f.line(ind, "else")
		f.ifStmt(e, ind+1)
	}
}

// cond translates a condition of an if, a for or a switch case.
func (f *funcCtx) cond(e ast.Expr) string {
	return strip(f.expr(e).s)
}

func (f *funcCtx) forStmt(s *ast.ForStmt, ind int) {
	if s.Init != nil {
		f.stmt(s.Init, ind)
	}
	if s.Post != nil {
		ast.Inspect(s.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit, *ast.ForStmt, *ast.RangeStmt:
				return false
			case *ast.BranchStmt:
				if n.Tok == token.CONTINUE {
					f.t.unsupported(n, "continue in a for loop with a post statement", 3)
				}
			}
			return true
		})
	}
	cond, exitCond := "true", "true"
	if s.Cond != nil {
		if hasCall(f.t.info, s.Cond) {
			f.t.unsupported(s.Cond, "a function call in a loop condition", 3)
		}
		cond = f.cond(s.Cond)
		f.pure = true
		exitCond = f.cond(s.Cond)
		f.pure = false
	}
	// If the condition divides by a variable, it can panic, so it has
	// (← goDiv …), which cannot be in the while condition or in the
	// invariant. The loop becomes while true … do if ¬ cond then break.
	// The invariant uses plain division: the loop exits only after the
	// condition was evaluated without a panic, so the divisor is not zero.
	checkInBody := strings.Contains(cond, "(←")
	invs, dec := f.loopContracts(s, s.Body.Lbrace, false)
	hasExit := loopHasExit(s, s.Body)
	if !hasExit {
		// When the loop ends, the condition is false.
		invs = append(invs, fmt.Sprintf("(done → ¬ %s)", atom(exitCond)))
	}
	inv := "True"
	if len(invs) > 0 {
		inv = strings.Join(invs, " ∧\n"+strings.Repeat("  ", ind+3))
	}
	if checkInBody {
		f.line(ind, "while true")
	} else {
		f.line(ind, "while "+cond)
	}
	f.line(ind+1, "invariant done =>")
	f.line(ind+2, inv)
	f.line(ind+1, "decreasing "+dec)
	f.line(ind, "do")
	f.loops++
	saved := f.switches
	f.switches = 0
	if checkInBody {
		f.line(ind+1, "if ¬ "+atom(cond)+" then")
		f.line(ind+2, "break")
	}
	f.block(s.Body.List, ind+1)
	if s.Post != nil {
		f.stmt(s.Post, ind+1)
	}
	f.switches = saved
	f.loops--
}

func (f *funcCtx) switchStmt(s *ast.SwitchStmt, ind int) {
	if s.Init != nil {
		f.stmt(s.Init, ind)
	}
	tag := ""
	if s.Tag != nil {
		tag = f.value(s.Tag)
		if hasCall(f.t.info, s.Tag) || strings.ContainsAny(tag, " (") {
			tn := f.tmp("tag")
			f.line(ind, fmt.Sprintf("let %s := %s", tn, tag))
			tag = tn
		}
	}
	var def *ast.CaseClause
	var cases []*ast.CaseClause
	for _, c := range s.Body.List {
		cc := c.(*ast.CaseClause)
		for _, st := range cc.Body {
			if b, ok := st.(*ast.BranchStmt); ok && b.Tok == token.FALLTHROUGH {
				f.t.unsupported(b, "fallthrough", 3)
			}
		}
		if cc.List == nil {
			def = cc
			continue
		}
		cases = append(cases, cc)
	}
	f.switches++
	for i, cc := range cases {
		var conds []string
		for _, e := range cc.List {
			if hasCall(f.t.info, e) {
				f.t.unsupported(e, "a function call in a switch case", 3)
			}
			if tag != "" {
				conds = append(conds, fmt.Sprintf("%s = %s", tag, atom(f.value(e))))
			} else {
				conds = append(conds, f.cond(e))
			}
		}
		kw := "if"
		if i > 0 {
			kw = "else if"
		}
		if len(conds) > 1 {
			for i := range conds {
				conds[i] = atom(conds[i])
			}
		}
		f.line(ind, kw+" "+strings.Join(conds, " ∨ ")+" then")
		f.block(cc.Body, ind+1)
	}
	if def != nil {
		if len(cases) == 0 {
			f.block(def.Body, ind)
		} else {
			f.line(ind, "else")
			f.block(def.Body, ind+1)
		}
	}
	f.switches--
}

// terminates tells if a list of statements ends with a terminating statement
// (Go specification, "Terminating statements") that Lean accepts as the end
// of a function: a return, a panic, or an if or switch where each branch ends
// so. An infinite for loop is not one.
func terminates(list []ast.Stmt) bool {
	if len(list) == 0 {
		return false
	}
	switch s := list[len(list)-1].(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.ExprStmt:
		if c, ok := ast.Unparen(s.X).(*ast.CallExpr); ok {
			if id, ok := c.Fun.(*ast.Ident); ok && id.Name == "panic" {
				return true
			}
		}
	case *ast.BlockStmt:
		return terminates(s.List)
	case *ast.IfStmt:
		if s.Else == nil || !terminates(s.Body.List) {
			return false
		}
		return terminates([]ast.Stmt{s.Else})
	case *ast.SwitchStmt:
		hasDefault := false
		for _, c := range s.Body.List {
			cc := c.(*ast.CaseClause)
			if cc.List == nil {
				hasDefault = true
			}
			if !terminates(cc.Body) {
				return false
			}
		}
		return hasDefault
	}
	return false
}

// hasCall tells if an expression has a function call. A conversion and the
// built-ins len, min and max are not calls: they have no effects.
func hasCall(info *types.Info, e ast.Expr) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok || info.Types[c.Fun].IsType() {
			return !found
		}
		if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
			if b, ok := info.Uses[id].(*types.Builtin); ok {
				switch b.Name() {
				case "len", "min", "max":
					return true
				}
			}
		}
		found = true
		return false
	})
	return found
}

// proj gives the Lean projection of element i of an n-tuple.
func proj(i, n int) string {
	if n == 1 {
		return ""
	}
	s := ""
	for j := 0; j < i; j++ {
		s += ".2"
	}
	if i < n-1 {
		s += ".1"
	}
	return s
}

func tuple(vals []string) string {
	if len(vals) == 1 {
		return vals[0]
	}
	return "(" + strings.Join(vals, ", ") + ")"
}

func conj(parts []string) string {
	if len(parts) == 0 {
		return "True"
	}
	if len(parts) == 1 {
		return strip(parts[0])
	}
	ps := make([]string, len(parts))
	for i, p := range parts {
		ps[i] = atom(p)
	}
	return strings.Join(ps, " ∧ ")
}

// atom puts parentheses around a term if it has a space and is not already
// in parentheses.
// strip removes the outer parentheses of a term, if they enclose all of it.
// It keeps the parentheses of a type ascription (x : T) and of a nested
// action (← x).
func strip(s string) string {
	for strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")") && balanced(s[1:len(s)-1]) &&
		!strings.HasPrefix(s, "(←") && !hasTopLevelColon(s[1:len(s)-1]) {
		s = s[1 : len(s)-1]
	}
	return s
}

// hasTopLevelColon tells if s has " : " outside parentheses and braces.
func hasTopLevelColon(s string) bool {
	d := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(', '{', '[':
			d++
		case ')', '}', ']':
			d--
		case ':':
			if d == 0 && i > 0 && s[i-1] == ' ' && i+1 < len(s) && s[i+1] == ' ' {
				return true
			}
		}
	}
	return false
}

func atom(s string) string {
	if !strings.ContainsAny(s, " \n") {
		return s
	}
	if strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")") && balanced(s[1:len(s)-1]) {
		return s
	}
	return "(" + s + ")"
}

func balanced(s string) bool {
	d := 0
	for _, r := range s {
		switch r {
		case '(':
			d++
		case ')':
			d--
			if d < 0 {
				return false
			}
		}
	}
	return d == 0
}

// rangeStmt translates a range loop over a slice, an array or an integer
// into a while loop with a counter:
//
//	let n := a.len
//	let mut i : Int64 := 0
//	while i < n invariant … decreasing (n - i) do
//	  let v ← a.get i
//	  let i₁ := i      -- the index in this iteration
//	  i := i + 1
//	  body
//
// In //lean:invariant, the index variable is the counter: the number of
// iterations that are done. The translator adds 0 ≤ i ≤ n and, for a slice,
// len(a) == n. //lean:decreases is not necessary.
func (f *funcCtx) rangeStmt(s *ast.RangeStmt, ind int) {
	t := f.t
	if s.Tok == token.ASSIGN {
		t.unsupported(s, "range with = (use :=)", 3)
		return
	}
	xt := t.info.Types[s.X].Type
	var src, n string
	var elem types.Type
	switch u := xt.Underlying().(type) {
	case *types.Slice, *types.Array:
		id, ok := ast.Unparen(s.X).(*ast.Ident)
		if !ok {
			t.unsupported(s.X, "range over an expression that is not a variable", 3)
			return
		}
		obj := t.info.Uses[id]
		ast.Inspect(s.Body, func(nd ast.Node) bool {
			if as, ok := nd.(*ast.AssignStmt); ok {
				for _, l := range as.Lhs {
					if lid, ok := ast.Unparen(l).(*ast.Ident); ok && t.info.Uses[lid] == obj {
						t.unsupported(l, "assignment to the slice of a range loop in its body", 3)
					}
				}
			}
			return true
		})
		src = f.ident(id)
		n = f.tmp("n")
		f.line(ind, fmt.Sprintf("let %s := %s.len", n, src))
		if sl, ok := u.(*types.Slice); ok {
			elem = sl.Elem()
		} else {
			elem = u.(*types.Array).Elem()
		}
	case *types.Basic:
		if !isSigned(xt) {
			t.unsupported(s.X, "range over this type", 12)
			return
		}
		n = f.tmp("n")
		f.line(ind, fmt.Sprintf("let %s : %s := %s", n, t.leanType(xt, s), strip(f.value(s.X))))
	case *types.Map:
		t.unsupported(s.X, "range over a map", 12)
		return
	default:
		t.unsupported(s.X, "range over "+types.TypeString(xt, t.qualifier), 12)
		return
	}

	var keyObj, valObj types.Object
	if id, ok := s.Key.(*ast.Ident); ok && id.Name != "_" {
		keyObj = t.info.Defs[id]
	}
	if id, ok := s.Value.(*ast.Ident); ok && id.Name != "_" {
		valObj = t.info.Defs[id]
	}
	cty := "Int64"
	if src == "" {
		cty = t.leanType(xt, s)
	}
	var counter string
	if keyObj != nil {
		counter = f.declare(keyObj, keyObj.Name(), 0)
	} else {
		counter = f.tmp("i")
	}
	f.line(ind, fmt.Sprintf("let mut %s : %s := 0", counter, cty))

	invs, dec := f.loopContracts(s, s.Body.Lbrace, true)
	auto := []string{fmt.Sprintf("(0 ≤ %s.toInt ∧ %s.toInt ≤ %s.toInt)", counter, counter, n)}
	if src != "" {
		auto = append(auto, fmt.Sprintf("((%s.size : Int) = %s.toInt)", src, n))
	}
	invs = append(auto, invs...)
	if !loopHasExit(s, s.Body) {
		invs = append(invs, fmt.Sprintf("(done → ¬ %s < %s)", counter, n))
	}
	if dec == "" {
		dec = fmt.Sprintf("(%s.toInt - %s.toInt).toNat", n, counter)
	}
	f.line(ind, fmt.Sprintf("while %s < %s", counter, n))
	f.line(ind+1, "invariant done =>")
	f.line(ind+2, strings.Join(invs, " ∧\n"+strings.Repeat("  ", ind+3)))
	f.line(ind+1, "decreasing "+dec)
	f.line(ind, "do")
	f.loops++
	saved := f.switches
	f.switches = 0
	if valObj != nil {
		f.let(valObj, s.Value, fmt.Sprintf("(← %s.get %s)", src, counter), ind+1)
	}
	if keyObj != nil {
		// The body sees the index of this iteration, in its own variable.
		cur := f.declare(keyObj, keyObj.Name(), 0)
		kw := "let"
		if f.mut[keyObj] {
			kw = "let mut"
		}
		f.line(ind+1, fmt.Sprintf("%s %s : %s := %s", kw, cur, cty, counter))
	}
	f.line(ind+1, fmt.Sprintf("%s := %s + 1", counter, counter))
	f.block(s.Body.List, ind+1)
	f.switches = saved
	f.loops--
	_ = elem
}

// loopHasExit tells if a break or a return in the body of loop can end it.
// Then the loop can end with done = true while its condition is true.
func loopHasExit(loop ast.Node, body *ast.BlockStmt) bool {
	hasExit := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ForStmt, *ast.RangeStmt:
			// A break in a nested loop ends only that loop, but a return
			// in it ends this loop too.
			ast.Inspect(n, func(m ast.Node) bool {
				if _, ok := m.(*ast.ReturnStmt); ok {
					hasExit = true
				}
				return true
			})
			return false
		case *ast.BranchStmt:
			if n.Tok == token.BREAK {
				hasExit = true
			}
		case *ast.ReturnStmt:
			hasExit = true
		}
		return true
	})
	return hasExit
}
