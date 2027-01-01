package translate

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

// defaultMeasure gives the //lean:decreases of a counting loop that has none (issue #1829), as
// the text of a contract: for for …; i < e; i++ it is e - i. Lean proves it, as one that the user
// writes, so a wrong one gives a proof that fails, and not a false proof.
//
// It gives "" in a declaration that no contract uses, if the package has contracts: such a
// declaration is left out if it does not translate. With a measure it would translate, and a
// package that passes check would then need an invariant for a loop that nobody asked about.
//
// It also gives "" if the proof would need an invariant that go2lean does not know: if the body can
// change i or something that e reads, or if e is not simple.
func (t *translator) defaultMeasure(n ast.Node) string {
	fs, ok := n.(*ast.ForStmt)
	if !ok || fs.Cond == nil || t.cur != nil && t.scope.skippable(t.objOf(t.cur)) {
		return ""
	}
	cond, ok := ast.Unparen(fs.Cond).(*ast.BinaryExpr)
	if !ok {
		return ""
	}
	post, ok := fs.Post.(*ast.IncDecStmt)
	if !ok {
		return ""
	}
	i, ok := ast.Unparen(cond.X).(*ast.Ident)
	p, ok2 := ast.Unparen(post.X).(*ast.Ident)
	if !ok || !ok2 || t.info.Uses[i] == nil || t.info.Uses[i] != t.info.Uses[p] || !isInteger(t.info.TypeOf(i)) {
		return ""
	}
	reads := map[types.Object]bool{t.info.Uses[i]: true}
	if !t.simpleBound(cond.Y, reads) || t.changesIn(fs.Body, reads) {
		return ""
	}
	text := types.ExprString(cond.Y)
	if v := t.info.Types[cond.Y].Value; v != nil {
		// The condition of the model has the value, also for the len of an array.
		text = constant.ToInt(v).ExactString()
	}
	e := "(" + text + ")"
	switch {
	case post.Tok == token.INC && cond.Op == token.LSS:
		return e + " - " + i.Name
	case post.Tok == token.INC && cond.Op == token.LEQ:
		return e + " - " + i.Name + " + 1"
	case post.Tok == token.DEC && cond.Op == token.GTR:
		return i.Name + " - " + e
	case post.Tok == token.DEC && cond.Op == token.GEQ:
		return i.Name + " - " + e + " + 1"
	}
	return ""
}

// simpleBound tells if e is a constant, a variable, a field, len of one that is not a map (a
// proof does not know how a map grows), or a sum or a difference of these, and adds the variables in it to reads. The variable of the loop is not
// permitted.
func (t *translator) simpleBound(e ast.Expr, reads map[types.Object]bool) bool {
	e = ast.Unparen(e)
	if t.info.Types[e].Value != nil {
		return true
	}
	switch e := e.(type) {
	case *ast.Ident:
		v, ok := t.info.Uses[e].(*types.Var)
		if !ok || reads[v] && len(reads) == 1 || v.Parent() == t.pkg.Scope() {
			return false // another function can change a variable of the package
		}
		reads[v] = true
		return true
	case *ast.SelectorExpr:
		sel := t.info.Selections[e]
		return sel != nil && sel.Kind() == types.FieldVal && t.simpleBound(e.X, reads)
	case *ast.CallExpr:
		id, ok := ast.Unparen(e.Fun).(*ast.Ident)
		if len(e.Args) == 1 {
			if _, isMap := underlying(t.info.TypeOf(e.Args[0])).(*types.Map); isMap {
				return false
			}
		}
		return ok && id.Name == "len" && t.info.Types[id].IsBuiltin() && len(e.Args) == 1 && t.simpleBound(e.Args[0], reads)
	case *ast.BinaryExpr:
		return (e.Op == token.ADD || e.Op == token.SUB) && t.simpleBound(e.X, reads) && t.simpleBound(e.Y, reads)
	}
	return false
}

// changesIn tells if body can change one of vars: an assignment to it or to a field of it, its
// address, a method with a pointer receiver, or a pointer that a call gets. A write of an element
// (x[k] = v) does not change len(x).
func (t *translator) changesIn(body ast.Node, vars map[types.Object]bool) bool {
	changes := false
	// root tells if e is one of vars, or a field of it.
	root := func(e ast.Expr) bool {
		for {
			switch x := ast.Unparen(e).(type) {
			case *ast.Ident:
				return vars[t.info.Uses[x]]
			case *ast.SelectorExpr:
				e = x.X
			case *ast.StarExpr:
				e = x.X
			default:
				return false
			}
		}
	}
	isPtr := func(ty types.Type) bool {
		if ty == nil {
			return false
		}
		_, ok := ty.Underlying().(*types.Pointer)
		return ok
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				changes = changes || root(l)
			}
			for _, r := range n.Rhs {
				changes = changes || isPtr(t.info.TypeOf(r)) && root(r) // a second name
			}
		case *ast.IncDecStmt:
			changes = changes || root(n.X)
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				changes = changes || n.Key != nil && root(n.Key) || n.Value != nil && root(n.Value)
			}
		case *ast.UnaryExpr:
			changes = changes || n.Op == token.AND && root(n.X)
		case *ast.CallExpr:
			for _, a := range n.Args {
				changes = changes || isPtr(t.info.TypeOf(a)) && root(a)
			}
			if sel, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok && root(sel.X) {
				if s := t.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
					if r := s.Obj().(*types.Func).Type().(*types.Signature).Recv(); r != nil && isPtr(r.Type()) {
						changes = true
					}
				}
			}
		}
		return !changes
	})
	return changes
}
