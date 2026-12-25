package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// Contexts in a concurrent program (issue #358, step 1 of #1125).
//
// A context.Context, a context.CancelFunc and an error are integers of the
// model, and 0 is nil for each of them (see Conc.Ctx):
//   - a context is -1 for context.Background(), -2 for context.TODO(), and
//     h + 1 for the context of context.WithCancel with the Done channel h;
//   - a CancelFunc has the number of its context;
//   - an error is 1 for context.Canceled and 2 for context.DeadlineExceeded.
//
// So == is exact: Go compares two contexts of WithCancel by their pointers,
// and these errors are one value each. No other value can get into such a
// variable: ctxTypes has the check.

// sysContext says that the type is context.Context.
func sysContext(ty types.Type) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "context" && n.Obj().Name() == "Context"
}

// sysError says that the type is error.
func sysError(ty types.Type) bool {
	return types.Identical(ty, types.Universe.Lookup("error").Type())
}

// sysCancel says that the type is context.CancelFunc or func(): the only
// function values of the model are those of context.WithCancel, and nil.
func sysCancel(ty types.Type) bool {
	ty = types.Unalias(ty)
	if n, ok := ty.(*types.Named); ok {
		return n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "context" && n.Obj().Name() == "CancelFunc"
	}
	sig, ok := ty.(*types.Signature)
	return ok && sig.Recv() == nil && sig.Params().Len() == 0 && sig.Results().Len() == 0 && sig.TypeParams().Len() == 0
}

// contextErrs gives the number of an error variable of the package context.
var contextErrs = map[string]int{"Canceled": 1, "DeadlineExceeded": 2}

// contextErr gives the name of the error variable of the package context that
// the expression is, or "".
func (t *translator) contextErr(e ast.Expr) string {
	sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
	if !ok {
		return ""
	}
	v, ok := t.info.Uses[sel.Sel].(*types.Var)
	if !ok || v.IsField() || v.Pkg() == nil || v.Pkg().Path() != "context" || contextErrs[v.Name()] == 0 {
		return ""
	}
	return v.Name()
}

// ctxTypes rejects what would put another value in a variable of the type
// error or context.Context: Go converts a value of another type with these
// methods, with no text for it in the program. The model would keep the value
// and lose its type. It also rejects an assignment to context.Canceled.
func (t *translator) ctxTypes(order []*ast.FuncDecl) {
	errType := types.Universe.Lookup("error").Type().Underlying().(*types.Interface)
	var ctxType *types.Interface
	for _, p := range t.pkg.Imports() {
		if p.Path() == "context" {
			if o := p.Scope().Lookup("Context"); o != nil {
				ctxType, _ = o.Type().Underlying().(*types.Interface)
			}
		}
	}
	used := false // the program has a value of the type error or context.Context
	type value struct {
		at ast.Expr
		ty types.Type
	}
	var other []value
	seen := map[types.Type]bool{}
	var check func(e ast.Expr, ty types.Type)
	check = func(e ast.Expr, ty types.Type) {
		switch u := types.Unalias(ty).(type) {
		case nil:
			return
		case *types.Tuple:
			for i := 0; i < u.Len(); i++ {
				check(e, u.At(i).Type())
			}
			return
		}
		if sysError(ty) || sysContext(ty) {
			used = true
			return
		}
		if types.IsInterface(ty) || seen[ty] {
			return
		}
		if types.Implements(ty, errType) || ctxType != nil && types.Implements(ty, ctxType) {
			seen[ty] = true
			other = append(other, value{e, ty})
		}
	}
	for _, fd := range order {
		if t.sysLitOf[fd] != nil || fd.Body == nil {
			continue // a literal is in the body of its function
		}
		ast.Inspect(fd, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.RangeStmt:
				// The elements have no expression.
				switch u := t.info.TypeOf(n.X).Underlying().(type) {
				case *types.Slice:
					check(n.X, u.Elem())
				case *types.Array:
					check(n.X, u.Elem())
				case *types.Chan:
					check(n.X, u.Elem())
				}
			case ast.Expr:
				if tv, ok := t.info.Types[n]; ok && tv.IsType() {
					return true // the name of a type is no value of it
				} else if ok {
					check(n, tv.Type)
				} else if id, ok := n.(*ast.Ident); ok {
					if v, ok := t.info.ObjectOf(id).(*types.Var); ok {
						check(id, v.Type())
					}
				}
			}
			return true
		})
	}
	if !used {
		return
	}
	for _, v := range other {
		t.unsupported(v.at, "a value of the type "+types.TypeString(v.ty, t.qualifier)+", which can be an error or a context, in a concurrent program that has values of the type error or context.Context (the errors of the model are nil, context.Canceled and context.DeadlineExceeded)")
	}
	t.contextErrChanges()
}

// contextErrChanges rejects an assignment to context.Canceled or
// context.DeadlineExceeded, and its address, in the whole package.
func (t *translator) contextErrChanges() {
	if t.contextErrsChecked {
		return
	}
	t.contextErrsChecked = true
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			var written []ast.Expr
			switch n := n.(type) {
			case *ast.AssignStmt:
				written = n.Lhs
			case *ast.RangeStmt:
				written = []ast.Expr{n.Key, n.Value}
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					written = []ast.Expr{n.X}
				}
			}
			for _, e := range written {
				if e == nil {
					continue
				}
				if name := t.contextErr(e); name != "" {
					t.unsupported(e, "a change of context."+name+" in a package with a concurrent program that uses errors")
				}
			}
			return true
		})
	}
}

// contextFunc gives the name of the function of the package context that a
// call calls, or "".
func (sf *sysFunc) contextFunc(e ast.Expr) string {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return ""
	}
	fn := sf.t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "context" || fn.Type().(*types.Signature).Recv() != nil {
		return ""
	}
	return fn.Name()
}

// contextMethod gives the context and the name of the method that a call of a
// method of a context.Context calls, or "".
func (sf *sysFunc) contextMethod(c *ast.CallExpr) (ast.Expr, string) {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil, ""
	}
	if s := sf.t.info.Selections[sel]; s == nil || s.Kind() != types.MethodVal || !sysContext(sf.t.info.TypeOf(sel.X)) {
		return nil, ""
	}
	return sel.X, sel.Sel.Name
}

// withCancel translates ctx, cancel := context.WithCancel(parent).
func (sf *sysFunc) withCancel(lhs []ast.Expr, c *ast.CallExpr, at ast.Node) {
	parent := sf.exprOf(c.Args[0], sf.t.callee(c).Type().(*types.Signature).Params().At(0).Type())
	d, flush := sf.dsts(lhs, at)
	// The context and its CancelFunc have one number.
	sf.emit(at, fmt.Sprintf(".makeCtx %d %s", d[0], parent))
	sf.emit(at, fmt.Sprintf(".assign %d (.var %d)", d[1], d[0]))
	flush()
}

// cancelValue says that the expression, the function of a call, is a variable
// or a part of one that holds a CancelFunc.
func (sf *sysFunc) cancelValue(e ast.Expr) bool {
	t := sf.t
	if !sysCancel(t.info.TypeOf(e)) {
		return false
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		_, ok := t.info.Uses[e].(*types.Var)
		return ok
	case *ast.SelectorExpr:
		_, ok := t.info.Uses[e.Sel].(*types.Var)
		return ok
	case *ast.IndexExpr:
		_, generic := t.info.TypeOf(e.X).Underlying().(*types.Signature)
		return !generic
	}
	return false
}

// contextCall translates a call of a context that gives a value: Background,
// TODO, ctx.Done(), ctx.Err() and errors.Is.
func (sf *sysFunc) contextCall(c *ast.CallExpr) (string, bool) {
	switch sf.contextFunc(c) {
	case "Background":
		return "(.lit (-1))", true
	case "TODO":
		return "(.lit (-2))", true
	}
	if fn := sf.t.callee(c); fn != nil && fn.FullName() == "errors.Is" && len(c.Args) == 2 {
		// The errors of the model have no Unwrap and no Is method.
		ty := types.Universe.Lookup("error").Type()
		return "(.eq " + sf.exprOf(c.Args[0], ty) + " " + sf.exprOf(c.Args[1], ty) + ")", true
	}
	x, name := sf.contextMethod(c)
	switch name {
	case "Done":
		ctx := sf.expr(x)
		// A method of a nil interface panics.
		sf.check(c, "(.not (.eq "+ctx+" (.lit 0)))")
		// h + 1 gives h, and the others a nil channel, -1.
		return fmt.Sprintf("(.sub (.mul (.lt (.lit 0) %s) %s) (.lit 1))", ctx, ctx), true
	case "Err":
		ctx, dst := sf.expr(x), sf.tmp()
		sf.emit(c, fmt.Sprintf(".ctxErr %d %s", dst, ctx))
		return fmt.Sprintf("(.var %d)", dst), true
	}
	return "", false
}
