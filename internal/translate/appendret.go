package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// An append function returns append(p, …) on its slice parameter p, or p,
// or the result of another append function on p, as unicode/utf8.AppendRune
// does. In Go the result can share memory with the caller's slice. So the
// caller must assign the result to the same variable, v = F(v, …), or
// return it from an append function for the same parameter: then the old
// slice has no other name, and the sharing cannot be seen. In the model,
// append makes a new slice.

// findAppendRet finds the append functions and their parameter.
func (t *translator) findAppendRet(funcs []*ast.FuncDecl) {
	t.appendRet = map[*types.Func]int{}
	for changed := true; changed; {
		changed = false
		for _, fd := range funcs {
			fn := t.funcObj(fd)
			if _, ok := t.appendRet[fn]; ok {
				continue
			}
			sig := fn.Type().(*types.Signature)
			if sig.Results().Len() != 1 {
				continue
			}
			params := allParams(sig)
			for i, p := range params {
				if _, ok := p.Type().Underlying().(*types.Slice); !ok || !types.Identical(p.Type(), sig.Results().At(0).Type()) {
					continue
				}
				written := false
				for _, k := range t.inout[fn] {
					if k == i {
						written = true
					}
				}
				if !written && t.returnsAppendOf(fd, p) {
					t.appendRet[fn] = i
					changed = true
					break
				}
			}
		}
	}
}

// returnsAppendOf tells if a return of fd gives append(p, …) or the result
// of an append function on p.
func (t *translator) returnsAppendOf(fd *ast.FuncDecl, p *types.Var) bool {
	found := false
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			if len(n.Results) == 1 && t.appendOfParam(n.Results[0], p) {
				found = true
			}
		}
		return !found
	})
	return found
}

// appendOfParam tells if e is append(p, …), or F(…, p, …) with p at the
// parameter of the append function F.
func (t *translator) appendOfParam(e ast.Expr, p *types.Var) bool {
	call, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(call.Args) == 0 {
		return false
	}
	isP := func(a ast.Expr) bool {
		id, ok := ast.Unparen(a).(*ast.Ident)
		return ok && t.info.Uses[id] == p
	}
	if id, ok := ast.Unparen(call.Fun).(*ast.Ident); ok {
		if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "append" {
			return isP(call.Args[0]) && !call.Ellipsis.IsValid()
		}
	}
	if callee := t.calledFunc(call); callee != nil {
		if m, ok := t.stdModel(callee); ok && m.appendArg {
			// slices.Insert(p, …) and slices.Delete(p, …).
			return isP(call.Args[0])
		}
		if i, ok := t.appendRetOf(callee); ok {
			args := call.Args
			if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok && callee.Type().(*types.Signature).Recv() != nil {
				args = append([]ast.Expr{sel.X}, args...)
			}
			return i < len(args) && i != packedParam(call, callee) && isP(args[i])
		}
	}
	return false
}

// appendParam gives the parameter of the function f if it is an append
// function, or nil.
func (f *funcCtx) appendParam() *types.Var {
	if f.lit != nil {
		return nil
	}
	fn := f.t.funcObj(f.fd)
	i, ok := f.t.appendRet[fn]
	if !ok {
		return nil
	}
	return allParams(fn.Type().(*types.Signature))[i]
}

// checkAppendRet checks the uses of append functions in f, and of append
// on the parameter of f if f is an append function.
func (f *funcCtx) checkAppendRet() {
	t := f.t
	own := f.appendParam()
	ok := map[*ast.CallExpr]bool{}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			// v = F(v, …)
			if n.Tok == token.ASSIGN && len(n.Lhs) == 1 && len(n.Rhs) == 1 {
				if call, isCall := ast.Unparen(n.Rhs[0]).(*ast.CallExpr); isCall {
					if l, isID := ast.Unparen(n.Lhs[0]).(*ast.Ident); isID {
						if v, isVar := t.info.Uses[l].(*types.Var); isVar && t.appendOfParam(call, v) && !t.isBuiltinAppend(call) {
							ok[call] = true
							// slices.Insert and slices.Delete move the elements
							// in the memory of the caller's slice.
							if _, isParam := f.paramNames[v]; isParam && v != own && t.isStdAppend(call) {
								t.unsupportedShared(call, "slices.Insert, slices.Delete or slices.DeleteFunc on a slice parameter: the call writes the caller's slice", RuleSummary)
							}
						}
					}
				}
			}
		case *ast.ReturnStmt:
			// return F(p, …) or return append(p, …) in an append function for p.
			if own != nil && len(n.Results) == 1 {
				if call, isCall := ast.Unparen(n.Results[0]).(*ast.CallExpr); isCall && t.appendOfParam(call, own) {
					ok[call] = true
				}
			}
		}
		return true
	})
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		call, isCall := n.(*ast.CallExpr)
		if !isCall || ok[call] {
			return true
		}
		if t.isBuiltinAppend(call) {
			if own != nil && len(call.Args) > 0 {
				if id, isID := ast.Unparen(call.Args[0]).(*ast.Ident); isID && t.info.Uses[id] == own {
					t.unsupportedShared(call, "append to the slice parameter of an append function other than in a return", RuleUnclassified)
				}
			}
			return true
		}
		if callee := t.calledFunc(call); callee != nil {
			if m, isStd := t.stdModel(callee); isStd && m.appendArg {
				t.unsupportedShared(call, "the result of slices."+callee.Name()+" can share memory with its slice argument: assign it to the same variable (v = slices."+callee.Name()+"(v, …))", f.ruleOfAppend(call))
				return true
			}
			// F(a, b) of an append function on its ... parameter: the
			// parameter is a new slice, so the result shares no memory.
			if i, isAppend := t.appendRetOf(callee); isAppend && i != packedParam(call, callee) {
				t.unsupportedShared(call, "the result of "+callee.Name()+" can share memory with its slice argument: assign it to the same variable (v = "+callee.Name()+"(v, …))", f.ruleOfAppend(call))
			}
		}
		return true
	})
}

func (t *translator) isBuiltinAppend(call *ast.CallExpr) bool {
	id, ok := ast.Unparen(call.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	b, ok := t.info.Uses[id].(*types.Builtin)
	return ok && b.Name() == "append"
}

// isStdAppend tells if call is slices.Insert or slices.Delete.
func (t *translator) isStdAppend(call *ast.CallExpr) bool {
	callee := t.calledFunc(call)
	if callee == nil {
		return false
	}
	m, ok := t.stdModel(callee)
	return ok && m.appendArg
}
