package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// writeAfterDefer gives a statement or a call that can write memory of the
// arguments of a deferred call after the defer statement, or nil
// (issue #971).
//
// Go evaluates the arguments at the defer statement, and the call reads the
// memory behind a slice, a map or a pointer when the function returns. The
// model has the values of the defer statement. The two are the same if no
// argument can hold memory, or if nothing after the defer writes memory. Two
// names can have the same memory, so each write counts, whatever its variable
// is: of an element, a map or a place behind a pointer, of a variable whose
// address the function takes, an append, and a call that writes an argument.
// The nodes of a marked type (//lean:heap) are not a part of this: the
// deferred call reads the heap at the return, as in Go.
func (f *funcCtx) writeAfterDefer(s *ast.DeferStmt, fn *types.Func) ast.Node {
	t := f.t
	sig := t.calleeSig(s.Call, fn)
	holds := false
	if r := sig.Recv(); r != nil {
		holds = mayHold(r.Type())
	}
	for i := 0; i < sig.Params().Len(); i++ {
		ty := sig.Params().At(i).Type()
		if sig.Variadic() && i == sig.Params().Len()-1 && !s.Call.Ellipsis.IsValid() {
			ty = ty.(*types.Slice).Elem() // the slice of the arguments is new
		}
		holds = holds || mayHold(ty)
	}
	if !holds {
		return nil
	}
	addressed := f.addressedVars()
	// The order is that of the tree: a place that rewriteAliases put there has
	// the position of another. A goto can go back to each write.
	after := hasGoto(f.fd.Body)
	var found ast.Node
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if n == nil || found != nil {
			return false
		}
		if n == ast.Node(s) {
			after = true
			return false // its arguments are evaluated at the defer
		}
		if !after {
			return true
		}
		placesWritten(t.info, n, func(e ast.Expr) {
			if isBlank(e) {
				return
			}
			if v := directRoot(t.info, e); v == nil || addressed[v] || isBuiltinWrite(n) {
				found = n
			}
		})
		if c, ok := n.(*ast.CallExpr); ok && t.callWritesMemory(c) {
			found = n
		}
		return found == nil
	})
	return found
}

// calleeSig gives the signature of a call of fn, with the type arguments of
// the call.
func (t *translator) calleeSig(c *ast.CallExpr, fn *types.Func) *types.Signature {
	sig := fn.Type().(*types.Signature)
	if s, ok := t.typeOf(c.Fun).(*types.Signature); ok && sig.TypeParams().Len() > 0 {
		return s // F[int]: a function has no receiver to lose here
	}
	return sig
}

// isBuiltinWrite tells if n is a call: delete, clear or copy writes memory
// behind its argument, also if that is a variable.
func isBuiltinWrite(n ast.Node) bool {
	_, ok := n.(*ast.CallExpr)
	return ok
}

// callWritesMemory tells if a call can write memory: an append, a call that
// writes an argument, an operation that shows the writes of another goroutine,
// and each call with the address of a variable.
func (t *translator) callWritesMemory(c *ast.CallExpr) bool {
	if t.isBuiltinAppend(c) || t.isStdAppend(c) || len(t.inoutArgs(c)) > 0 {
		return true
	}
	if fn := t.calledFunc(c); fn != nil {
		if _, ok := t.appendRetOf(fn); ok {
			return true
		}
	}
	if place, unknown := t.atomicHavoc(c); place != nil || unknown {
		return true
	}
	for _, a := range c.Args {
		if u, ok := ast.Unparen(a).(*ast.UnaryExpr); ok && u.Op == token.AND {
			return true
		}
	}
	return false
}

// addressedVars gives the variables whose memory another value can have: the
// function takes their address, as Go also does for a method with a pointer
// receiver, or makes a slice of an array in them.
func (f *funcCtx) addressedVars() map[*types.Var]bool {
	info := f.t.info
	out := map[*types.Var]bool{}
	mark := func(e ast.Expr) {
		if v := directRoot(info, e); v != nil {
			out[v] = true
		}
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				mark(n.X)
			}
		case *ast.SliceExpr:
			if _, ok := info.TypeOf(n.X).Underlying().(*types.Array); ok {
				mark(n.X)
			}
		case *ast.SelectorExpr:
			if sel := info.Selections[n]; sel != nil && sel.Kind() == types.MethodVal {
				if r := sel.Obj().(*types.Func).Type().(*types.Signature).Recv(); r != nil {
					if _, ok := r.Type().Underlying().(*types.Pointer); ok {
						mark(n.X)
					}
				}
			}
		}
		return true
	})
	return out
}
