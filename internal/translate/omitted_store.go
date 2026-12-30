package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// storedStorage calls visit for each package-level variable that the function or the
// declaration n, which nothing verified uses, gives memory that other code can have too:
// cur = b, for a parameter b (issue #1431). The variable of the model would not change with
// that memory. checkStateUses has a stricter rule for the functions that are translated.
func (t *translator) storedStorage(n ast.Node, visit func(id *ast.Ident)) {
	var b *bodyFlow
	ast.Inspect(n, func(n ast.Node) bool {
		as, ok := n.(*ast.AssignStmt)
		if !ok {
			return true
		}
		for i, l := range as.Lhs {
			if t.stateRoot(l) == nil || !sharesMemory(t.typeOf(l)) && !errorIn(t.typeOf(l)) {
				continue
			}
			if b == nil {
				if t.paramUses == nil {
					t.findParamUses()
				}
				b = t.newBodyFlow(t.enclosing(as))
			}
			id, _ := t.placeRoot(l)
			switch {
			case errorIn(t.typeOf(l)) && b.errorShares(as.Rhs[min(i, len(as.Rhs)-1)]):
				visit(id)
			case !sharesMemory(t.typeOf(l)):
			case len(as.Lhs) != len(as.Rhs):
				if !b.fromLibrary(as.Rhs[0]) {
					visit(id)
				}
			case !t.freshDeep(as.Rhs[i], l) && !b.newCall(as.Rhs[i]) && (hasIndex(l) || !b.detached(as.Rhs[i])):
				visit(id) // a loop can give the same memory to two places with an index
			}
		}
		return true
	})
}

// enclosing gives the function that has the node n, or varCode.
func (t *translator) enclosing(n ast.Node) *ast.FuncDecl {
	decl := t.varCode()
	t.eachFunc(func(fd *ast.FuncDecl, _ *types.Func) {
		if fd.Pos() <= n.Pos() && n.End() <= fd.End() {
			decl = fd
		}
	})
	return decl
}

// errorShares tells if an error in the value of e can hold memory that other code has: a
// slice in E{b}, or the pointer &E{n} of a variable (issue #1439).
func (b *bodyFlow) errorShares(e ast.Expr) bool {
	t := b.t
	e = ast.Unparen(e)
	ty := t.typeOf(e)
	if isNil(t.info, e) {
		return false
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND {
			return b.errorShares(lit)
		}
	case *ast.CompositeLit:
		return slices.ContainsFunc(x.Elts, func(el ast.Expr) bool {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			return b.errorShares(el)
		})
	case *ast.CallExpr:
		if t.info.Types[x.Fun].IsType() {
			return (sharesMemory(ty) || errorIn(ty)) && b.errorShares(x.Args[0]) // string(b) is new
		}
		if isPkgFunc(t.info, x, "errors", "New") {
			return false
		}
		if isPkgFunc(t.info, x, "fmt", "Errorf") || isPkgFunc(t.info, x, "errors", "Join") {
			return x.Ellipsis.IsValid() && t.sharingErrors() || slices.ContainsFunc(x.Args, func(a ast.Expr) bool {
				return (types.IsInterface(t.typeOf(a)) || t.isErrorType(t.typeOf(a))) && b.errorShares(a)
			})
		}
	}
	if tup, ok := ty.(*types.Tuple); ok {
		return errorIn(tup) && t.sharingErrors()
	}
	if !types.IsInterface(ty) && !errorIn(ty) {
		return sharesMemory(ty) && !b.detached(e)
	}
	return t.sharingErrors() // an error that go2lean does not know
}

// errorIn tells if a value of type ty is or has an error.
func errorIn(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isError(ty) })
	return found
}

// sharingErrors tells if the program can have an error that shares memory: with a slice or
// the like in it, or a pointer to a struct with a field.
func (t *translator) sharingErrors() bool {
	return t.errorsMade() || slices.ContainsFunc(t.methodTypes(), func(m methodType) bool {
		p, ok := m.ty.(*types.Pointer)
		if !ok || !m.implements(errorIface()) {
			return false
		}
		st, ok := p.Elem().Underlying().(*types.Struct)
		return ok && st.NumFields() > 0
	})
}

// detached tells if no other code has the memory of e after an assignment of e. The type of a
// variable that changes has no memory in memory (stateTypeWhy), so only the slices and maps
// of e itself count.
func (b *bodyFlow) detached(e ast.Expr) bool {
	t := b.t
	e = ast.Unparen(e)
	if isNil(t.info, e) || !sharesMemory(t.typeOf(e)) {
		return true
	}
	switch x := e.(type) {
	case *ast.SliceExpr:
		return !t.slicesArray(x) && b.detached(x.X)
	case *ast.CompositeLit:
		return !slices.ContainsFunc(x.Elts, func(el ast.Expr) bool {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				el = kv.Value
			}
			return !b.detached(el)
		})
	case *ast.CallExpr:
		switch {
		case t.info.Types[x.Fun].IsType(), isBuiltinCall(t.info, x, "append"):
			return b.detached(x.Args[0])
		case isBuiltinCall(t.info, x, "make"):
			return true
		}
		return b.newCall(x)
	case *ast.Ident:
		v, ok := t.info.Uses[x].(*types.Var)
		if !ok || isGlobalVar(v) || b.results[v] || b.litResults[v] || !b.isFresh(v) {
			return false
		}
		return !slices.ContainsFunc(b.uses[v], func(id *ast.Ident) bool {
			return id != x && b.memory(id, flowState{})&^(usedWrite|usedAppend) != 0
		})
	}
	return false
}

// newCall tells if e is a call that gives new memory each time.
func (b *bodyFlow) newCall(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	i := b.t.info
	return ok && (isPkgFunc(i, c, "slices", "Clone") || isPkgFunc(i, c, "bytes", "Clone") || isPkgFunc(i, c, "maps", "Clone") || b.fromLibrary(c))
}

// slicesArray tells if x is a slice of an array, which is the memory of the array itself.
func (t *translator) slicesArray(x *ast.SliceExpr) bool {
	return slices.ContainsFunc(termsOf(t.typeOf(x.X)), func(ty types.Type) bool {
		switch ty.Underlying().(type) {
		case *types.Array, *types.Pointer:
			return true
		}
		return false
	})
}

// fromLibrary tells if e is a call of the standard library that gives only new memory.
// flag.Args gives each caller the same slice.
func (b *bodyFlow) fromLibrary(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return false
	}
	fn := b.t.callee(c)
	return fn != nil && b.t.isStd(fn) && fn.Pkg().Path() != "flag" && b.newValue(c, nil)
}
