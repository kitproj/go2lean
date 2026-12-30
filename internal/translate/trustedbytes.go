package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// findTextBytes finds each function of the package that can give the bytes of a string, which
// unsafe.StringData made, in a result (textBytes), and each place that has such bytes and can
// write them, or loses them to code that can (textWrites).
func (t *translator) findTextBytes() {
	t.textWrites = map[ast.Expr]bool{}
	t.textBytes = map[*types.Func]bool{}
	gives := func(fn *types.Func) bool {
		fn = fn.Origin()
		if fn.Pkg() == t.pkg {
			return t.textBytes[fn]
		}
		return fn.Pkg() != nil && t.isDep(fn.Pkg()) && t.depFactsOf(fn.Pkg()).textBytes[funcKey(fn)]
	}
	// called tells if a use of fn can give the bytes: fn can be a method of an interface.
	called := func(fn *types.Func) bool {
		if recv := fn.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
			return slices.ContainsFunc(t.namedMethods(fn.Name()), gives)
		}
		return gives(fn)
	}
	data := func(id *ast.Ident) bool {
		b, ok := t.info.Uses[id].(*types.Builtin)
		return ok && b.Name() == "StringData"
	}
	for changed := true; changed; {
		changed = false
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			if fd.Body == nil {
				return
			}
			var b *bodyFlow
			calls := map[*ast.Ident]bool{}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.CallExpr:
					id := identOf(n.Fun)
					if f := t.callee(n); id == nil || !data(id) && (f == nil || !called(f)) {
						return true
					}
					calls[id] = true
					if b == nil {
						b = t.newBodyFlow(fd)
					}
					// memory gives usedLost for unsafe.Slice(p, n), since the slice can be longer
					// than what p points to. Here the slice itself is what matters.
					var e ast.Expr = n
					if up, ok := b.parent[n].(*ast.CallExpr); ok && t.isUnsafeCall(up, "Slice") && up.Args[0] == e {
						e = up
					}
					use := b.memory(e, flowState{shared: true, other: true})
					if use&(usedLost|usedLater|usedAway|usedAppend|usedCalls|usedDynamic|usedGiven) != 0 {
						t.textWrites[n] = true
					}
					if use&(usedResult|usedHidden|usedRetyped) != 0 && !t.textBytes[fn] {
						t.textBytes[fn], changed = true, true
					}
				case *ast.Ident:
					if f, ok := t.info.Uses[n].(*types.Func); !calls[n] && (data(n) || ok && called(f)) {
						t.textWrites[n] = true // a function value: go2lean does not follow what it gives
					}
				}
				return true
			})
		})
	}
	if fd := t.varCode(); fd != nil {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if f, isFunc := t.info.Uses[id].(*types.Func); data(id) || isFunc && called(f) {
					t.textWrites[id] = true
				}
			}
			return true
		})
	}
}
