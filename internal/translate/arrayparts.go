package translate

import (
	"fmt"
	"go/ast"
	"go/types"
)

// A part of an array, table[4:], is a slice with the memory of the array, and the model copies the
// elements. For an array in a package-level variable that changes or in a //lean:heap node, other
// code can write the array while something has the part (issue #1977):
//
//	b := table[4:]
//	set()       // table[4] = 7
//	return b[0] // 7 in Go, and the old value in the model
//
// A part that only an index, len, a range, a conversion to a string or a built-in function that copies
// uses is fine, and so is an argument of a call that does not write the array and does not keep the
// part. A part with a name is fine in a function that does not write the array.

// notInPart are the uses of a part that go2lean cannot follow to the end of the function.
const notInPart = usedResult | usedHidden | usedKeep | usedLater | usedAway | opaqueWrite | opaqueResult

// checkArrayParts rejects a part of an array of the state that can be read after a write of the array.
func (t *translator) checkArrayParts(fd *ast.FuncDecl) {
	var b *bodyFlow
	var all *heapEffect
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if _, ok := n.(*ast.FuncLit); ok {
			return false // checkHeapUses rejects the state in it
		}
		e, ok := n.(*ast.SliceExpr)
		if !ok {
			return true
		}
		if _, ok := t.typeOf(e.X).Underlying().(*types.Array); !ok {
			return true
		}
		v := t.stateRoot(e.X)
		node, field := t.heapWriteTarget(e.X)
		if v == nil && node == nil {
			return true
		}
		if b == nil {
			b = t.newBodyFlow(fd)
		}
		at, call := b.partUse(e)
		if at == nil {
			return true
		}
		writes := func(eff *heapEffect) bool {
			return eff.open || v != nil && eff.vars[v] || node != nil && (eff.writes[node][field] || eff.writes[node]["*"] || field == "*" && len(eff.writes[node]) > 0)
		}
		name := types.ExprString(e)
		if call != nil {
			eff := t.heapEffectOf(call)
			if fn := t.callee(call); fn != nil && fn.FullName() == "(io.Writer).Write" {
				// The writer of a caller can write the state, but the model does not say what bytes it gets.
				eff = newHeapEffect()
				eff.add(t.heapEffectOf(call.Fun))
				eff.add(t.heapEffectOf(call.Args[0]))
			}
			if writes(eff) {
				t.arrayPart(e, name+" in a call that writes the array")
			}
			return true
		}
		if all == nil {
			all = t.heapEffectOf(fd.Body)
		}
		if use := b.memory(e, flowState{}); use&notInPart != 0 {
			t.arrayPart(e, name+", which can be read after this function returns")
		} else if writes(all) {
			t.arrayPart(e, name+" with a name or in another value, in a function that writes the array")
		}
		return true
	})
}

func (t *translator) arrayPart(e ast.Expr, what string) {
	t.unsupportedFix(e, "a part of an array of a package-level variable or a //lean:heap node that a write can change",
		fmt.Sprintf("a part of an array of a package-level variable or a //lean:heap node, %s: in Go the part has the memory of the array, and the model has a copy (issue #1977)", what),
		"Use the array and an index, or copy the part: append([]T(nil), a[i:j]...).")
}

// partUse gives the last expression around the part e that has its memory, or nil if only code that reads
// the part at once has it. If that is an argument of a call that keeps it nowhere, call is that call.
func (b *bodyFlow) partUse(e ast.Expr) (at ast.Expr, call *ast.CallExpr) {
	t := b.t
	for {
		switch p := b.outer(e).(type) {
		case *ast.SliceExpr:
			e = p
			continue
		case *ast.IndexExpr:
			if !mayShare(t.typeOf(p)) {
				return nil, nil
			}
		case *ast.RangeStmt:
			if ast.Unparen(p.X) == e {
				return nil, nil // checkStateUses and checkNodeRanges
			}
		case *ast.BinaryExpr:
			return nil, nil // == nil
		case *ast.CallExpr:
			arg := e
			for _, a := range p.Args {
				if ast.Unparen(a) == e {
					arg = a
				}
			}
			if t.info.Types[p.Fun].IsType() {
				if !mayShare(t.typeOf(p)) {
					return nil, nil
				}
				e = p
				continue
			}
			use, result := b.arg(p, arg, flowState{}, func(*types.Var, flowState) {})
			if b.partOnlyIn(p, use, result) {
				return e, p
			}
		case *ast.SelectorExpr: // R(table[4:]).sum()
			c, ok := b.outer(p).(*ast.CallExpr)
			if sel := t.info.Selections[p]; ok && ast.Unparen(c.Fun) == p && sel != nil && sel.Kind() == types.MethodVal {
				use, result := b.callUse(c, e, 0, flowState{}, func(*types.Var, flowState) {})
				if b.partOnlyIn(c, use, result) {
					return e, c
				}
			}
		}
		return e, nil
	}
}

// partOnlyIn tells if nothing has a part after the call c, which uses it so.
func (b *bodyFlow) partOnlyIn(c *ast.CallExpr, use, result memUse) bool {
	switch b.outer(c).(type) {
	case *ast.GoStmt, *ast.DeferStmt:
		return false
	}
	return use&(notInPart|usedHeld) == 0 && result == 0
}
