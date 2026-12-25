package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// checkHeapInout rejects a call that writes a place by its address (set(&p.n),
// p.c.hit()) where the called function also reaches the place in another way, or
// writes what the place is found with (issue #1086). The model gives the function
// the value of the place, and writes the new value to the place after the call. So
// the function would not see its own write in a read of q.n, where q is the same
// node as p, a write of q.n would be lost, and the new value of p.xs[g] would go to
// another element if the function writes g.
//
// go2lean compares types and fields, not nodes, as checkHeapOrder does.
func (t *translator) checkHeapInout(fd *ast.FuncDecl) {
	if fd.Body == nil || len(t.heapEff) == 0 {
		return
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		fn := t.calledFunc(c)
		if fn == nil || fn.Pkg() != t.pkg {
			return true // it has no pointer to a node of this package
		}
		for _, a := range t.inoutArgs(c) {
			t.checkHeapPlace(c, fn.Origin(), a)
		}
		return true
	})
}

// checkHeapPlace is checkHeapInout for the argument a of the call c of fn.
func (t *translator) checkHeapPlace(c *ast.CallExpr, fn *types.Func, a ast.Expr) {
	place := withoutAddr(a)
	reject := func(what string) {
		t.unsupportedFix(a, "the address of a place in a call of a function that reaches the place in another way",
			fmt.Sprintf("the address of %s in a call of %s, which %s: the model gives the function a copy of the place, and writes it back after the call", types.ExprString(place), fn.Name(), what),
			"Let the function reach the place in one way only: through the address, or through the node. If the path to the place reads what the function writes, give the index or the pointer to a variable first.")
	}
	uses := t.heapUsesOf(fn)
	for _, h := range t.heapFieldsIn(place) {
		for u := range uses {
			if u.overlaps(h) {
				reject("reads or writes " + h.String() + " of a node")
				return
			}
		}
	}
	if eff := t.heapEff[fn]; eff != nil {
		var v types.Object
		ast.Inspect(place, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && v == nil {
				if o := t.stateIdent(id); o != nil && eff.vars[o] {
					v = o
				}
			}
			return true
		})
		if v != nil {
			reject("writes " + v.Name())
			return
		}
	}
	// b(&p.n, &q.n), where p and q can be one node.
	tn, f := t.heapWriteTarget(place)
	if tn == nil {
		return
	}
	args := c.Args
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && fn.Type().(*types.Signature).Recv() != nil {
		args = append([]ast.Expr{sel.X}, args...)
	}
	params := allParams(fn.Type().(*types.Signature))
	for i, o := range args {
		if o == a || !mayShare(params[min(i, len(params)-1)].Type()) {
			continue // the call copies a value
		}
		if on, of := t.heapWriteTarget(withoutAddr(o)); (heapField{on, of}).overlaps(heapField{tn, f}) {
			reject("gets the address of " + types.ExprString(withoutAddr(o)) + " too")
			return
		}
	}
}

func withoutAddr(e ast.Expr) ast.Expr {
	e = ast.Unparen(e)
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND {
		return ast.Unparen(u.X)
	}
	return e
}

// heapField is a field of a //lean:heap type, or "*" for the whole node.
type heapField struct {
	of   *types.TypeName
	name string
}

func (h heapField) overlaps(o heapField) bool {
	return h.of == o.of && (h.name == o.name || h.name == "*" || o.name == "*")
}

func (h heapField) String() string {
	if h.name == "*" {
		return "a field"
	}
	return "the field " + h.name
}

// heapFieldsIn gives the fields of nodes that n names: p.f, and "*" for *p.
func (t *translator) heapFieldsIn(n ast.Node) []heapField {
	var out []heapField
	ast.Inspect(n, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.SelectorExpr:
			if tn := heapPtrElem(t.typeOf(x.X)); tn != nil {
				out = append(out, heapField{tn.Obj(), x.Sel.Name})
			}
		case *ast.StarExpr:
			if tn := heapPtrElem(t.typeOf(x.X)); tn != nil {
				out = append(out, heapField{tn.Obj(), "*"})
			}
		}
		return true
	})
	return out
}

// heapUsesOf gives the fields of nodes that fn and the functions of the package
// that it names read or write. An interface and a function value cannot have the
// code of a function that uses the heap (checkHeapUses). A //lean:trusted function
// can give a node to the library, so it uses each node that its parameters reach.
func (t *translator) heapUsesOf(fn *types.Func) map[heapField]bool {
	if u := t.heapUses[fn]; u != nil {
		return u
	}
	out := map[heapField]bool{}
	seen := map[*types.Func]bool{}
	var visit func(fn *types.Func)
	visit = func(fn *types.Func) {
		fd := t.declOf(fn)
		if seen[fn] || fd == nil || fd.Body == nil {
			return
		}
		seen[fn] = true
		if docHas(fd.Doc, "//lean:trusted") {
			for _, p := range allParams(fn.Type().(*types.Signature)) {
				for _, tn := range heapReach(p.Type(), map[types.Type]bool{}) {
					out[heapField{tn, "*"}] = true
				}
			}
		}
		for _, h := range t.heapFieldsIn(fd.Body) {
			out[h] = true
		}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if f, ok := t.info.Uses[id].(*types.Func); ok && f.Pkg() == t.pkg {
					visit(f.Origin())
				}
			}
			return true
		})
	}
	visit(fn)
	if t.heapUses == nil {
		t.heapUses = map[*types.Func]map[heapField]bool{}
	}
	t.heapUses[fn] = out
	return out
}
