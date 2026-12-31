package translate

import (
	"go/ast"
	"go/types"
)

// checkNodeConversions rejects a marked type if code of the package converts a pointer to
// another type with the same fields to a pointer to it (#1730):
//
//	func F() int {
//		p := &a{}
//		return f(p, (*b)(p))
//	}
//
// The model has a store for each marked type, so for f a *a and a *b are never one node. The
// translation has an error for the conversion, but F can be left out of the model, and it
// calls f all the same. So the error is at the type b, which each proof about its nodes needs.
//
// The first type need not be marked: (*b)((*plain)(p)). That is no error if b is the only
// marked type with these fields, since each node with them is then in the store of b:
//
//	type FreeList FreeListG[Item] // google/btree
//
// A pointer to a plain type is a value in the model. A caller that is left out must not give a
// function two names for one value, and a node and a plain pointer to it are two such names.
func (t *translator) checkNodeConversions() {
	if len(t.markedTypes()) == 0 {
		return // a marked type of another package is a value here
	}
	specs := map[types.Object]*ast.TypeSpec{}
	for _, file := range t.files {
		for _, d := range file.Decls {
			if g, ok := d.(*ast.GenDecl); ok {
				for _, s := range g.Specs {
					if s, ok := s.(*ast.TypeSpec); ok {
						specs[t.info.Defs[s.Name]] = s
					}
				}
			}
		}
	}
	for _, file := range t.files {
		ast.Inspect(file, func(n ast.Node) bool {
			c, ok := n.(*ast.CallExpr)
			if !ok || len(c.Args) != 1 || !t.info.Types[ast.Unparen(c.Fun)].IsType() {
				return true
			}
			tn := t.madeNode(t.typeOf(c.Args[0]), t.typeOf(c))
			s := specs[tn]
			if tn == nil || s == nil {
				return true
			}
			delete(specs, tn) // one error for each type
			what := "a conversion of a pointer to a pointer to the //lean:heap type " + tn.Name()
			t.unsupportedFix(s, what,
				what+", at "+t.filePos(c.Pos())+" (also in code that is left out of the model): the pointer has another type with the same fields, so the node has two names, and the model has two values (issue #1730)",
				"Use one type for the node, or copy it.")
			return true
		})
	}
}

// madeNode gives the marked type b of a conversion to a *b from a pointer to another type, if
// the pointer can be one to a node of another store, or nil. A type parameter has the pointers
// of its constraint.
func (t *translator) madeNode(from, to types.Type) *types.TypeName {
	for _, b := range pointedTo(to) {
		n := heapNamed(b)
		if n == nil {
			continue
		}
		for _, a := range pointedTo(from) {
			if !types.Identical(a, b) && t.otherStore(n) {
				return n.Origin().Obj()
			}
		}
	}
	return nil
}

// otherStore tells if a marked type other than n, or another instance of n, can have the
// fields of n.
func (t *translator) otherStore(n *types.Named) bool {
	for _, tn := range t.markedTypes() {
		o := tn.Type().(*types.Named)
		switch {
		case o.Obj() != n.Origin().Obj():
			if generic := o.TypeParams().Len() > 0 || n.TypeArgs().Len() > 0; generic && sameNames(o.Underlying(), n.Underlying()) ||
				types.IdenticalIgnoreTags(o.Underlying(), n.Underlying()) {
				return true
			}
		case o.TypeParams().Len() > 0:
			// Two instances differ in a field that has the type parameter.
			for p := range o.TypeParams().TypeParams() {
				used := false
				typesIn(o.Underlying(), func(ty types.Type) { used = used || types.Unalias(ty) == types.Type(p) })
				if !used {
					return true
				}
			}
		}
	}
	return false
}

// sameNames tells if two structs have fields with the same names, as an instance of each that
// has the same fields does.
func sameNames(a, b types.Type) bool {
	x, ok1 := a.(*types.Struct)
	y, ok2 := b.(*types.Struct)
	if !ok1 || !ok2 {
		return true // not known
	}
	if x.NumFields() != y.NumFields() {
		return false
	}
	for i := range x.NumFields() {
		if x.Field(i).Name() != y.Field(i).Name() {
			return false
		}
	}
	return true
}

// pointedTo gives the types that a pointer of type ty can point to.
func pointedTo(ty types.Type) (out []types.Type) {
	if ty == nil {
		return nil
	}
	for _, ty := range termsOf(ty) {
		if p, ok := ty.Underlying().(*types.Pointer); ok {
			out = append(out, p.Elem())
		}
	}
	return out
}
