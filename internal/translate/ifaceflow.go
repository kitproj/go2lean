package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Values of an interface that the model has no case for (issue #1768).
//
// The model of an interface of the package is a sum of the struct types of the package that
// implement it with value receivers (iface.go). Code that go2lean translates cannot put
// another value in it: the conversion is an error. But code that is left out can, and it can
// give the value to a function with a contract, which is proved only for the cases:
//
//	type L []int
//
//	func (l L) Do() int { return 2 }
//
//	func T() int { // left out
//		...
//		return F(L{1}) // F has a contract for each value of the interface
//	}
//
// So the interface is an error if code that is left out converts to it
//   - a value of a type with no case: a pointer, a type that is not a struct, a generic
//     struct, a type of another package; or
//   - a value of which only an interface type is known, or a type parameter: x.(D), for an
//     x of type any. An interface of the package is known, if it is no error itself.
//
// A conversion whose value nothing gets, as in var _ D = (*L)(nil), is none.
//
// Another package can give the interface a value of its own type too. That is no error, and
// docs/trust.md says so: a contract covers the values that the package of the interface makes.

// noCase finds a conversion to the interface it in code that is left out of the model, or in
// a //lean:trusted function, that can give a value with no case. It gives nil if there is none.
func (t *translator) noCase(it *types.TypeName) *ifaceConv {
	if t.ifaceConvs == nil {
		t.ifaceConvs = map[*types.TypeName][]ifaceConv{}
		t.findIfaceConvs()
	}
	seen := map[*types.TypeName]bool{}
	var find func(it *types.TypeName) *ifaceConv
	find = func(it *types.TypeName) *ifaceConv {
		if seen[it] {
			return nil
		}
		seen[it] = true
		for i, c := range t.ifaceConvs[it] {
			if !types.IsInterface(c.from) {
				if !t.isCase(c.from, it) {
					return &t.ifaceConvs[it][i]
				}
				continue
			}
			from := ifaceName(c.from)
			if from == nil || !t.closedName(from) || find(from) != nil {
				return &t.ifaceConvs[it][i]
			}
		}
		return nil
	}
	return find(it)
}

// An ifaceConv is a conversion of a value of type from to an interface.
type ifaceConv struct {
	from types.Type
	at   ast.Node
}

// rejectNoCase reports the conversion c to the interface it at a node.
func (t *translator) rejectNoCase(at ast.Node, it *types.TypeName, c *ifaceConv) {
	t.unsupportedFix(at, "an interface that code left out of the model gives a value that has no case",
		"the interface "+it.Name()+": code that is left out of the model makes a value of it from a "+typeString(c.from, t.qualifier)+", at "+t.filePos(c.at.Pos())+", and the model has a case only for the struct types of the package that implement it with value receivers (issue #1768)",
		"Give the interface only such structs, or make the code translate, or use a struct with function fields.")
}

// ifaceName gives the name of a declared interface type, or nil.
func ifaceName(ty types.Type) *types.TypeName {
	n, ok := types.Unalias(ty).(*types.Named)
	if !ok || !types.IsInterface(n) {
		return nil
	}
	return n.Origin().Obj()
}

// closedName tells if it is an interface of the package, whose model is a sum type.
func (t *translator) closedName(it *types.TypeName) bool {
	return it.Pkg() != nil && it.Pkg() == t.pkg
}

// isCase tells if the model of the interface it has a case for the values of type ty: see
// implsOf.
func (t *translator) isCase(ty types.Type, it *types.TypeName) bool {
	n, ok := types.Unalias(ty).(*types.Named)
	if !ok || n.Obj().Pkg() != it.Pkg() || n.Origin().TypeParams().Len() > 0 || n.Obj().Parent() != it.Pkg().Scope() {
		return false
	}
	_, isStruct := n.Underlying().(*types.Struct)
	return isStruct
}

// findIfaceConvs fills ifaceConvs from the code that is not in the model: a declaration that
// nothing with a contract uses can be left out, and the body of a //lean:trusted function is.
//
// A trusted function cannot give or keep a value of the interface (trustediface.go, issue #892), so
// its conversions count only for the interfaces that a function takes that it uses.
func (t *translator) findIfaceConvs() {
	for _, f := range t.files {
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				if d.Body == nil {
					continue
				}
				sig, _ := t.info.Defs[d.Name].Type().(*types.Signature)
				if docHas(d.Doc, "//lean:trusted") {
					taken := t.ifacesTaken(d.Body)
					t.convsIn(d.Body, sig, func(it *types.TypeName) bool { return taken[it] })
				} else if t.scope.skippable(t.info.Defs[d.Name]) {
					t.convsIn(d.Body, sig, nil)
				}
			case *ast.GenDecl:
				for _, s := range d.Specs {
					if vs, ok := s.(*ast.ValueSpec); ok && d.Tok == token.VAR && t.scope.skippable(t.info.Defs[vs.Names[0]]) {
						t.convsIn(vs, nil, nil)
					}
				}
			}
		}
	}
}

// ifacesTaken gives the interfaces of the package in the parameters of the functions that n
// uses, but not of the other trusted functions.
func (t *translator) ifacesTaken(n ast.Node) map[*types.TypeName]bool {
	trusted := map[*types.Func]bool{}
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) { trusted[fn] = docHas(fd.Doc, "//lean:trusted") })
	taken := map[*types.TypeName]bool{}
	ast.Inspect(n, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		fn, ok := t.info.Uses[id].(*types.Func)
		if !ok || fn.Pkg() != t.pkg {
			return true
		}
		sig := fn.Type().(*types.Signature)
		if trusted[fn.Origin()] || sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
			return true // x.Do() runs the method that x has
		}
		for _, p := range allParams(sig) {
			walkFlow(p.Type(), false, func(ty types.Type, _ bool) bool {
				if it := ifaceName(ty); it != nil {
					taken[it] = true
				}
				return false
			})
		}
		return true
	})
	return taken
}

// convsIn adds the conversions to an interface of the package in n, which is in the body of a
// function with the signature sig. If only is not nil, it adds those to the interfaces of only.
func (t *translator) convsIn(n ast.Node, sig *types.Signature, only func(*types.TypeName) bool) {
	add := func(from, to types.Type, at ast.Node) {
		it := (*types.TypeName)(nil)
		if to != nil {
			it = ifaceName(to)
		}
		if it == nil || from == nil || !t.closedName(it) || only != nil && !only(it) || types.Identical(from, to) {
			return
		}
		if b, ok := from.(*types.Basic); ok && b.Kind() == types.UntypedNil {
			return
		}
		t.ifaceConvs[it] = append(t.ifaceConvs[it], ifaceConv{types.Default(from), at})
	}
	// give adds the conversions of the values es to the types of the places.
	give := func(es []ast.Expr, n int, to func(i int) types.Type) {
		if len(es) == 1 && n != 1 {
			if tup, ok := t.info.Types[es[0]].Type.(*types.Tuple); ok {
				for i := range tup.Len() {
					add(tup.At(i).Type(), to(i), es[0])
				}
				return
			}
		}
		for i, e := range es {
			add(t.info.Types[e].Type, to(i), e)
		}
	}
	blank := map[ast.Expr]bool{} // assertions whose value nothing gets
	place := func(l ast.Expr) types.Type {
		if id, ok := ast.Unparen(l).(*ast.Ident); ok {
			if id.Name == "_" {
				return nil
			}
			if o := t.info.ObjectOf(id); o != nil {
				return o.Type()
			}
		}
		return t.info.Types[l].Type
	}
	ast.Inspect(n, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			s, _ := t.info.Types[n].Type.Underlying().(*types.Signature)
			t.convsIn(n.Body, s, only)
			return false
		case *ast.ReturnStmt:
			if sig != nil {
				give(n.Results, sig.Results().Len(), func(i int) types.Type { return sig.Results().At(i).Type() })
			}
		case *ast.ValueSpec:
			if len(n.Values) == 1 && n.Names[0].Name == "_" {
				blank[ast.Unparen(n.Values[0])] = true
			}
			give(n.Values, len(n.Names), func(i int) types.Type { return place(n.Names[i]) })
		case *ast.AssignStmt:
			if n.Tok != token.ASSIGN && n.Tok != token.DEFINE {
				return true
			}
			if len(n.Rhs) == 1 && len(n.Lhs) > 0 {
				if id, ok := ast.Unparen(n.Lhs[0]).(*ast.Ident); ok && id.Name == "_" {
					blank[ast.Unparen(n.Rhs[0])] = true
				}
			}
			give(n.Rhs, len(n.Lhs), func(i int) types.Type { return place(n.Lhs[i]) })
		case *ast.RangeStmt:
			if n.Tok != token.ASSIGN {
				return true
			}
			k, v := rangeTypes(t.typeOf(n.X))
			if n.Key != nil {
				add(k, place(n.Key), n.Key)
			}
			if n.Value != nil {
				add(v, place(n.Value), n.Value)
			}
		case *ast.SendStmt:
			for _, ty := range termsOf(t.typeOf(n.Chan)) {
				if c, ok := ty.Underlying().(*types.Chan); ok {
					add(t.info.Types[n.Value].Type, c.Elem(), n.Value)
				}
			}
		case *ast.IndexExpr:
			if m, ok := t.typeOfAny(n.X).(*types.Map); ok {
				add(t.info.Types[n.Index].Type, m.Key(), n.Index)
			}
		case *ast.CompositeLit:
			t.literalConvs(n, add)
		case *ast.TypeAssertExpr:
			if n.Type != nil && !blank[n] {
				add(t.info.Types[n.X].Type, t.info.Types[n.Type].Type, n)
			}
		case *ast.TypeSwitchStmt:
			as, ok := n.Assign.(*ast.AssignStmt)
			if !ok {
				return true
			}
			x := as.Rhs[0].(*ast.TypeAssertExpr).X
			for _, c := range n.Body.List {
				if c := c.(*ast.CaseClause); len(c.List) == 1 {
					add(t.info.Types[x].Type, t.info.Types[c.List[0]].Type, c.List[0])
				}
			}
		case *ast.CallExpr:
			tv := t.info.Types[n.Fun]
			if tv.IsType() {
				if len(n.Args) == 1 && !blank[n] {
					add(t.info.Types[n.Args[0]].Type, tv.Type, n)
				}
				return true
			}
			// A builtin has the signature of the call: append(ds, L{1}).
			s, ok := types.Type(nil), false
			if tv.Type != nil {
				for _, ty := range termsOf(tv.Type) {
					s, ok = ty.Underlying(), true
				}
			}
			fs, isSig := s.(*types.Signature)
			if !ok || !isSig {
				return true
			}
			ps := fs.Params()
			give(n.Args, ps.Len(), func(i int) types.Type {
				if fs.Variadic() && i >= ps.Len()-1 {
					last := ps.At(ps.Len() - 1).Type()
					if sl, ok := last.Underlying().(*types.Slice); ok && !n.Ellipsis.IsValid() {
						return sl.Elem()
					}
					return last
				}
				if i >= ps.Len() {
					return nil
				}
				return ps.At(i).Type()
			})
		}
		return true
	})
}

// typeOfAny is the underlying type of an expression, or nil.
func (t *translator) typeOfAny(e ast.Expr) types.Type {
	if ty := t.info.Types[e].Type; ty != nil {
		return ty.Underlying()
	}
	return nil
}

// literalConvs calls add for each value in a composite literal.
func (t *translator) literalConvs(c *ast.CompositeLit, add func(from, to types.Type, at ast.Node)) {
	ty := t.typeOfAny(c)
	if p, ok := ty.(*types.Pointer); ok {
		ty = p.Elem().Underlying() // &T{} written as {} in a slice of *T
	}
	for i, e := range c.Elts {
		kv, hasKey := e.(*ast.KeyValueExpr)
		if hasKey {
			e = kv.Value
		}
		var to types.Type
		switch u := ty.(type) {
		case *types.Struct:
			if hasKey {
				if id, ok := kv.Key.(*ast.Ident); ok {
					if v, ok := t.info.Uses[id].(*types.Var); ok {
						to = v.Type()
					}
				}
			} else if i < u.NumFields() {
				to = u.Field(i).Type()
			}
		case *types.Slice:
			to = u.Elem()
		case *types.Array:
			to = u.Elem()
		case *types.Map:
			to = u.Elem()
			if hasKey {
				add(t.info.Types[kv.Key].Type, u.Key(), kv.Key)
			}
		}
		add(t.info.Types[e].Type, to, e)
	}
}

// rangeTypes gives the types of the key and the value of a range over a value of type ty.
func rangeTypes(ty types.Type) (k, v types.Type) {
	switch u := ty.Underlying().(type) {
	case *types.Slice:
		return types.Typ[types.Int], u.Elem()
	case *types.Array:
		return types.Typ[types.Int], u.Elem()
	case *types.Pointer:
		if a, ok := u.Elem().Underlying().(*types.Array); ok {
			return types.Typ[types.Int], a.Elem()
		}
	case *types.Map:
		return u.Key(), u.Elem()
	case *types.Chan:
		return u.Elem(), nil
	case *types.Signature:
		if u.Params().Len() == 1 {
			if y, ok := u.Params().At(0).Type().Underlying().(*types.Signature); ok {
				if y.Params().Len() > 0 {
					k = y.Params().At(0).Type()
				}
				if y.Params().Len() > 1 {
					v = y.Params().At(1).Type()
				}
			}
		}
	}
	return k, v
}
