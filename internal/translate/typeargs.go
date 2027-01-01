package translate

import (
	"go/ast"
	"go/types"
)

// Type arguments whose == is not the equality of the model (issue #1778).
//
// The model of a generic function has DecidableEq for a type parameter with the constraint
// comparable or cmp.Ordered: == never panics, and a == a. That is false in Go for
//   - a float, or a struct or an array with one: NaN != NaN, and NaN has no order;
//   - an interface, or a struct or an array with one: == panics if it has a slice, and it can
//     have a float.
//
// A call with such a type argument is an error, but the function that makes it can be left out
// of the model, and the contract is for each type argument. So the generic function or type is
// the error if code of its package gives it such a type, also through another generic function:
//
//	//lean:ensures r
//	func Refl[T comparable](a T) (r bool) { return a == a }
//
//	func U(x float64) bool { return Refl(x) } // left out
//
// The type argument can be a type parameter of another package, which docs/trust.md is about.

// unequalArg is a type argument whose == is not an equality.
type unequalArg struct {
	ty types.Type
	at ast.Node
}

// unequalArgOf gives a type argument for tp in the code of the package whose == is not an
// equality, or nil.
func (t *translator) unequalArgOf(tp *types.TypeParam) *unequalArg {
	if t.unequalArgs == nil {
		t.unequalArgs = map[*types.TypeParam]*unequalArg{}
		t.findUnequalArgs()
	}
	return t.unequalArgs[tp]
}

func (t *translator) findUnequalArgs() {
	type pair struct {
		tp *types.TypeParam
		ty types.Type
		at ast.Node
	}
	var pairs []pair
	add := func(tps *types.TypeParamList, args *types.TypeList, at ast.Node) {
		for i := range min(tps.Len(), args.Len()) {
			pairs = append(pairs, pair{tps.At(i), args.At(i), at})
		}
	}
	seen := map[types.Type]bool{}
	// A type can have an instance with no identifier for it: the result of another function.
	met := map[types.Type]bool{}
	typesOf := func(ty types.Type, at ast.Node) {
		if met[ty] {
			return
		}
		met[ty] = true
		typesIn(ty, func(ty types.Type) {
			if n, ok := types.Unalias(ty).(*types.Named); ok && n.TypeArgs().Len() > 0 && !seen[n] {
				seen[n] = true
				add(n.Origin().TypeParams(), n.TypeArgs(), at)
			}
		})
	}
	for _, f := range t.files {
		ast.Inspect(f, func(n ast.Node) bool {
			if e, ok := n.(ast.Expr); ok {
				if ty := t.info.Types[e].Type; ty != nil {
					typesOf(ty, e)
				}
			}
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			obj := t.info.Uses[id]
			if obj == nil {
				obj = t.info.Defs[id]
			}
			if obj != nil && obj.Type() != nil {
				typesOf(obj.Type(), id)
			}
			if fn, ok := obj.(*types.Func); ok {
				sig := fn.Origin().Type().(*types.Signature)
				add(sig.TypeParams(), t.info.Instances[id].TypeArgs, id)
			}
			return true
		})
	}
	// The type parameters of a method are not the ones of its type: K in func (b Box[K]).
	t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
		sig := fn.Type().(*types.Signature)
		if n := recvNamed(sig); n != nil {
			for i := range sig.RecvTypeParams().Len() {
				pairs = append(pairs, pair{sig.RecvTypeParams().At(i), n.Origin().TypeParams().At(i), fd.Name})
			}
		}
	})
	for changed := true; changed; {
		changed = false
		for _, p := range pairs {
			if t.unequalArgs[p.tp] != nil || p.tp == p.ty {
				continue
			}
			if ty := t.unequal(p.ty, map[types.Type]bool{}); ty != nil {
				t.unequalArgs[p.tp], changed = &unequalArg{ty, p.at}, true
			}
		}
	}
}

// unequal gives the float or the interface in a value of type ty that == compares, or nil. A
// type parameter has the one of its type arguments.
func (t *translator) unequal(ty types.Type, seen map[types.Type]bool) types.Type {
	ty = types.Unalias(ty)
	if seen[ty] {
		return nil
	}
	seen[ty] = true
	if tp, ok := ty.(*types.TypeParam); ok {
		if a := t.unequalArgs[tp]; a != nil {
			return a.ty
		}
		return nil
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		if u.Info()&(types.IsFloat|types.IsComplex) != 0 {
			return ty
		}
	case *types.Interface:
		return ty
	case *types.Array:
		return t.unequal(u.Elem(), seen)
	case *types.Struct:
		for f := range u.Fields() {
			if ty := t.unequal(f.Type(), seen); ty != nil {
				return ty
			}
		}
	}
	return nil
}
