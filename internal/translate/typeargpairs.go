package translate

import (
	"go/ast"
	"go/types"
)

// typeArgPair is a type argument ty for the type parameter tp, at a place in the code.
type typeArgPair struct {
	tp *types.TypeParam
	ty types.Type
	at ast.Node
}

// typeArgPairs gives the type arguments in the code of the package, also in code that is left
// out of the model: of the functions, and of the types, also where no name in the code has
// the instance, as for the result of newSet[float64]().
func (t *translator) typeArgPairs() []typeArgPair {
	var pairs []typeArgPair
	add := func(tps *types.TypeParamList, args *types.TypeList, at ast.Node) {
		for i := range min(tps.Len(), args.Len()) {
			pairs = append(pairs, typeArgPair{tps.At(i), args.At(i), at})
		}
	}
	seen, met := map[types.Type]bool{}, map[types.Type]bool{}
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
	return pairs
}
