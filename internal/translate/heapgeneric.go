package translate

import (
	"go/ast"
	"go/types"
	"strings"
)

// A generic type marked //lean:heap (issue #1566).
//
// The heap of a package with one has the type parameters too: Mem T has the store of node T.
// A function func F[T any] runs in HeapM (Mem T), and its contract holds for each T. That is
// right only if all the nodes that the function can reach are node[T] for its own T: Mem T has
// no store for a node[int], and none for a node[U]. So a function that uses the heap must have
// the type parameters of the marked types, in the same order, and each marked type and each
// function of the heap in it must be at exactly these (checkHeapInstances).
//
// The value of a T is in the heap, and it can hold memory: T can be []int. The code of the
// function cannot write that memory, as the only constraints are any, comparable, cmp.Ordered
// and a union of integer types, and none of them permits an index or a dereference.

// heapGeneric gives the generic marked type of the package whose type parameters Mem has, or
// nil: the first one in the order of the names.
func (t *translator) heapGeneric() *types.Named {
	if t.pkg == nil {
		return nil
	}
	for _, tn := range t.markedTypes() {
		if n, ok := tn.Type().(*types.Named); ok && n.TypeParams().Len() > 0 {
			return n
		}
	}
	return nil
}

// memArgs gives the arguments of Mem for type parameters with these names: " T", or "" if the
// package has no generic marked type.
func (t *translator) memArgs(tps *types.TypeParamList) string {
	g := t.heapGeneric()
	if g == nil || tps.Len() != g.TypeParams().Len() {
		return "" // checkHeapInstances gives the error
	}
	var b strings.Builder
	for tp := range tps.TypeParams() {
		b.WriteString(" " + typeParamName(tp))
	}
	return b.String()
}

// memIn is the Lean type of the heap in a function with the signature sig: Mem, or (Mem T).
func (t *translator) memIn(sig *types.Signature) string {
	if args := t.memArgs(sigTypeParams(sig)); args != "" {
		return "(" + t.memName() + args + ")"
	}
	return t.memName()
}

// sigTypeParams gives the type parameters of a function, or of the receiver of a method.
func sigTypeParams(sig *types.Signature) *types.TypeParamList {
	if sig.RecvTypeParams().Len() > 0 {
		return sig.RecvTypeParams()
	}
	return sig.TypeParams()
}

// sameConstraints tells if two lists of type parameters have the same length and the same
// constraints, in order.
func sameConstraints(a, b *types.TypeParamList) bool {
	if a.Len() != b.Len() {
		return false
	}
	for i := range a.Len() {
		if !types.Identical(a.At(i).Constraint(), b.At(i).Constraint()) {
			return false
		}
	}
	return true
}

// checkHeapParams checks the type parameters of the marked type s: all the marked types of a
// package with a generic one have the same.
func (t *translator) checkHeapParams(s *ast.TypeSpec, obj *types.TypeName) {
	g := t.heapGeneric()
	if g == nil {
		return
	}
	n := obj.Type().(*types.Named)
	if !sameConstraints(n.TypeParams(), g.TypeParams()) {
		t.heapNeeds(s, "the //lean:heap types "+g.Obj().Name()+" and "+obj.Name()+" with different type parameters (the heap of the package has the type parameters of all of them)")
	}
}

// checkHeapInstances checks a function that uses the heap of a package with a generic marked
// type: the function has the type parameters of the marked types, and it uses each marked type
// and each function of the heap at exactly these.
func (t *translator) checkHeapInstances(fd *ast.FuncDecl) {
	g := t.heapGeneric()
	fn := t.funcObj(fd)
	if g == nil || !t.heapFuncs[fn] {
		return
	}
	own := sigTypeParams(fn.Signature())
	name := g.Obj().Name()
	if !sameConstraints(own, g.TypeParams()) {
		t.heapNeeds(fd.Name, "a function that uses the heap and does not have the type parameters of the generic //lean:heap type "+name+", with the same constraints and in the same order")
		return
	}
	if docHas(fd.Doc, "//lean:trusted") {
		t.heapNeeds(fd.Name, "a //lean:trusted function that uses the heap of a package with the generic //lean:heap type "+name)
		return
	}
	if len(t.stateFields()) > 0 {
		// Each Mem T would have a variable of its own, and Go has one.
		t.heapNeeds(fd.Name, "the heap of a package with the generic //lean:heap type "+name+" and a package-level variable that a function changes")
		return
	}
	atOwn := func(args *types.TypeList) bool {
		if args.Len() != own.Len() {
			return false
		}
		for i := range args.Len() {
			if !types.Identical(args.At(i), own.At(i)) {
				return false
			}
		}
		return true
	}
	// other gives a marked type in ty that is not at the type parameters of the function.
	other := func(ty types.Type) (out types.Type) {
		if ty == nil {
			return nil
		}
		typesIn(ty, func(ty types.Type) {
			if n := heapNamed(ty); n != nil && !atOwn(n.TypeArgs()) {
				out = n
			}
		})
		return out
	}
	bad := false
	reject := func(at ast.Node, what string) {
		if !bad {
			bad = true
			t.heapNeeds(at, what+" at other type arguments than the type parameters of the function (its heap has only the nodes at these)")
		}
	}
	ast.Inspect(fd, func(n ast.Node) bool {
		if n == nil || bad {
			return false
		}
		if id, ok := n.(*ast.Ident); ok {
			if _, ok := t.info.ObjectOf(id).(*types.TypeName); ok {
				return true // node in node[T] is the type with no arguments
			}
		}
		if e, ok := n.(ast.Expr); ok {
			if ty := other(t.info.Types[e].Type); ty != nil {
				reject(e, "the //lean:heap type "+types.TypeString(ty, t.qualifier))
				return false
			}
		}
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		if v, ok := t.info.ObjectOf(id).(*types.Var); ok {
			if ty := other(v.Type()); ty != nil {
				reject(id, "the //lean:heap type "+types.TypeString(ty, t.qualifier))
			}
			return true
		}
		callee, ok := t.info.Uses[id].(*types.Func)
		if !ok || !t.usesHeap(callee) {
			return true
		}
		args := t.info.Instances[id].TypeArgs
		if recv := callee.Signature().Recv(); recv != nil {
			args = nil
			if n := recvNamed(callee.Signature()); n != nil {
				args = n.TypeArgs()
			}
		}
		if !atOwn(args) {
			reject(id, "the function "+callee.Name()+" of the heap")
		}
		return true
	})
}

// tagParams are the type parameters of the tag of a marked type (HeapTag): " (T : Type)", or "".
func tagParams(obj *types.TypeName) string {
	var names []string
	for tp := range obj.Type().(*types.Named).TypeParams().TypeParams() {
		names = append(names, typeParamName(tp))
	}
	if len(names) == 0 {
		return ""
	}
	return " (" + strings.Join(names, " ") + " : Type)"
}
