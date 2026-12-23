package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// The model of an interface of the package (iface.go) and of `any` (dyn.go)
// is a closed sum type: it has a case only for the dynamic types that the
// translated code can put in it, as each other conversion is an error. But
// go2lean does not translate the body of a //lean:trusted function, so such
// a function can put any other value in the interface: a pointer, a generic
// struct, a type that is not a struct, a type of another package. The model
// would then take a value that no case has for one of the cases, and a
// method call would drop the effect of the real method (issue #867). So a
// trusted function cannot give an interface to the translated code: as a
// result, through a parameter that it writes, or to a function that it
// calls. It can take one.

// handsOut finds an interface with a closed sum type in the values that flow
// out of a trusted function through a value of type ty: out is true for a
// value that the trusted code gives (a result), and false for one that it
// gets (a parameter), whose own parameters it gives. With params, it finds a
// type parameter instead.
func (t *translator) handsOut(ty types.Type, out, params bool) types.Type {
	type key struct {
		ty  types.Type
		out bool
	}
	seen := map[key]bool{}
	var walk func(ty types.Type, out bool) types.Type
	walk = func(ty types.Type, out bool) types.Type {
		ty = types.Unalias(ty)
		if seen[key{ty, out}] {
			return nil
		}
		seen[key{ty, out}] = true
		if isTypeParam(ty) {
			if out && params {
				return ty
			}
			return nil
		}
		switch u := ty.Underlying().(type) {
		case *types.Interface:
			if out && !params && t.closedSum(ty) {
				return ty
			}
		case *types.Pointer:
			return walk(u.Elem(), out)
		case *types.Slice:
			return walk(u.Elem(), out)
		case *types.Array:
			return walk(u.Elem(), out)
		case *types.Chan:
			return walk(u.Elem(), out)
		case *types.Map:
			if h := walk(u.Key(), out); h != nil {
				return h
			}
			return walk(u.Elem(), out)
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				if h := walk(u.Field(i).Type(), out); h != nil {
					return h
				}
			}
		case *types.Signature:
			if h := walk(u.Params(), !out); h != nil {
				return h
			}
			return walk(u.Results(), out)
		case *types.Tuple:
			for i := 0; i < u.Len(); i++ {
				if h := walk(u.At(i).Type(), out); h != nil {
					return h
				}
			}
		}
		return nil
	}
	return walk(ty, out)
}

// closedSum tells if the model of the interface type ty is a closed sum type
// of a package of the program: not error, whose model is open, and not an
// interface of the standard library, which has its own model.
func (t *translator) closedSum(ty types.Type) bool {
	if isAny(ty) {
		return true
	}
	n, ok := ty.(*types.Named)
	return !ok || n.Obj().Pkg() == t.pkg || t.isDep(n.Obj().Pkg())
}

// trustedHandsOut is handsOut for the signature of the trusted function fn of
// the package.
func (t *translator) trustedHandsOut(fn *types.Func, params bool) types.Type {
	sig := fn.Type().(*types.Signature)
	if h := t.handsOut(sig.Results(), true, params); h != nil {
		return h
	}
	for i, p := range allParams(sig) {
		// What the function writes behind a pointer, a slice or a map.
		if slices.Contains(t.inout[fn], i) {
			if h := t.handsOut(p.Type(), true, params); h != nil {
				return h
			}
		}
		if h := t.handsOut(p.Type(), false, params); h != nil {
			return h
		}
	}
	return nil
}

// checkTrustedResult rejects a trusted function that gives an interface with
// a closed sum type to the translated code.
func (f *funcCtx) checkTrustedResult() {
	t := f.t
	if h := t.trustedHandsOut(t.funcObj(f.fd), false); h != nil {
		t.closedReject(f.fd, h, "the //lean:trusted function "+f.fd.Name.Name)
	}
}

func (t *translator) closedReject(at ast.Node, h types.Type, who string) {
	what := who + " can give a value of the interface " + types.TypeString(h, t.qualifier) + " to the translated code"
	t.unsupportedFix(at, what,
		what+", and the model of the interface has no case for a value such as a pointer, a generic struct or a type of another package, which the body can put in it (issue #867)",
		"Give the struct itself, and convert it to the interface in code that go2lean translates.")
}

// findHandOut finds the generic functions of the package that give a value of
// a type parameter that a trusted function made: with an interface as the
// type argument, that value is one that the model does not know.
func (t *translator) findHandOut(funcs []*ast.FuncDecl) {
	t.handOut = map[*types.Func]bool{}
	for changed := true; changed; {
		changed = false
		for _, fd := range funcs {
			fn := t.funcObj(fd)
			if t.handOut[fn] {
				continue
			}
			hands := false
			if fd.Doc != nil && docHas(fd.Doc, "//lean:trusted") {
				hands = t.trustedHandsOut(fn, true) != nil
			} else {
				t.handOutUses(fd.Body, func(_ *ast.Ident, arg types.Type) {
					hands = hands || t.handsOut(arg, true, true) != nil
				})
			}
			if hands {
				t.handOut[fn], changed = true, true
			}
		}
	}
}

// handOutUses calls use for each type argument of each function in n that
// findHandOut finds, of the package or of another one of the program.
func (t *translator) handOutUses(n ast.Node, use func(id *ast.Ident, arg types.Type)) {
	ast.Inspect(n, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		fn, ok := t.info.Uses[id].(*types.Func)
		if !ok {
			return true
		}
		args := t.info.Instances[id].TypeArgs
		if recv := fn.Type().(*types.Signature).Recv(); recv != nil {
			ty := types.Unalias(recv.Type())
			if p, ok := ty.(*types.Pointer); ok {
				ty = types.Unalias(p.Elem())
			}
			if n, ok := ty.(*types.Named); ok {
				args = n.TypeArgs()
			}
		}
		if args.Len() == 0 {
			return true
		}
		fn = fn.Origin()
		if !t.handOut[fn] && !(t.isDep(fn.Pkg()) && t.depModelOf(fn).handOut[funcKey(fn)]) {
			return true
		}
		for i := 0; i < args.Len(); i++ {
			use(id, args.At(i))
		}
		return true
	})
}

// checkHandOut rejects the uses in n of the functions of findHandOut with a
// type argument that has an interface with a closed sum type.
func (t *translator) checkHandOut(n ast.Node) {
	t.handOutUses(n, func(id *ast.Ident, arg types.Type) {
		if h := t.handsOut(arg, true, false); h != nil {
			t.closedReject(id, h, id.Name+" with this type argument (it uses a //lean:trusted function)")
		}
	})
}
