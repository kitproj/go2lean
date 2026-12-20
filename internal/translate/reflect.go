package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
)

// Read-only reflection (issues #618, #620).
//
// The model (lean/Go2Lean/Reflect.lean) is a projection to type metadata: a
// reflect.Type is an `Option Ty` (none is the nil Type) and a reflect.Value
// is a structure that holds the Ty of its dynamic type (none is the invalid,
// zero Value). The payload of a Value is not in the model, so a Value must
// never reach anything that could observe it. The rules:
//
//   - reflect.ValueOf(x) and reflect.TypeOf(x) are translated when the Go
//     type of x is known statically and is a predeclared type or an unnamed
//     pointer, slice, array or map of such types (a *int, []byte, [3]string,
//     map[string][]int): Ty has no case for a defined type, a struct, an
//     interface, a function or a channel. An argument of an interface type
//     (any, error) has a dynamic type that the model does not know, so it is
//     rejected, except the untyped nil, which gives the nil interface.
//   - The argument is not translated: only its type is used. So that its
//     effects and its panics are not lost, it must be an expression that has
//     none: a constant, nil, a variable, a conversion of such an expression
//     or an empty composite literal.
//   - The methods are Value.IsValid, Value.Kind, Value.Type, Type.Kind,
//     Type.Name, Type.String and Kind.String. The comparison of two Types
//     with == and !=, or of a Type with nil, is the equality of Ty: for the
//     types of the model it is the identity of the types.
//   - A Value or a Type is used as a local variable, a parameter or a result
//     only: not as an interface (fmt.Println(v) prints the payload; any(t)
//     has no model), not in a field, a slice, a map, a channel, a function
//     type or a type argument, not compared (Value equality is not Go's
//     comparison of the payloads), and no other method (Set*, Elem, Field,
//     Interface, Pointer, NumMethod, Tag, ...) because their results depend
//     on the payload, on the address or on types that the model does not
//     have.

// reflectKind tells whether ty is reflect.Value, reflect.Type or neither
// ("Value", "Type" or "").
func reflectKind(ty types.Type) string {
	if ty == nil {
		return ""
	}
	n, ok := types.Unalias(ty).(*types.Named)
	if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != "reflect" {
		return ""
	}
	if name := n.Obj().Name(); name == "Value" || name == "Type" {
		return name
	}
	return ""
}

// reflectTyTerm gives the Lean term of the Ty of a Go type, or the reason
// that the model has none.
func reflectTyTerm(ty types.Type) (string, string) {
	ty = types.Unalias(ty)
	switch u := ty.(type) {
	case *types.Basic:
		names := map[types.BasicKind]string{
			types.Bool: "bool", types.Int: "int", types.Int8: "int8", types.Int16: "int16",
			types.Int32: "int32", types.Int64: "int64", types.Uint: "uint", types.Uint8: "uint8",
			types.Uint16: "uint16", types.Uint32: "uint32", types.Uint64: "uint64", types.Uintptr: "uintptr",
			types.Float32: "float32", types.Float64: "float64", types.Complex64: "complex64",
			types.Complex128: "complex128", types.String: "string",
		}
		if n, ok := names[u.Kind()]; ok {
			return "Go2Lean.Reflect.Ty." + n, ""
		}
		return "", "the type " + u.String() + " (the model has the predeclared types bool, the integers, the floats, the complex numbers and string)"
	case *types.Pointer:
		e, why := reflectTyTerm(u.Elem())
		if why != "" {
			return "", why
		}
		return "(Go2Lean.Reflect.Ty.ptr " + e + ")", ""
	case *types.Slice:
		e, why := reflectTyTerm(u.Elem())
		if why != "" {
			return "", why
		}
		return "(Go2Lean.Reflect.Ty.slice " + e + ")", ""
	case *types.Array:
		e, why := reflectTyTerm(u.Elem())
		if why != "" {
			return "", why
		}
		return "(Go2Lean.Reflect.Ty.array " + strconv.FormatInt(u.Len(), 10) + " " + e + ")", ""
	case *types.Map:
		k, why := reflectTyTerm(u.Key())
		if why != "" {
			return "", why
		}
		e, why := reflectTyTerm(u.Elem())
		if why != "" {
			return "", why
		}
		return "(Go2Lean.Reflect.Ty.map " + k + " " + e + ")", ""
	case *types.Named:
		return "", "the defined type " + u.Obj().Name() + " (its Name, String and method set are observable and the model has only predeclared types and unnamed pointers, slices, arrays and maps of them)"
	case *types.Interface:
		return "", "an interface type (the dynamic type is not known statically)"
	case *types.Struct:
		return "", "a struct type (the model has no fields or tags)"
	case *types.Signature:
		return "", "a function type (the model has no func Kind)"
	case *types.Chan:
		return "", "a channel type (the model has no chan Kind)"
	case *types.TypeParam:
		return "", "a type parameter (the dynamic type depends on the instance)"
	}
	return "", "the type " + ty.String()
}

// reflectRejectFix is the part of the message that tells what to do.
const reflectRejectFix = "The model of reflect (lean/Go2Lean/Reflect.lean) is read-only type metadata of values of a statically known predeclared type or an unnamed pointer, slice, array or map of one (issue #620)"

func (t *translator) reflectReject(n ast.Node, what string) string {
	// A function can be translated more than once: say it once.
	key := t.fset.Position(n.Pos()).String() + what
	if t.reflectSeen == nil {
		t.reflectSeen = map[string]bool{}
	}
	if t.reflectSeen[key] {
		return "sorry"
	}
	t.reflectSeen[key] = true
	return t.unsupportedFix(n, "reflect "+what, what, reflectRejectFix)
}

// reflectArg translates the argument of reflect.ValueOf or reflect.TypeOf to
// the `Option Ty` of its dynamic type.
func (f *funcCtx) reflectArg(c *ast.CallExpr, fname string) string {
	t := f.t
	if len(c.Args) != 1 {
		return t.reflectReject(c, "reflect."+fname+" with "+strconv.Itoa(len(c.Args))+" arguments")
	}
	arg := c.Args[0]
	tv, ok := t.info.Types[arg]
	if !ok || tv.Type == nil {
		return t.reflectReject(arg, "reflect."+fname+" of an argument with no type")
	}
	if b, ok := types.Unalias(tv.Type).(*types.Basic); ok && b.Kind() == types.UntypedNil {
		return "none"
	}
	ty := types.Default(tv.Type)
	if why := t.reflectPure(arg); why != "" {
		return t.reflectReject(arg, "reflect."+fname+" of "+why+" (the model uses only the type of the argument, so the argument must not have effects or panic: use a constant, nil, a variable or a conversion of one)")
	}
	if _, isIface := types.Unalias(ty).Underlying().(*types.Interface); isIface {
		return t.reflectReject(arg, "reflect."+fname+" of a value of the interface type "+types.TypeString(ty, t.qualifier)+" (the dynamic type is not known statically; only the untyped nil is accepted)")
	}
	if k := reflectKind(ty); k != "" {
		return t.reflectReject(arg, "reflect."+fname+" of a reflect."+k+" (reflect of reflect has no model)")
	}
	term, why := reflectTyTerm(ty)
	if why != "" {
		return t.reflectReject(arg, "reflect."+fname+" of a value of "+why)
	}
	return "(some " + term + ")"
}

// reflectPure tells why an argument may have an effect or a panic, or "" if it
// has none and can be dropped once its type is known.
func (t *translator) reflectPure(e ast.Expr) string {
	e = ast.Unparen(e)
	if tv, ok := t.info.Types[e]; ok && tv.Value != nil {
		return ""
	}
	switch e := e.(type) {
	case *ast.BasicLit:
		return ""
	case *ast.Ident:
		switch t.info.Uses[e].(type) {
		case *types.Var, *types.Const, *types.Nil:
			return ""
		}
		return "the name " + e.Name
	case *ast.CallExpr:
		if tv, ok := t.info.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
			// A conversion: an integer to a string, a slice to an array or a
			// pointer to an array can panic or allocate.
			from := t.info.Types[e.Args[0]].Type
			to := tv.Type
			if from == nil {
				return "a conversion"
			}
			if _, isSlice := from.Underlying().(*types.Slice); isSlice {
				if _, isArr := to.Underlying().(*types.Array); isArr {
					return "a conversion of a slice to an array (it panics if the slice is short)"
				}
				if p, isPtr := to.Underlying().(*types.Pointer); isPtr {
					if _, isArr := p.Elem().Underlying().(*types.Array); isArr {
						return "a conversion of a slice to an array pointer (it panics if the slice is short)"
					}
				}
			}
			return t.reflectPure(e.Args[0])
		}
		return "a call"
	case *ast.CompositeLit:
		if len(e.Elts) == 0 {
			return ""
		}
		return "a composite literal with elements"
	}
	return "an expression that may panic or have an effect"
}

// reflectCall translates a call of the functions and methods of reflect that
// the model has. ok is false for another call.
func (f *funcCtx) reflectCall(c *ast.CallExpr, path, rname, name string, sel *ast.SelectorExpr) (term string, ok bool) {
	t := f.t
	if path != "reflect" {
		return "", false
	}
	if sel == nil {
		switch name {
		case "ValueOf", "TypeOf":
			return "Std.reflect" + name + " " + atom(f.reflectArg(c, name)), true
		}
		return "", false
	}
	if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
		return t.reflectReject(c, "a promoted method "+name), true
	}
	switch rname + "." + name {
	case "Value.IsValid", "Value.Kind", "Value.Type", "Type.Kind", "Type.Name", "Type.String":
		return "Std.reflect" + rname + name + " " + atom(f.value(sel.X)), true
	case "Kind.String":
		return "Std.reflectKindString " + atom(f.value(sel.X)), true
	}
	return "", false
}

// reflectBinary translates == and != where an operand is a reflect.Type or a
// reflect.Value. ok is false if neither is.
func (f *funcCtx) reflectBinary(e *ast.BinaryExpr) (val, bool) {
	t := f.t
	xt, yt := t.info.Types[e.X].Type, t.info.Types[e.Y].Type
	kx, ky := reflectKind(xt), reflectKind(yt)
	if kx == "" && ky == "" {
		return val{}, false
	}
	if kx == "Value" || ky == "Value" {
		return val{s: t.reflectReject(e, "comparison of reflect.Values (Go compares the payloads and the flags, and the model has the type only)")}, true
	}
	other := func(ty types.Type, x ast.Expr) bool { return reflectKind(ty) == "Type" || isNil(t.info, x) }
	if !other(xt, e.X) || !other(yt, e.Y) {
		return val{s: t.reflectReject(e, "comparison of a reflect.Type with a value of another type")}, true
	}
	if e.Op != token.EQL && e.Op != token.NEQ {
		return val{s: t.reflectReject(e, "ordering of reflect.Types")}, true
	}
	op := " = "
	if e.Op == token.NEQ {
		op = " ≠ "
	}
	operand := func(x ast.Expr) string {
		if isNil(t.info, x) {
			return "(none : Option Go2Lean.Reflect.Ty)"
		}
		return atom(f.value(x))
	}
	return val{s: "(" + operand(e.X) + op + operand(e.Y) + ")", prop: true}, true
}

// reflectContains tells whether a type holds a reflect.Value or reflect.Type
// other than as that type itself.
func reflectContains(ty types.Type, seen map[types.Type]bool) bool {
	if ty == nil || seen[ty] {
		return false
	}
	seen[ty] = true
	if reflectKind(ty) != "" {
		return true
	}
	switch u := types.Unalias(ty).(type) {
	case *types.Named:
		if u.Obj().Pkg() != nil && u.Obj().Pkg().Path() == "reflect" {
			return false
		}
		for i := 0; i < u.TypeArgs().Len(); i++ {
			if reflectContains(u.TypeArgs().At(i), seen) {
				return true
			}
		}
		return reflectContains(u.Underlying(), seen)
	case *types.Pointer:
		return reflectContains(u.Elem(), seen)
	case *types.Slice:
		return reflectContains(u.Elem(), seen)
	case *types.Array:
		return reflectContains(u.Elem(), seen)
	case *types.Chan:
		return reflectContains(u.Elem(), seen)
	case *types.Map:
		return reflectContains(u.Key(), seen) || reflectContains(u.Elem(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if reflectContains(u.Field(i).Type(), seen) {
				return true
			}
		}
	case *types.Interface:
		for i := 0; i < u.NumEmbeddeds(); i++ {
			if reflectContains(u.EmbeddedType(i), seen) {
				return true
			}
		}
	case *types.Signature:
		for _, tup := range []*types.Tuple{u.Params(), u.Results()} {
			for i := 0; i < tup.Len(); i++ {
				if reflectContains(tup.At(i).Type(), seen) {
					return true
				}
			}
		}
	case *types.Tuple:
		for i := 0; i < u.Len(); i++ {
			if reflectContains(u.At(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// checkReflect applies the rules above to the uses of reflect.Value and
// reflect.Type in the package: where a value of one of them goes.
func (t *translator) checkReflect() {
	if t.pkg == nil {
		return
	}
	uses := false
	for _, imp := range t.pkg.Imports() {
		if imp.Path() == "reflect" {
			uses = true
		}
	}
	if !uses {
		return
	}
	exact := func(ty types.Type) bool { return reflectKind(ty) != "" }
	typeOf := func(e ast.Expr) types.Type {
		if tv, ok := t.info.Types[e]; ok {
			return tv.Type
		}
		return nil
	}
	allowedMethods := map[string]map[string]bool{
		"Value": {"IsValid": true, "Kind": true, "Type": true},
		"Type":  {"Kind": true, "Name": true, "String": true},
	}
	for _, file := range t.files {
		var stack []ast.Node
		var sigs []*types.Signature
		ast.Inspect(file, func(n ast.Node) bool {
			if n == nil {
				top := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				switch top.(type) {
				case *ast.FuncDecl, *ast.FuncLit:
					sigs = sigs[:len(sigs)-1]
				}
				return true
			}
			switch n := n.(type) {
			case *ast.FuncDecl:
				if fd, ok := funcSig(t, n); ok {
					sigs = append(sigs, fd)
				} else {
					sigs = append(sigs, nil)
				}
			case *ast.FuncLit:
				sig, _ := typeOf(n).(*types.Signature)
				sigs = append(sigs, sig)
			}
			parent := func() (ast.Node, ast.Node) {
				// The parent, skipping parentheses, and the child under it.
				child := n
				for i := len(stack) - 1; i >= 0; i-- {
					if _, ok := stack[i].(*ast.ParenExpr); ok {
						child = stack[i]
						continue
					}
					return stack[i], child
				}
				return nil, child
			}
			defer func() { stack = append(stack, n) }()

			if ts, ok := n.(*ast.TypeSpec); ok && !ts.Assign.IsValid() {
				if tv, ok := t.info.Types[ts.Type]; ok && exact(tv.Type) {
					t.reflectReject(ts, "a defined type whose underlying type is reflect."+reflectKind(tv.Type))
				}
			}
			if ts, ok := n.(*ast.TypeSwitchStmt); ok {
				for _, cc := range ts.Body.List {
					for _, ce := range cc.(*ast.CaseClause).List {
						if ty := typeOf(ce); reflectContains(ty, map[types.Type]bool{}) {
							t.reflectReject(ce, "a type switch case or assertion on a reflect.Value or reflect.Type (the dynamic type of an interface is not in the model)")
						}
					}
				}
			}
			if id, ok := n.(*ast.Ident); ok {
				if obj, ok := t.info.Defs[id].(*types.Var); ok && obj.Type() != nil {
					if reflectContains(obj.Type(), map[types.Type]bool{}) && !exact(obj.Type()) {
						t.reflectReject(id, "a variable, field or parameter of the type "+types.TypeString(obj.Type(), t.qualifier)+" that holds a reflect.Value or reflect.Type (the model has them as local variables, parameters and results only)")
					}
				}
			}
			e, isExpr := n.(ast.Expr)
			if !isExpr {
				return true
			}
			tv, ok := t.info.Types[e]
			if !ok || tv.Type == nil {
				return true
			}
			if _, isSig := tv.Type.Underlying().(*types.Signature); !isSig && !exact(tv.Type) && reflectContains(tv.Type, map[types.Type]bool{}) {
				if _, isTuple := tv.Type.(*types.Tuple); !isTuple {
					t.reflectReject(e, "an expression of the type "+types.TypeString(tv.Type, t.qualifier)+" that holds a reflect.Value or reflect.Type")
					return true
				}
			}
			if !exact(tv.Type) || tv.IsType() {
				return true
			}
			kind := reflectKind(tv.Type)
			if _, isParen := e.(*ast.ParenExpr); isParen {
				return true
			}
			p, child := parent()
			bad := func(why string) {
				t.reflectReject(e, "a reflect."+kind+" "+why)
			}
			switch p := p.(type) {
			case *ast.SelectorExpr:
				if p.X != child {
					return true
				}
				gp := grand(stack, p)
				if call, ok := gp.(*ast.CallExpr); !ok || ast.Unparen(call.Fun) != ast.Expr(p) {
					bad("method value (call a method of the model directly)")
				} else if !allowedMethods[kind][p.Sel.Name] {
					bad("used with the method " + p.Sel.Name + " (the model of reflect." + kind + " has " + modelMethods(kind) + ")")
				}
			case *ast.ExprStmt:
			case *ast.AssignStmt:
				lhs := false
				for _, l := range p.Lhs {
					if l == child {
						lhs = true
					}
				}
				if lhs {
					return true
				}
				for i, r := range p.Rhs {
					if r != child {
						continue
					}
					if len(p.Lhs) != len(p.Rhs) {
						bad("assigned in a tuple assignment")
					} else if l, ok := p.Lhs[i].(*ast.Ident); !ok {
						bad("assigned to something that is not a variable")
					} else if l.Name != "_" {
						if obj := t.info.ObjectOf(l); obj == nil || !exact(obj.Type()) {
							bad("assigned to a variable of another type (an interface)")
						}
					}
				}
			case *ast.ValueSpec:
				for i, v := range p.Values {
					if v != child {
						continue
					}
					if len(p.Names) != len(p.Values) {
						bad("declared in a tuple declaration")
					} else if p.Names[i].Name != "_" {
						if obj := t.info.Defs[p.Names[i]]; obj == nil || !exact(obj.Type()) {
							bad("declared as a variable of another type (an interface)")
						}
					}
				}
			case *ast.ReturnStmt:
				if len(sigs) == 0 || sigs[len(sigs)-1] == nil {
					bad("returned from an unknown function")
					return true
				}
				res := sigs[len(sigs)-1].Results()
				for i, r := range p.Results {
					if r == child && (len(p.Results) != res.Len() || !exact(res.At(i).Type())) {
						bad("returned as an interface or in a tuple")
					}
				}
			case *ast.CallExpr:
				if p.Fun == child {
					return true
				}
				if tv, ok := t.info.Types[p.Fun]; ok && tv.IsType() {
					bad("converted to another type")
					return true
				}
				sig, ok := typeOf(p.Fun).(*types.Signature)
				if !ok {
					bad("passed to a builtin")
					return true
				}
				for i, a := range p.Args {
					if a != child {
						continue
					}
					var pt types.Type
					switch {
					case sig.Variadic() && i >= sig.Params().Len()-1:
						bad("passed as a variadic argument (converted to an interface, such as fmt.Println(v), which prints the payload)")
						return true
					case i < sig.Params().Len():
						pt = sig.Params().At(i).Type()
					}
					if pt == nil || !exact(pt) {
						bad("passed as a value of another type (an interface: the payload of a Value would be observable, and the dynamic type of a Type has no model)")
					}
				}
			case *ast.BinaryExpr:
				if (p.Op == token.EQL || p.Op == token.NEQ) && kind == "Type" {
					return true // reflectBinary
				}
				bad("compared or combined (Value equality is not the equality of the types, and the model has no payload)")
			default:
				bad("used here (the model has local variables, parameters, results, the methods " + modelMethods(kind) + " and, for a Type, == and !=)")
			}
			return true
		})
	}
}

func modelMethods(kind string) string {
	if kind == "Value" {
		return "IsValid, Kind and Type"
	}
	return "Kind, Name and String"
}

// grand gives the parent of p, skipping parentheses.
func grand(stack []ast.Node, p ast.Node) ast.Node {
	for i := len(stack) - 1; i >= 0; i-- {
		if stack[i] == p {
			for j := i - 1; j >= 0; j-- {
				if _, ok := stack[j].(*ast.ParenExpr); ok {
					continue
				}
				return stack[j]
			}
		}
	}
	return nil
}

// funcSig gives the signature of a function declaration.
func funcSig(t *translator, fd *ast.FuncDecl) (*types.Signature, bool) {
	if obj, ok := t.info.Defs[fd.Name].(*types.Func); ok {
		sig, ok := obj.Type().(*types.Signature)
		return sig, ok
	}
	return nil, false
}
