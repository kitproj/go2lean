package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"sort"
	"strings"
)

// The model of an error value is in lean/Go2Lean/Errors.lean. It keeps the
// errors that an error wraps, and the identity of a sentinel: a
// package-level `var ErrX = errors.New("…")` that no function changes. Its
// identity is its full Lean name. Each other call
// of errors.New makes an error with no identity, so the translator permits
// only nil and sentinels as the target of errors.Is and as an operand of ==:
// then the model is exact.
//
// An error type of the package is a struct type with an Error() string
// method on a value receiver. errors.As finds a value of such a type in the
// chain. The translator makes an ErrType instance for it.

// stdSentinels are the sentinels of the standard library that the model
// has, with their Lean names.
var stdSentinels = map[string]string{
	"strconv.ErrSyntax": "Strconv.errSyntax",
	"strconv.ErrRange":  "Strconv.errRange",
}

// isSentinelInit tells if e is errors.New with a constant string: the value
// of a sentinel.
func isSentinelInit(info *types.Info, e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || !isErrorsNew(info, c) || len(c.Args) != 1 {
		return false
	}
	v := info.Types[c.Args[0]].Value
	return v != nil && v.Kind() == constant.String
}

// sentinelID gives the identity of a sentinel or an error type of the
// package: its full Lean name. Two packages of a Lean project have two
// Lean modules, so no other sentinel or type has it.
func (t *translator) sentinelID(obj types.Object) string {
	return t.opts.Root + "." + pascal(t.pkg.Name()) + "." + obj.Name()
}

// sentinel gives the Lean value and the identity of e if e names a
// sentinel: a package-level variable of the package that pkgVars accepted
// with an errors.New value, or a sentinel of the standard library.
func (t *translator) sentinel(e ast.Expr) (lean, id string, ok bool) {
	return t.sentinelIn(t.info, e)
}

// sentinelIn is sentinel with the types of info (a contract has its own).
func (t *translator) sentinelIn(info *types.Info, e ast.Expr) (lean, id string, ok bool) {
	var obj types.Object
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		obj = info.Uses[x]
	case *ast.SelectorExpr:
		if _, isSel := info.Selections[x]; isSel {
			return "", "", false
		}
		obj = info.Uses[x.Sel]
	}
	if obj == nil || obj.Pkg() == nil {
		return "", "", false
	}
	if obj.Pkg() == t.pkg {
		if !t.sentinels[obj] {
			return "", "", false
		}
		return t.pkgVarNames[obj], t.sentinelID(obj), true
	}
	key := obj.Pkg().Path() + "." + obj.Name()
	if l, ok := stdSentinels[key]; ok {
		return l, key, true
	}
	return "", "", false
}

// errTarget translates the target of errors.Is: nil or a sentinel.
func (t *translator) errTarget(e ast.Expr) (string, bool) {
	if isNil(t.info, e) {
		return "none", true
	}
	if l, _, ok := t.sentinel(e); ok {
		return l, true
	}
	return t.unsupportedIn(e, "a target of errors.Is that is not nil or a package-level variable with an errors.New value (each errors.New makes a new error, which the model cannot compare)", issueErrors), false
}

// errorsCall translates errors.Is, errors.Unwrap and errors.Join, or gives
// ok false if c is not a call of one of them. A call of errors.As that the
// statement translated before (hoistAs) gives its result.
func (f *funcCtx) errorsCall(c *ast.CallExpr) (string, bool) {
	t := f.t
	errT := types.Universe.Lookup("error").Type()
	switch {
	case isPkgFunc(t.info, c, "errors", "Is"):
		target, ok := t.errTarget(c.Args[1])
		if !ok {
			return target, true
		}
		return "(← Std.errorsIs " + atom(f.valueAs(c.Args[0], errT)) + " " + target + ")", true
	case isPkgFunc(t.info, c, "errors", "Unwrap"):
		return "(← Std.errorsUnwrap " + atom(f.valueAs(c.Args[0], errT)) + ")", true
	case isPkgFunc(t.info, c, "errors", "Join"):
		if c.Ellipsis.IsValid() {
			return "(← Std.errorsJoin " + atom(f.value(c.Args[0])) + ".data.toList)", true
		}
		var args []string
		for _, a := range c.Args {
			args = append(args, f.valueAs(a, errT))
		}
		return "(← Std.errorsJoin [" + strings.Join(args, ", ") + "])", true
	case isPkgFunc(t.info, c, "errors", "As"):
		if r, ok := f.hoisted[c]; ok {
			return r, true
		}
		return t.unsupportedIn(c, "errors.As other than as the condition of an if, the value of an assignment, a statement, or a returned value", issueErrors), true
	}
	return "", false
}

// errorsAsIn gives the call of errors.As that e is, or that e is ! of, or
// nil.
func (t *translator) errorsAsIn(e ast.Expr) *ast.CallExpr {
	x := ast.Unparen(e)
	if u, ok := x.(*ast.UnaryExpr); ok && u.Op == token.NOT {
		x = ast.Unparen(u.X)
	}
	c, ok := x.(*ast.CallExpr)
	if !ok || !isPkgFunc(t.info, c, "errors", "As") {
		return nil
	}
	return c
}

// hoistAs translates a call of errors.As that is e, or !e, before the
// statement that has it: the call, and the write of the target. The call
// in e then gives the result (errorsCall).
func (f *funcCtx) hoistAs(e ast.Expr, ind int) {
	t := f.t
	c := t.errorsAsIn(e)
	if c == nil {
		return
	}
	target, ok := f.asTarget(c)
	if !ok {
		if f.hoisted == nil {
			f.hoisted = map[*ast.CallExpr]string{}
		}
		f.hoisted[c] = "sorry"
		return
	}
	if f.hoisted == nil {
		f.hoisted = map[*ast.CallExpr]string{}
	}
	tn := t.errTypeOf(t.info.Types[target].Type)
	r := f.tmp("as")
	errT := types.Universe.Lookup("error").Type()
	f.line(ind, fmt.Sprintf("let %s ← Std.errorsAs %s %s %s", r, leanName(tn.Name()),
		atom(f.valueAs(c.Args[0], errT)), atom(f.value(target))))
	f.assign(target, r+".2", ind)
	f.hoisted[c] = r + ".1"
}

// asTarget checks the target of errors.As: &v, for a local variable v of an
// error type of the package.
func (f *funcCtx) asTarget(c *ast.CallExpr) (*ast.Ident, bool) {
	t := f.t
	u, ok := ast.Unparen(c.Args[1]).(*ast.UnaryExpr)
	var id *ast.Ident
	if ok && u.Op == token.AND {
		id, _ = ast.Unparen(u.X).(*ast.Ident)
	}
	if id == nil {
		t.unsupportedIn(c.Args[1], "a target of errors.As that is not &v for a local variable v", issueErrors)
		return nil, false
	}
	if _, local := f.names[t.info.Uses[id]]; !local {
		t.unsupportedIn(c.Args[1], "a target of errors.As that is not &v for a local variable v", issueErrors)
		return nil, false
	}
	ty := t.info.Types[id].Type
	tn := t.errTypeOf(ty)
	if tn == nil {
		t.unsupportedIn(c.Args[1], "errors.As with a target of type "+types.TypeString(ty, t.qualifier)+
			" (only struct types of the package with an Error() string method on a value receiver)", issueErrors)
		return nil, false
	}
	if !t.checkErrType(tn, c.Args[1]) {
		return nil, false
	}
	return id, true
}

// errTypeOf gives the error type of the package that ty is: a struct type
// of the package, not generic, with an Error() string method on a value
// receiver. Else nil.
func (t *translator) errTypeOf(ty types.Type) *types.TypeName {
	named, ok := ty.(*types.Named)
	if !ok || named.Obj().Pkg() != t.pkg || named.TypeParams().Len() > 0 {
		return nil
	}
	if _, ok := named.Underlying().(*types.Struct); !ok {
		return nil
	}
	if !types.Implements(named, types.Universe.Lookup("error").Type().Underlying().(*types.Interface)) {
		return nil
	}
	return named.Obj()
}

// errMethod gives the method name of the type tn, or nil.
func errMethod(tn *types.TypeName, name string) *types.Func {
	obj, _, _ := types.LookupFieldOrMethod(tn.Type(), true, tn.Pkg(), name)
	fn, _ := obj.(*types.Func)
	return fn
}

// errTypeProblem tells what the model does not support in an error type,
// or "".
func (t *translator) errTypeProblem(tn *types.TypeName) string {
	st := tn.Type().Underlying().(*types.Struct)
	for i := 0; i < st.NumFields(); i++ {
		fl := st.Field(i)
		if isError(fl.Type()) {
			continue
		}
		if _, ok := errFieldCtor(fl.Type()); !ok {
			return "an error type with a field of type " + types.TypeString(fl.Type(), t.qualifier) + " (only integers, bool, string and error)"
		}
	}
	for _, m := range []string{"Is", "As"} {
		if errMethod(tn, m) != nil {
			return "an error type with an " + m + " method"
		}
	}
	if u := errMethod(tn, "Unwrap"); u != nil {
		sig := u.Type().(*types.Signature)
		if _, ptr := sig.Recv().Type().(*types.Pointer); ptr || sig.Params().Len() != 0 ||
			sig.Results().Len() != 1 || !isError(sig.Results().At(0).Type()) {
			return "an error type with an Unwrap method that is not Unwrap() error on a value receiver"
		}
	}
	for _, m := range []string{"Error", "Unwrap"} {
		if fd := t.methodDecl(tn, m); fd != nil && docHas(fd.Doc, "//lean:may_panic") {
			return "an error type with a " + m + " method that can panic (//lean:may_panic)"
		}
	}
	return ""
}

// checkErrType reports what the model does not support in an error type.
func (t *translator) checkErrType(tn *types.TypeName, at ast.Node) bool {
	if p := t.errTypeProblem(tn); p != "" {
		t.unsupportedIn(at, p, issueErrors)
		return false
	}
	return true
}

// docHas tells if a doc comment has the line s.
func docHas(g *ast.CommentGroup, s string) bool {
	if g == nil {
		return false
	}
	for _, c := range g.List {
		if strings.TrimSpace(c.Text) == s {
			return true
		}
	}
	return false
}

// methodDecl gives the declaration of the method name of tn, or nil.
func (t *translator) methodDecl(tn *types.TypeName, name string) *ast.FuncDecl {
	fn := errMethod(tn, name)
	if fn == nil {
		return nil
	}
	for _, f := range t.files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && t.info.Defs[fd.Name] == fn {
				return fd
			}
		}
	}
	return nil
}

// errFieldCtor gives the ErrField constructor for a field type.
func errFieldCtor(ty types.Type) (string, bool) {
	b, ok := ty.Underlying().(*types.Basic)
	if !ok {
		return "", false
	}
	switch b.Kind() {
	case types.Bool:
		return "bool", true
	case types.String:
		return "str", true
	case types.Int, types.Int64:
		return "int64", true
	case types.Int8:
		return "int8", true
	case types.Int16:
		return "int16", true
	case types.Int32:
		return "int32", true
	case types.Uint, types.Uint64, types.Uintptr:
		return "uint64", true
	case types.Uint8:
		return "uint8", true
	case types.Uint16:
		return "uint16", true
	case types.Uint32:
		return "uint32", true
	}
	return "", false
}

// errMethods gives the Error and Unwrap methods of the error types of the
// package that the model supports, by type.
func (t *translator) errMethods() map[*types.TypeName][]*types.Func {
	out := map[*types.TypeName][]*types.Func{}
	scope := t.pkg.Scope()
	for _, n := range scope.Names() {
		tn, ok := scope.Lookup(n).(*types.TypeName)
		if !ok || t.errTypeOf(tn.Type()) == nil || t.errTypeProblem(tn) != "" {
			continue
		}
		for _, m := range []string{"Error", "Unwrap"} {
			if fn := errMethod(tn, m); fn != nil {
				out[tn] = append(out[tn], fn)
			}
		}
	}
	return out
}

// errTypeInstance makes the ErrType instance of an error type.
func (t *translator) errTypeInstance(tn *types.TypeName) string {
	st := tn.Type().Underlying().(*types.Struct)
	name := leanName(tn.Name())
	var fields, errs, fpats, epats, inits []string
	for i := 0; i < st.NumFields(); i++ {
		fl := st.Field(i)
		fn := leanName(fl.Name())
		if isError(fl.Type()) {
			v := fmt.Sprintf("e%d", len(errs))
			errs = append(errs, "x."+fn)
			epats = append(epats, v)
			inits = append(inits, fn+" := "+v)
			continue
		}
		ctor, _ := errFieldCtor(fl.Type())
		v := fmt.Sprintf("f%d", len(fields))
		fields = append(fields, "."+ctor+" x."+fn)
		fpats = append(fpats, "."+ctor+" "+v)
		inits = append(inits, fn+" := "+v)
	}
	var b strings.Builder
	fmt.Fprintf(&b, "\n/-- `%s` is an error type: a value of it can be an `error`, and `errors.As` can find it. -/\n", tn.Name())
	fmt.Fprintf(&b, "instance : ErrType %s where\n", name)
	fmt.Fprintf(&b, "  name := %q\n", t.sentinelID(tn))
	fmt.Fprintf(&b, "  fields x := [%s]\n", strings.Join(fields, ", "))
	fmt.Fprintf(&b, "  errs x := [%s]\n", strings.Join(errs, ", "))
	fmt.Fprintf(&b, "  ofFields fs es := match fs, es with\n")
	fmt.Fprintf(&b, "    | [%s], [%s] => some { %s }\n", strings.Join(fpats, ", "), strings.Join(epats, ", "), strings.Join(inits, ", "))
	b.WriteString("    | _, _ => none\n")
	b.WriteString("  ofFields_fields _ := rfl\n")
	fmt.Fprintf(&b, "  error x := (%s.Error x).valueD default\n", name)
	unwrap := "none"
	if errMethod(tn, "Unwrap") != nil {
		unwrap = "(" + name + ".Unwrap x).valueD none"
	}
	fmt.Fprintf(&b, "  unwrap x := %s\n", unwrap)
	// The proofs read the name, the text and the wrapped error.
	fmt.Fprintf(&b, "\n@[simp, go_simp] theorem %s.errType_name : ErrType.name %s = %q := rfl\n", name, name, t.sentinelID(tn))
	fmt.Fprintf(&b, "\n@[simp, go_simp] theorem %s.errType_error (x : %s) :\n    ErrType.error x = (%s.Error x).valueD default := rfl\n", name, name, name)
	fmt.Fprintf(&b, "\n@[simp, go_simp] theorem %s.errType_unwrap (x : %s) :\n    ErrType.unwrap x = %s := rfl\n", name, name, unwrap)
	return b.String()
}

// toError translates a value of an error type of the package as an error.
func (f *funcCtx) toError(e ast.Expr, from types.Type) string {
	t := f.t
	tn := t.errTypeOf(from)
	if tn == nil {
		return t.unsupportedIn(e, "a value of type "+types.TypeString(from, t.qualifier)+
			" as an error (only struct types of the package with an Error() string method on a value receiver)", issueErrors)
	}
	if !t.checkErrType(tn, e) {
		return "sorry"
	}
	return "(toErr " + atom(f.value(e)) + ")"
}

// containsError tells if a type contains an error value.
func containsError(ty types.Type, seen map[types.Type]bool) bool {
	if isError(ty) {
		return true
	}
	switch u := ty.(type) {
	case *types.Pointer:
		return containsError(u.Elem(), seen)
	case *types.Slice:
		return containsError(u.Elem(), seen)
	case *types.Array:
		return containsError(u.Elem(), seen)
	case *types.Named:
		if seen[u] {
			return false
		}
		seen[u] = true
		defer delete(seen, u)
		return containsError(u.Underlying(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsError(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// sortedTypeNames gives the keys of m in the order of their names.
func sortedTypeNames(m map[*types.TypeName][]*types.Func) []*types.TypeName {
	var out []*types.TypeName
	for tn := range m {
		out = append(out, tn)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Name() < out[j].Name() })
	return out
}
