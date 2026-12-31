package diff

import "go/types"

// goPlainHelper prints a value as fmt.Sprint does, but it does not call the
// String methods of the types of the package under test: the model prints the
// fields and the elements, and does not run String. fmt calls the method of
// an element of a slice, and of an exported field, too. A value of a type of
// another package, a pointer, a map and an interface are left to fmt, as is a
// type with an Error method, which the model runs.
const goPlainHelper = `type go2leanHere struct{}

func go2leanPlain(v reflect.Value) string {
	here := reflect.TypeOf(go2leanHere{}).PkgPath()
	t := v.Type()
	if t.Name() != "" && t.PkgPath() != "" && t.PkgPath() != here || t.Implements(reflect.TypeOf((*error)(nil)).Elem()) {
		if v.CanInterface() {
			return go2leanShow(v.Interface())
		}
		return fmt.Sprint(v)
	}
	var parts []string
	switch v.Kind() {
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			parts = append(parts, go2leanPlain(v.Field(i)))
		}
		return "{" + strings.Join(parts, " ") + "}"
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			parts = append(parts, go2leanPlain(v.Index(i)))
		}
		return "[" + strings.Join(parts, " ") + "]"
	case reflect.Bool:
		return fmt.Sprint(v.Bool())
	case reflect.String:
		return v.String()
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return fmt.Sprint(v.Int())
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return fmt.Sprint(v.Uint())
	}
	return fmt.Sprint(v)
}

`

// hidesString tells if fmt.Sprint of a value of type t calls a String method
// of a type of pkg, for t itself, an element or a field (goPlainHelper). A
// basic type at the top is not one: goCall converts it.
func hidesString(t types.Type, pkg *types.Package) bool {
	if _, ok := t.Underlying().(*types.Basic); ok {
		return false
	}
	return callsString(t, pkg, map[types.Type]bool{})
}

func callsString(t types.Type, pkg *types.Package, seen map[types.Type]bool) bool {
	t = types.Unalias(t)
	if seen[t] {
		return false
	}
	seen[t] = true
	if n, ok := t.(*types.Named); ok {
		if n.Obj().Pkg() != pkg {
			return false
		}
		// The method set of *T has the methods of T too. fmt does not find a
		// String method of *T in a value: go2leanPlain prints it the same.
		ms := types.NewMethodSet(types.NewPointer(t))
		str := false
		for i := 0; i < ms.Len(); i++ {
			switch ms.At(i).Obj().Name() {
			case "Error":
				return false
			case "String":
				str = true
			}
		}
		if str {
			return true
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if callsString(u.Field(i).Type(), pkg, seen) {
				return true
			}
		}
	case *types.Slice:
		return callsString(u.Elem(), pkg, seen)
	case *types.Array:
		return callsString(u.Elem(), pkg, seen)
	}
	return false
}
