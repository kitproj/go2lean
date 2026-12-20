package reflectmeta

import "reflect"

// Statically known inputs, the invalid Value and the nil Type.
//
//lean:ensures true
func Kinds(x int, b byte, s []string, m map[string]int) (bool, uint, uint, uint, uint) {
	v := reflect.ValueOf(x)
	return v.IsValid(), uint(v.Kind()), uint(reflect.ValueOf(b).Kind()),
		uint(reflect.TypeOf(s).Kind()), uint(reflect.TypeOf(m).Kind())
}

// Typed nils have a type; the untyped nil has none.
//
//lean:ensures true
func Nils() (bool, bool, bool) {
	var p *int
	return reflect.ValueOf(p).IsValid(), reflect.ValueOf(nil).IsValid(), reflect.TypeOf(nil) == nil
}

// Names and equality of Types.
//
//lean:ensures true
func Names(x int, y int64) (string, string, string, bool, bool) {
	t := reflect.TypeOf(x)
	return t.Name(), t.String(), reflect.TypeOf([]*int(nil)).String(),
		t == reflect.TypeOf(y), t != reflect.TypeOf(0)
}

// Kind constants and Kind.String.
//
//lean:ensures true
func Switch(x float64) string {
	switch reflect.ValueOf(x).Kind() {
	case reflect.Float32, reflect.Float64:
		return reflect.Float64.String()
	}
	return reflect.Kind(99).String()
}

func pass(v reflect.Value, t reflect.Type) (reflect.Value, reflect.Type) { return v, t }

// A Value and a Type as a parameter, a result and a variable; Value.Type panics
// for the invalid Value.
//
//lean:may_panic
func Passing(x string) string {
	var zero reflect.Value
	v, t := pass(reflect.ValueOf(x), reflect.TypeOf(x))
	if zero.IsValid() || t == nil {
		return ""
	}
	return v.Type().String() + zero.Type().String()
}
