package reflectrejectuse

import (
	"fmt"
	"reflect"
)

type Holder struct {
	V reflect.Value
	T reflect.Type
}

type Alias reflect.Value

// Value equality is not defined on the model.
func ValueEquality(a, b int) bool {
	return reflect.ValueOf(a) == reflect.ValueOf(b)
}

// A Value or a Type as an interface: Go prints the payload.
func AsInterface(x int) string {
	v := reflect.ValueOf(x)
	t := reflect.TypeOf(x)
	var a any = v
	_ = a
	_ = fmt.Sprint(t)
	return fmt.Sprint(v)
}

// In a slice, a map, a channel or a function value.
func InContainers(x int) {
	vs := []reflect.Value{reflect.ValueOf(x)}
	_ = vs
	m := map[reflect.Type]int{}
	_ = m
	var f func(reflect.Value)
	_ = f
}

// A method value, and a Type that is compared with another type of value.
func MethodValue(x int) {
	k := reflect.ValueOf(x).Kind
	_ = k
	var i any = reflect.TypeOf(x)
	_ = reflect.TypeOf(x) == i
}

// The type switch and the assertion find a dynamic type.
func Assert(a any) {
	t, _ := a.(reflect.Type)
	_ = t
	switch a.(type) {
	case reflect.Value:
	}
}
