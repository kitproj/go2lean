package reflectreject

import (
	"errors"
	"reflect"
)

type Celsius float64

type Point struct{ X, Y int }

func f() int { return 1 }

// The dynamic type of an interface is not known statically.
func Dynamic(a any, err error) {
	_ = reflect.ValueOf(a)
	_ = reflect.TypeOf(err)
	_ = reflect.TypeOf(errors.New("x"))
}

// A defined type, a struct, a function and a channel have no Ty.
func Unmodelled(c Celsius, p Point, fn func(), ch chan int) {
	_ = reflect.TypeOf(c)
	_ = reflect.ValueOf(p)
	_ = reflect.TypeOf(fn)
	_ = reflect.TypeOf(ch)
	_ = reflect.TypeOf([]Celsius(nil))
	_ = reflect.TypeOf(&p)
	_ = reflect.TypeOf(struct{}{})
}

// The argument is not translated, so it may not have an effect or a panic.
func Effects(xs []int, p *Point) {
	_ = reflect.TypeOf(f())
	_ = reflect.TypeOf(xs[3])
	_ = reflect.TypeOf(p.X)
	_ = reflect.TypeOf(*p)
	_ = reflect.TypeOf([2]int(xs))
	_ = reflect.TypeOf(len(xs))
}

// The model of reflect has no other function or method.
func Others(x int) {
	_ = reflect.DeepEqual(x, x)
	_ = reflect.Zero(reflect.TypeOf(x))
	_ = reflect.TypeOf(x).Elem()
	_ = reflect.TypeOf(x).NumMethod()
	_ = reflect.TypeOf(x).PkgPath()
	_ = reflect.ValueOf(x).Int()
	_ = reflect.ValueOf(x).Interface()
	_ = reflect.ValueOf(&x).Elem()
	_ = reflect.ValueOf(x).CanSet()
}
