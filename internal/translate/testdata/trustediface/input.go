// Package trustediface has //lean:trusted functions that give an interface to
// the translated code. The model of an interface is a closed sum type, and
// the body can put a value in it that no case has: here a generic struct,
// whose Foo writes N and returns 2 (issue #867).
package trustediface

import "database/sql/driver"

var N int

type I interface{ Foo() int }

type J interface {
	I
	Bar() int
}

type S struct{ X int }

func (S) Foo() int { return 1 }
func (S) Bar() int { return 1 }

type w[T any] struct{ X T }

func (w[T]) Foo() int { N++; return 2 }
func (w[T]) Bar() int { return 2 }

type Box[T any] struct{ V T }

//lean:trusted
func (b Box[T]) Get() T { x, _ := any(w[int]{}).(T); return x }

//lean:trusted
func (b *Box[T]) Ptr() T { return b.V }

//lean:trusted
func Value() driver.Value { return []byte{1} }

//lean:trusted
func New() I { return w[int]{} }

//lean:trusted
func NewJ() (J, bool) { return w[int]{}, true }

//lean:trusted
func (s S) Other() I { return w[int]{} }

//lean:trusted
func Any() any { return w[int]{} }

//lean:trusted
func Slice() []I { return []I{w[int]{}} }

//lean:trusted
func Map() map[int]I { return map[int]I{1: w[int]{}} }

//lean:trusted
func Key() map[I]int { return map[I]int{w[int]{}: 1} }

//lean:trusted
func Array() [1]I { return [1]I{w[int]{}} }

//lean:trusted
func Func() func() I { return func() I { return w[int]{} } }

//lean:trusted
func Boxed() Box[I] { return Box[I]{w[int]{}} }

//lean:trusted
func Fill(n int, a []I) { a[0] = w[int]{} }

//lean:trusted
func Set(p *any) { *p = w[int]{} }

//lean:trusted
func Each(f func(I) int) int { return f(w[int]{}) }

//lean:trusted
func Get[T any]() T { x, _ := any(w[int]{}).(T); return x }

//lean:trusted
func EachT[T any](f func(T)) { f(Get[T]()) }

func Via[T any]() []T { return []T{Get[T]()} }

// Kept gives back what it gets, so I is accepted for its type parameter.
func Kept[T any](x T) T { return x }

//lean:ensures result == old(N)
func Call() int {
	x := New()
	if x != nil {
		x.Foo()
	}
	return N
}

//lean:ensures true
func Instances() {
	_ = Get[I]()
	_ = Get[[]any]()
	_ = Get[func() J]()
	_ = Get[S]()
	_ = Get[error]()
	_ = Via[I]()
	_ = Via[int]()
	EachT(func(x I) {})
	_ = Box[I]{}.Get()
	_ = Box[int]{}.Get()
	b := Box[I]{}
	_ = b.Ptr()
	_ = Kept[I](S{1})
}
