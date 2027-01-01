// Package copypart copies a part of a slice whose elements can hold memory, and compares with Go
// (TestNilStructDefer).
package copypart

type T struct{ xs []int8 }

//lean:may_panic
func Any(a, b int8, s string, i, j int) (any, any, int) {
	src := []any{a, s, b}
	r := make([]any, 2)
	n := copy(r, src[i:j])
	return r[0], r[1], n
}

//lean:may_panic
func Structs(x, y []int8, i int) (int, int, int) {
	src := []T{{x}, {y}, {nil}}
	r := make([]T, 2)
	n := copy(r[1:], src[i:])
	return n, len(r[0].xs), len(r[1].xs)
}

func tail[E any](a []E, i int) []E { r := make([]E, len(a)); copy(r, a[i:]); return r }

//lean:may_panic
func Generic(x, y []int8, i int) int {
	r := tail([]T{{x}, {y}}, i)
	return len(r[0].xs)*10 + len(r[1].xs)
}
