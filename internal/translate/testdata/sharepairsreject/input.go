// Package sharepairsreject has writes to memory that has two names, where
// both names come from a third one (issue #913). In Go each write is seen
// through both names; the model has two copies.
package sharepairsreject

type T struct{ s []int }

type P struct{ a, b []int }

type N struct{ n int }

func two() (a, b []int) {
	s := make([]int, 1)
	return s, s
}

func Results() int {
	s, t := two()
	s[0] = 5
	return t[0]
}

func inStruct() ([]int, T) {
	s := make([]int, 1)
	return s, T{s}
}

func InStruct() int {
	s, t := inStruct()
	s[0] = 5
	return t.s[0]
}

func sub() ([]int, []int) {
	s := make([]int, 2)
	return s, s[:1]
}

func SubSlice() int {
	s, t := sub()
	s[0] = 5
	return t[0]
}

func parts() ([]int, []int) {
	s := make([]int, 2)
	return s[:1], s[1:]
}

// Append writes the memory of the other part.
func Append() int {
	s, t := parts()
	s = append(s, 5)
	return t[0] + len(s)
}

func fields() P {
	s := make([]int, 1)
	return P{s, s}
}

func Fields() int {
	p := fields()
	p.a[0] = 5
	return p.b[0]
}

func pointers() (*N, *N) {
	s := &N{}
	return s, s
}

func Pointers() int {
	s, t := pointers()
	s.n = 5
	return t.n
}

func maps() (map[int]int, map[int]int) {
	m := map[int]int{}
	return m, m
}

func Maps() int {
	s, t := maps()
	s[1] = 5
	return t[1]
}

func dup(s []int) ([]int, []int) { return s, s }

func Argument() int {
	s, t := dup(make([]int, 1))
	s[0] = 5
	return t[0]
}

func through() ([]int, []int) {
	a, b := two()
	return b, a
}

func Through() int {
	s, t := through()
	s[0] = 5
	return t[0]
}

func id(s []int) []int { return s }

func ids() ([]int, []int) {
	s := make([]int, 1)
	return id(s), id(s)
}

func Ids() int {
	s, t := ids()
	s[0] = 5
	return t[0]
}

func Locals() int {
	v := make([]int, 1)
	s, t := v, v
	s[0] = 5
	return t[0]
}

func Literal() int {
	v := make([]int, 1)
	p := P{v, v}
	p.a[0] = 5
	return p.b[0]
}

func Elements() int {
	v := make([]int, 1)
	p := [][]int{v, v}
	p[0][0] = 5
	return p[1][0]
}

func table() [][]int {
	v := make([]int, 1)
	var out [][]int
	//lean:invariant true
	for range 2 {
		out = append(out, v)
	}
	return out
}

func Table() int {
	p := table()
	p[0][0] = 5
	return p[1][0]
}

func set(p *P) {
	v := make([]int, 1)
	p.a, p.b = v, v
}

func Set() int {
	p := &P{}
	set(p)
	p.a[0] = 5
	return p.b[0]
}

func Loop() int {
	s, t := two()
	n := 0
	//lean:invariant true
	//lean:decreases 2 - i
	for i := 0; i < 2; i++ {
		n += t[0]
		s[0] = 5
	}
	return n
}

func bump(s []int) int {
	s[0]++
	return s[0]
}

func Call() int {
	s, t := two()
	n := bump(s)
	return n + t[0]
}

func pair2(s, t []int) int {
	s[0] = 5
	return t[0]
}

func Arguments() int {
	s, t := two()
	return pair2(s, t)
}

func reader() ([]int, func() int) {
	s := make([]int, 1)
	return s, func() int { return s[0] }
}

func Captured() int {
	s, f := reader()
	s[0] = 5
	return f()
}

type stack[T any] struct{ items []T }

func (s *stack[T]) push(v T) { s.items = append(s.items, v) }

func Generic() int {
	s := &stack[[]int]{}
	v := []int{1}
	s.push(v)
	s.push(v)
	s.items[0][0] = 5
	return s.items[1][0]
}

func GenericArg() int {
	s := &stack[[]int]{}
	v := []int{1}
	s.push(v)
	v[0] = 5
	return s.items[0][0]
}

func setAll(xs ...[]int) { xs[0][0] = 5 }

// Variadic: the caller sees the write behind an argument.
func Variadic() int {
	s := make([]int, 1)
	setAll(s)
	return s[0]
}

type twin interface{ Twin() ([]int, []int) }

type own struct{ n int }

func (o own) Twin() ([]int, []int) {
	s := make([]int, o.n)
	return s, s
}

func Interface(t twin) int {
	a, b := t.Twin()
	a[0] = 5
	return b[0]
}

func apply(f func() ([]int, []int)) int {
	a, b := f()
	a[0] = 5
	return b[0]
}

func Value() int { return apply(two) }

func FuncLit() int {
	return apply(func() ([]int, []int) {
		s := make([]int, 1)
		return s, s
	})
}
