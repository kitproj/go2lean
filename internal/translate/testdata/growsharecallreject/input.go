// Package growsharecallreject calls a function that appends to memory with a
// second name through an interface, a type parameter, a function of the
// standard library or a method value (issue #980).
package growsharecallreject

import (
	"maps"
	"slices"
	"sort"
)

type P struct{ a, b []int }

type G interface{ grow() int }

func push[T any](s []T, v T) []T { return append(s, v) }

func (p P) grow() int { p.a = append(p.a, 5); return len(p.a) }

func length(s []int) int { s = push(s, 5); return len(s) }

func two() ([]int, []int) {
	s := []int{1}
	return s, s[:0]
}

func Iface() int {
	x, y := two()
	var g G = P{a: y}
	n := g.grow()
	return x[0]*10 + n
}

func use(g G) int { return g.grow() }

func IfaceArg() int {
	x, y := two()
	n := use(P{a: y})
	return x[0]*10 + n
}

func IfaceCut() int {
	p := P{a: []int{1}}
	b := p.a
	p.a = p.a[:0]
	var g G = p
	n := g.grow()
	return b[0]*10 + n
}

func inIface(y []int) int {
	gs := []G{P{a: y}}
	return gs[0].grow()
}

func IfaceElem() int {
	x, y := two()
	n := inIface(y)
	return x[0]*10 + n
}

func inStore(y []int) int {
	var gs [1]G
	gs[0] = P{a: y}
	return gs[0].grow()
}

func IfaceStore() int {
	x, y := two()
	n := inStore(y)
	return x[0]*10 + n
}

func inAppend(y []int) int {
	gs := []G{}
	gs = append(gs, P{a: y})
	return gs[0].grow()
}

func IfaceAppend() int {
	x, y := two()
	n := inAppend(y)
	return x[0]*10 + n
}

func apply[T any](v T, f func(T) int) int { return f(v) }

func Param() int {
	x, y := two()
	n := apply(y, length)
	return x[0]*10 + n
}

func applyIn[T any](v T, f func(T) int) int {
	var a [1]T
	a[0] = v
	return f(a[0])
}

func ParamStore() int {
	x, y := two()
	n := applyIn(y, length)
	return x[0]*10 + n
}

func wrap[T any](v T) T {
	var a [1]T
	a[0] = v
	return a[0]
}

func wrapped(y []int) int { return length(wrap(y)) }

func ParamResult() int {
	x, y := two()
	n := wrapped(y)
	return x[0]*10 + n
}

func Library() int {
	x, y := two()
	n := slices.IndexFunc([]P{{a: y}}, func(p P) bool { return p.grow() > 0 })
	return x[0]*10 + n
}

func big(p P) bool { return p.grow() > 0 }

func LibraryName() int {
	x, y := two()
	n := slices.IndexFunc([]P{{a: y}}, big)
	return x[0]*10 + n
}

func LibraryVar(f func(P) bool) int {
	x, y := two()
	n := slices.IndexFunc([]P{{a: y}}, f)
	return x[0]*10 + n
}

func LibraryRows() int {
	x, y := two()
	n := slices.IndexFunc([][]int{y}, func(s []int) bool { return length(s) > 0 })
	return x[0]*10 + n
}

func LibraryMap() int {
	x, y := two()
	m := map[string]P{"a": {a: y}}
	if slices.ContainsFunc([]map[string]P{m}, func(m map[string]P) bool { return m["a"].grow() > 0 }) {
		return x[0]
	}
	return 9
}

// cutBig writes the elements of p.a.
func cutBig(p P) bool {
	p.a = p.a[:0]
	return p.grow() > 0
}

func LibraryCut() int {
	ps := []P{{a: []int{1}}}
	b := ps[0].a
	slices.IndexFunc(ps, cutBig)
	return b[0]
}

type byLen []P

func (s byLen) Len() int           { return len(s) }
func (s byLen) Swap(i, j int)      { s[i], s[j] = s[j], s[i] }
func (s byLen) Less(i, j int) bool { return s[i].grow() < s[j].grow() }

func Sorted() int {
	x, y := two()
	ps := []P{{a: y}, {}}
	if sort.IsSorted(byLen(ps)) {
		return x[0]
	}
	return 9
}

func MethodValue() int {
	x, y := two()
	p := P{a: y}
	f := p.grow
	n := f()
	return x[0]*10 + n
}

func run(f func() int) int { return f() }

func MethodValueArg() int {
	x, y := two()
	p := P{a: y}
	n := run(p.grow)
	return x[0]*10 + n
}

func applyArray(f func([2][]int) int, a [2][]int) int { return f(a) }

func Array() int {
	x, y := two()
	n := applyArray(func(a [2][]int) int { return length(a[0]) }, [2][]int{y, nil})
	return x[0]*10 + n
}

func LibraryMapValues() int {
	x, y := two()
	m := map[string]P{"a": {a: y}}
	if maps.EqualFunc(m, m, func(p, q P) bool { return p.grow() == q.grow() }) {
		return x[0]
	}
	return 9
}

type ints []int

func (s ints) Len() int           { return length(s) }
func (s ints) Swap(i, j int)      { s[i], s[j] = s[j], s[i] }
func (s ints) Less(i, j int) bool { return s[i] < s[j] }

// SortedLen: a method of the slice gets the slice itself.
func SortedLen() int {
	x, y := two()
	if sort.IsSorted(ints(y)) {
		return x[0]
	}
	return 9
}

func inLiteral(g G) int {
	gs := []G{g}
	return gs[0].grow()
}

func IfaceLiteral() int {
	x, y := two()
	n := inLiteral(P{a: y})
	return x[0]*10 + n
}

func inAppendValue(g G) int {
	gs := []G{}
	gs = append(gs, g)
	return gs[0].grow()
}

func IfaceAppendValue() int {
	x, y := two()
	n := inAppendValue(P{a: y})
	return x[0]*10 + n
}
