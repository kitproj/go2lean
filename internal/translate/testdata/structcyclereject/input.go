// Package structcyclereject has structs that contain each other, which Lean cannot define.
package structcyclereject

// A pointer each way.
type list struct {
	root *entry
	n    int
}

type entry struct {
	list *list
	v    int
}

func (l *list) Len() int { return l.n }

func (e *entry) Val() int { return e.v }

// A value one way.
type owner struct{ in part }

type part struct {
	of *owner
	v  int
}

func (p part) Val() int { return p.v }

// Three types.
type a struct{ b *b }
type b struct{ c *c }
type c struct {
	a *a
	v int
}

func (x c) Val() int { return x.v }

// Generic types, as in hashicorp/golang-lru.
type lru[K comparable, V any] struct {
	root node[K, V]
	n    int
}

type node[K comparable, V any] struct {
	next *node[K, V]
	in   *lru[K, V]
	key  K
	val  V
}

func (l *lru[K, V]) Len() int { return l.n }

// outer leads to a cycle and is not in it: only the cycle has the error.
type outer struct {
	l list
	v int
}

func (o outer) Val() int { return o.v }

// The way back is in a slice, an array, a map, a function, a named type or a type argument.
type viaSlice struct{ p *slicer }
type slicer struct{ kids []viaSlice }
type viaArray struct{ p *arrayer }
type arrayer struct{ kids [2]viaArray }
type viaKey struct{ p *keyer }
type keyer struct{ m map[viaKey]int }
type viaElem struct{ p *elemer }
type elemer struct{ m map[int]viaElem }
type viaParam struct{ p *paramer }
type paramer struct{ f func(viaParam) int }
type viaResult struct{ p *resulter }
type resulter struct{ f func() viaResult }
type viaNamed struct{ p *nameder }
type nameder struct{ kids nameds }
type nameds []viaNamed
type box[T any] struct{ v T }
type viaArg struct{ b box[argued] }
type argued struct{ p *viaArg }

func Via(a viaSlice, b viaArray, c viaKey, d viaElem, e viaParam, f viaResult, g viaNamed, h viaArg) int {
	return 1
}

// A generic struct that names itself with other type arguments (issue #1816).
type other[X any] struct {
	next *other[int]
	v    X
}

func (x other[X]) Val() X { return x.v }

type swap[K, V any] struct {
	next *swap[V, K]
	k    K
	v    V
}

func (x swap[K, V]) Val() V { return x.v }

type half[K, V any] struct {
	next *half[K, int]
	k    K
	v    V
}

func (x half[K, V]) Val() V { return x.v }

// The address of a marked struct names it, if it has no tag of its own.
//
//lean:heap
type marked[X any] struct {
	next *marked[int]
	v    X
}
