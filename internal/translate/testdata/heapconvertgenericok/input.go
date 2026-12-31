// Package heapconvertgenericok converts a pointer to a node of a generic //lean:heap type in
// code that go2lean leaves out, and the node stays in one store (issue #1730).
package heapconvertgenericok

//lean:heap
type node[T any] struct {
	value T
	next  *node[T]
}

// These have other fields than node: other names, and fewer fields.
//
//lean:heap
type owner[T any] struct{ first, last *node[T] }

//lean:heap
type cell[T any] struct{ value *node[T] }

// List is another name for one instance, as FreeList of google/btree is.
type List node[int]

func set[T any](n *node[T], v T) {
	if n != nil {
		n.value = v
	}
}

func own[T any](o *owner[T], n *node[T]) {
	if o != nil {
		o.first = n
	}
}

func put[T any](c *cell[T], v *node[T]) {
	if c != nil {
		c.value = v
	}
}

//lean:ensures true
func f(p *node[int], q *node[int64], o *owner[int], c *cell[int]) {
	set(p, 1)
	set(q, 2)
	own(o, p)
	put(c, p)
}

func (l *List) F(ch chan int) {
	<-ch
	f((*node[int])(l), nil, nil, nil)
}
