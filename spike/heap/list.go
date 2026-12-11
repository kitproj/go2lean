// Package heap is the Go side of the spike of a heap for marked types
// (issue #89, docs/design/shared-memory.md section 4): a doubly linked list
// and an LRU cache that keeps its nodes in a map and in the list.
//
// go2lean translates this package (#90): heap_translated.lean is the
// output of the translator, and model_test.go checks that it is up to date
// (GO2LEAN_UPDATE=1 writes it). heap_model.lean adds the contracts, and the
// proofs in heap_verify.lean are about the translated code. heap_diff.lean
// is the Lean side of the differential test in diff_test.go.
package heap

// Node is a node of a doubly linked list.
//
//lean:heap
type Node struct {
	Key, Val   int
	prev, next *Node
}

// List is a doubly linked list with its length.
//
//lean:heap
type List struct {
	head, tail *Node
	n          int
}

// NewList makes an empty list.
func NewList() *List {
	return &List{}
}

// PushFront puts n, a node that is in no list, at the front of l.
func (l *List) PushFront(n *Node) {
	n.prev = nil
	n.next = l.head
	if l.head != nil {
		l.head.prev = n
	} else {
		l.tail = n
	}
	l.head = n
	l.n++
}

// Remove takes n, a node of l, out of l.
func (l *List) Remove(n *Node) {
	if n.prev != nil {
		n.prev.next = n.next
	} else {
		l.head = n.next
	}
	if n.next != nil {
		n.next.prev = n.prev
	} else {
		l.tail = n.prev
	}
	n.prev = nil
	n.next = nil
	l.n--
}

// Keys walks the list from the front and gives the keys.
func (l *List) Keys() []int {
	var out []int
	//lean:decreases length(p)
	for p := l.head; p != nil; p = p.next {
		out = append(out, p.Key)
	}
	return out
}
