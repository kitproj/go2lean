// Package heap is the Go side of the spike of a heap for marked types
// (issue #89, docs/design/shared-memory.md section 4): a doubly linked list
// and an LRU cache that keeps its nodes in a map and in the list.
//
// go2lean does not translate this package: //lean:heap is level 2 of the
// design, and the translator does not have it yet (#90). The Lean next to
// it is written by hand, in the form that the translator would make:
// heap_model.lean (in place of heap_gen.lean), heap_verify.lean (in place
// of heap_proofs.lean) and heap_diff.lean (the Lean side of the
// differential test in diff_test.go).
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

// LRU is a least-recently-used cache. Each entry is a node, in the map by
// its key and in the list: the most recently used entry is at the front.
//
//lean:heap
type LRU struct {
	cap   int
	items map[int]*Node
	order *List
}

// NewLRU makes an empty cache for at most capacity entries.
func NewLRU(capacity int) *LRU {
	return &LRU{cap: capacity, items: map[int]*Node{}, order: NewList()}
}

// Get gives the value for k, and makes it the most recently used entry.
func (c *LRU) Get(k int) (int, bool) {
	n, ok := c.items[k]
	if !ok {
		return 0, false
	}
	c.order.Remove(n)
	c.order.PushFront(n)
	return n.Val, true
}

// Put sets the value for k, and makes it the most recently used entry. If
// the cache is full and has no entry for k, it removes the least recently
// used entry.
func (c *LRU) Put(k, v int) {
	if n, ok := c.items[k]; ok {
		n.Val = v
		c.order.Remove(n)
		c.order.PushFront(n)
		return
	}
	if c.order.n == c.cap {
		t := c.order.tail
		c.order.Remove(t)
		delete(c.items, t.Key)
	}
	n := &Node{Key: k, Val: v}
	c.items[k] = n
	c.order.PushFront(n)
}

// Len is the number of entries.
func (c *LRU) Len() int {
	return c.order.n
}
