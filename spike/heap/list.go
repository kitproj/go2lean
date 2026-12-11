// Package heap is the Go side of the spike of a heap for marked types
// (issue #89, docs/design/shared-memory.md section 4): a doubly linked list
// and an LRU cache that keeps its nodes in a map and in the list.
//
// go2lean translates this package (#90): heap_translated.lean is the
// output of the translator, with the contracts of the //lean: comments, and
// model_test.go checks that it is up to date (GO2LEAN_UPDATE=1 writes it).
// The functions with //lean:def are definitions for the contracts: their
// Lean bodies are in the comments, and go2lean does not translate their Go
// bodies. heap_verify.lean proves the translated contracts. heap_diff.lean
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

// nodes are the nodes of l, from the front: the nodes from l.head along
// next.
//
//lean:def h.heapNode.reach Node.next (Heap.at! h l).head
func (l *List) nodes() []*Node {
	var out []*Node
	for p := l.head; p != nil; p = p.next {
		out = append(out, p)
	}
	return out
}

// ok tells if l is a doubly linked list of nodes in use, each one time,
// with its tail and its length.
//
//lean:def h.heapNode.dlist Node.next Node.prev (Heap.at! h l).head none ∧
//lean:def   (Heap.at! h l).tail = (List.nodes h l).getLast? ∧
//lean:def   (Heap.at! h l).n.toInt = (List.nodes h l).length
func (l *List) ok() bool {
	var prev *Node
	n := 0
	for p := l.head; p != nil; p = p.next {
		if p.prev != prev {
			return false
		}
		prev = p
		n++
	}
	return l.tail == prev && l.n == n
}

// has tells if l is a list (ok) of the nodes ns.
//
//lean:def List.ok h l ∧ List.nodes h l = ns
func (l *List) has(ns []*Node) bool {
	got := l.nodes()
	if !l.ok() || len(got) != len(ns) {
		return false
	}
	for i := range ns {
		if got[i] != ns[i] {
			return false
		}
	}
	return true
}

// valid tells if l is a list in the heap: not nil.
//
//lean:def ∃ r, l = some r ∧ h.heapList.valid r
func (l *List) valid() bool { return l != nil }

// valid tells if n is a node in the heap: not nil.
//
//lean:def ∃ r, n = some r ∧ h.heapNode.valid r
func (n *Node) valid() bool { return n != nil }

// contains tells if n is a node of l.
//
//lean:def ∃ r, n = some r ∧ r ∈ List.nodes h l
func (l *List) contains(n *Node) bool {
	for _, p := range l.nodes() {
		if p == n {
			return true
		}
	}
	return false
}

// cons is the list n, ns.
//
//lean:def n.toList ++ ns
func cons(n *Node, ns []*Node) []*Node { return append([]*Node{n}, ns...) }

// without is ns without n.
//
//lean:def match n with
//lean:def   | some r => ns.erase r
//lean:def   | none => ns
func without(ns []*Node, n *Node) []*Node {
	var out []*Node
	for i, p := range ns {
		if p == n {
			return append(append(out, ns[:i]...), ns[i+1:]...)
		}
	}
	return ns
}

// walked tells, for a walk along l that is at p, that out has the keys of
// the nodes before p, and p is the node after them.
//
//lean:def out.size + h.heapNode.length Node.next p = (List.nodes h l).length ∧
//lean:def   h.heapNode.reach Node.next p = (List.nodes h l).drop out.size ∧
//lean:def   (∀ i : Nat, i < out.size → out.at! i = (h.heapNode.read (List.nodes h l)[i]!).Key)
func (l *List) walked(out []int, p *Node) bool {
	ns := l.nodes()
	if len(out) > len(ns) || (len(out) < len(ns) && ns[len(out)] != p) || (len(out) == len(ns) && p != nil) {
		return false
	}
	for i, k := range out {
		if ns[i].Key != k {
			return false
		}
	}
	return true
}

// keysAre tells if ks are the keys of the nodes of l, from the front.
//
//lean:def ks.size = (List.nodes h l).length ∧
//lean:def   ∀ i : Nat, i < ks.size → ks.at! i = (h.heapNode.read (List.nodes h l)[i]!).Key
func (l *List) keysAre(ks []int) bool { return l.walked(ks, nil) }

// NewList makes an empty list.
//
//lean:ensures result.valid() && result.has(nil)
func NewList() *List {
	return &List{}
}

// PushFront puts n, a node that is in no list, at the front of l.
//
//lean:requires l.valid() && n.valid() && l.ok() && !l.contains(n)
//lean:requires len(l.nodes()) < 9223372036854775807
//lean:ensures l.has(cons(n, old(l.nodes())))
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
//
//lean:requires l.valid() && l.ok() && l.contains(n)
//lean:ensures l.has(without(old(l.nodes()), n))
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
//
//lean:requires l.valid() && l.ok()
//lean:ensures l.keysAre(result)
func (l *List) Keys() []int {
	var out []int
	//lean:invariant l.walked(out, p)
	//lean:decreases length(p)
	for p := l.head; p != nil; p = p.next {
		out = append(out, p.Key)
	}
	return out
}
