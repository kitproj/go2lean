// Package cycleok has stores of a node beside another name of it, which make no cycle (issue
// #1877). See cyclereject.
package cycleok

type T struct {
	next *T
	l, r *T
	k    int
}

func Push(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	c := &T{next: b}
	return c.next.next.next == nil
}

func Link(x int) bool {
	a := &T{k: 1}
	b := &T{k: 2}
	a.next = b
	return a.next.next == nil
}

func Unlink(x int) bool {
	a := &T{k: 1, next: &T{next: &T{k: 4}}}
	a.next = a.next.next
	return a.next.k == 4
}

func Two(x int) bool {
	a := &T{k: 1}
	b := &T{next: &T{k: 3}}
	a.next = b
	a.l = &T{k: x}
	return a.next.next.next == nil
}

func Ins(x int) bool {
	a := &T{k: 1, next: &T{k: 2}}
	b := &T{next: a.next}
	a.next = b
	return a.next.next.k == 2
}

func Below(x int) bool {
	a := &T{k: 1, next: &T{next: &T{k: 7}}}
	b := &T{next: a}
	a.next = b.next.next.next
	return a.next.k == 7
}

func Side(x int) bool {
	a := &T{k: 1}
	b := &T{next: a, l: &T{k: 5}}
	a.next = b.l
	return a.next.k == 5
}

func K(x int) bool {
	a := &T{k: 1}
	b := &T{next: a, k: 9}
	a.k = b.k
	return a.k == 9
}

func Append(x int) bool {
	a := &T{k: 1}
	h := &T{next: a}
	h = &T{next: h, l: &T{k: 3}}
	return h.next.next.k == 1
}
