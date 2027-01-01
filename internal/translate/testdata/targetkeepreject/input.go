// Package targetkeepreject has assignments of two or more values where one target keeps a slice,
// a map or a pointer, and another target writes the memory of that value (issue #1887).
package targetkeepreject

type T struct {
	next, l *T
	k       int
}

type S struct{ s []int }

func id(t *T) *T { return t }

func K1(x int) bool {
	a, c := &T{}, &T{k: 3}
	a.next, c.k = c, 9
	return a.next.k == 3
}

func K2(x int) bool {
	a, c := &T{}, &T{k: 3}
	c.k, a.next = 9, c
	return a.next.k == 3
}

func K3(x int) bool {
	s := []int{1, 2}
	var r []int
	r, s[0] = s, 7
	return r[0] == 1
}

func K4(x int) bool {
	s := []int{1, 2}
	var r []int
	s[0], r = 7, s
	return r[0] == 1
}

func K5(x int) bool {
	s := []int{1, 2}
	var w S
	w.s, s[0] = s, 7
	return w.s[0] == 1
}

func K6(x int) bool {
	m := map[int]int{}
	var r map[int]int
	r, m[1] = m, 7
	return r[1] == 0
}

func K7(x int) bool {
	var a *T
	c := &T{k: 3}
	a, c.k = c, 9
	return a.k == 3
}

func K8(x int) bool {
	a, c := &T{}, &T{k: 3}
	a.next, c.next = c, &T{k: 5}
	return a.next.next == nil
}

func K9(x int) bool {
	a, c := &T{}, &T{k: 3}
	a.next, c.k = id(c), 9
	return a.next.k == 3
}

func K10(x int) bool {
	a, c := &T{}, &T{k: 3}
	a.next, c.k = &T{next: c}, 9
	return a.next.next.k == 3
}

func K11(x int) bool {
	xs := make([]*T, 1)
	c := &T{k: 3}
	xs[0], c.k = c, 9
	return xs[0].k == 3
}

func K12(x int) bool {
	var ar [2]*T
	c := &T{k: 3}
	ar[0], c.k = c, 9
	return ar[0].k == 3
}

func K13(x int) bool {
	a, c := &T{}, &T{k: 3}
	d := c
	a.next, d.k = c, 9
	return a.next.k == 3
}

func K14(x int) bool {
	a, c := &T{}, &T{k: 3}
	d := &T{l: c}
	a.next, c.k = d, 9
	return a.next.l.k == 3
}

func K15(x int) bool {
	a, c := &T{}, &T{k: 3, l: &T{k: 3}}
	a.next, c.l.k = c, 9
	return a.next.l.k == 3
}

func K16(x int) bool {
	a, c := &T{}, &T{k: 3, l: &T{k: 3}}
	a.next, c.l.k = c.l, 9
	return a.next.k == 3
}

func K22(x int) bool {
	c := &T{k: 3, l: &T{k: 4}}
	y := T{}
	y, c.l.k = *c, 9
	return y.l.k == 4
}

func K24(x int) bool {
	a, c := &T{}, &T{k: 3}
	f := func() *T { return c }
	a.next, c.k = f(), 9
	return a.next.k == 3
}

func K26(x int) bool {
	s := [][]int{{1}, {2}}
	var r []int
	r, s[0][0] = s[0], 7
	return r[0] == 1
}

func K28(x int) bool {
	a, c := &T{}, &T{k: 3}
	var ok bool
	a.next, c.k, ok = c, 9, true
	return ok && a.next.k == 3
}
