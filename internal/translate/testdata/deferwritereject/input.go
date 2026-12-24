// Package deferwritereject writes memory that a deferred call reads: in Go the
// call sees the write (issue #971).
package deferwritereject

type P struct {
	x    int
	next *P
}

type T struct {
	n  int
	xs []int
}

func see(s []int) {
	if len(s) > 0 && s[0] == 9 {
		panic("nine")
	}
}

func seep(p *P) {
	if p != nil && p.x == 9 {
		panic("nine")
	}
}

func seem(m map[string]int) {
	if m["a"] == 9 {
		panic("nine")
	}
}

func (t *T) Big() {
	if t.n == 9 {
		panic("nine")
	}
}

func (t *T) set(n int) { t.n = n }

func (t T) Head() { see(t.xs) }

func Nested(s []int, a bool) int {
	if a {
		defer see(s)
	}
	s[0] = 9
	return 1
}

func Top(s []int) int {
	defer see(s)
	s[0] = 9
	return 1
}

func Ptr() int {
	p := &P{}
	if p.x == 0 {
		defer seep(p)
	}
	p.x = 9
	return 1
}

func Next(p *P) int {
	defer seep(p)
	if p != nil && p.next != nil {
		p.next.x++
	}
	return 1
}

func Map(m map[string]int) int {
	defer seem(m)
	m["a"] = 9
	return 1
}

func Delete(m map[string]int) int {
	defer seem(m)
	delete(m, "a")
	return 1
}

func Receiver() int {
	t := T{}
	defer t.Big()
	t.n = 9
	return 1
}

func Method() int {
	t := T{}
	defer t.Big()
	t.set(9)
	return 1
}

func Value() int {
	t := T{xs: []int{1}}
	defer t.Head()
	t.xs[0] = 9
	return 1
}

func Array() int {
	a := [2]int{1, 2}
	defer see(a[:])
	a[0] = 9
	return 1
}

func Append(s []int) int {
	defer see(s)
	t := s[:0]
	t = append(t, 9)
	return len(t)
}

func Alias(p *P) int {
	if p == nil {
		return 0
	}
	defer seep(p)
	q := p
	q.x = 9
	return 1
}

func Loop(s []int) int {
	defer see(s)
	for i := range s {
		s[i] = 9
	}
	return 1
}

func Goto(s []int) int {
	i := 0
again:
	if i > 0 {
		s[0] = 9
		return 1
	}
	i++
	goto again
	defer see(s)
	return 2
}

func InReturn(s []int) int {
	defer see(s)
	return copy(s, []int{9})
}

func pair() (int, string) { return 1, "a" }

func use(x int, s string) {}

func Multi() int {
	defer use(pair())
	return 1
}
