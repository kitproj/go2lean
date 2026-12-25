// Package heaporderreject reads a field of a node and calls a function that writes
// the field, in one statement: Go does not say which is first (issue #1031).
package heaporderreject

type V struct{ v int }

//lean:heap
type P struct {
	n, k int
	next *P
	xs   []int
	in   V
}

func inc(p *P) int { p.n++; return p.n }

func up(p *P) int { return inc(p) + 1 }

func reset(p *P) int { *p = P{}; return 1 }

func grow(p *P) int { p.xs = []int{1, 2}; return 0 }

func inner(p *P) int { p.in.v++; return p.in.v }

func swap(p *P) int { p.next = nil; return 1 }

func add(a, b int) int { return a + b }

func Sum(p *P) int { return p.n + inc(p) }

func After(p *P) int { return inc(p) + p.n }

func Op(p *P) { p.n += inc(p) }

func Args(p *P) int { return add(p.n, inc(p)) }

func Through(p *P) int { return p.n + up(p) }

func Other(p, q *P) int { return q.n + inc(p) }

func Star(p *P) int { return p.k + reset(p) }

func Index(p *P) { p.xs[0] = grow(p) }

func Value(p *P) int { x := p.xs[inc(p)] + grow(p); return x }

func In(p *P) int { return p.in.v + inner(p) }

func Next(p *P) int { return p.next.k + swap(p) }

func Cond(p *P) int {
	if p.n == inc(p) {
		return 1
	}
	return 0
}

func Tuple(p *P) (int, int) {
	a, b := p.n, inc(p)
	return a, b
}

func Tag(p *P) int {
	switch p.n + inc(p) {
	case 1:
		return 1
	}
	return 0
}

func Side(p *P, b bool) bool { return b && p.n == inc(p) }

func Local(p *P) int {
	var a, b = inc(p), p.n
	return a - b
}

//lean:heap
type Q struct{ n int }

func bump(q *Q) int { q.n++; return q.n }

func Copy(q *Q) int { x, y := *q, bump(q); return x.n + y }
