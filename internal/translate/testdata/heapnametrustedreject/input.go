// Package heapnametrustedreject has trusted functions that give back the address of a place in a node: the
// model has a copy (issue #1095).
package heapnametrustedreject

type C struct{ v int }

func (c *C) me() *C { return c }

//lean:heap
type P struct {
	n int
	c C
	a [3]int
}

type box struct{ q *int }

func (b *box) Error() string { return "" }

func id(x *int) *int { return x }

func h(p *P) *int { return &p.n }

//lean:trusted
//lean:ensures true
func t1(p *P) *int { q := &p.n; return q }

//lean:trusted
//lean:ensures true
func t2(p *P) []int { return p.a[:] }

//lean:trusted
//lean:ensures true
func t3(p *P) *C { return p.c.me() }

//lean:trusted
//lean:ensures true
func t4(p *P) box { return box{&p.n} }

//lean:trusted
//lean:ensures true
func t5(p *P) (r *int) { r = &p.n; return }

//lean:trusted
//lean:ensures true
func t6(p *P) *C { return &p.c }

//lean:trusted
//lean:ensures true
func t7(p *P) *int { return h(p) }

//lean:trusted
//lean:ensures true
func t8(p *P, b *box) { b.q = &p.n }

//lean:trusted
//lean:ensures true
func t9(p *P) *int { return id(&p.n) }

//lean:trusted
//lean:ensures true
func t10(p *P) error { return &box{&p.n} }

//lean:trusted
//lean:ensures true
func t11(p *P) { x := &p.n; go func() { *x = 5 }() }
