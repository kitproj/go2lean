// Package heapinoutreject gives the address of a field of a node to a function that
// also reaches the field in another way: the function of the model has a copy (issue
// #1086).
package heapinoutreject

type C struct{ v, w int }

//lean:heap
type P struct {
	n, k int
	c    C
	next *P
	xs   []int
}

var g int

func read(x *int, q *P) int { *x = 9; return q.n }

func write(x *int, q *P) int { *x += 1; q.n = 40; return *x }

func deep(x *int, q *P) int { *x = 9; return read2(q) }

func read2(q *P) int { return q.n }

func whole(x *int, q *P) { *x = 9; *q = P{} }

func two(x, y *int) int { *x = 9; return *y }

func (c *C) part(q *P) { c.v = 1; q.c.w = 7 }

func move(c *C, q *P) { c.v = 5; q.next = &P{} }

func key(x *int, q *P) { *x = 5; q.k = 1 }

func state(x *int) { *x = 5; g = 1 }

func (c *C) eq(d *C) bool { c.v = 1; return d.v == 1 }

//lean:trusted
//lean:ensures true
func trusted(x *int, q *P) int { *x = 9; return 1 }

type box struct{ q *P }

func (b *box) in(x *int) int { *x = 9; return b.q.n }

//lean:ensures true
func Read(p *P) int { x := read(&p.n, p); return x }

//lean:ensures true
func Write(p *P) int { x := write(&p.n, p); return x }

//lean:ensures true
func Deep(p *P) int { x := deep(&p.n, p); return x }

//lean:ensures true
func Whole(p *P) { whole(&p.n, p) }

//lean:ensures true
func Two(p, q *P) int { x := two(&p.n, &q.n); return x }

//lean:ensures true
func Part(p *P) { p.c.part(p) }

//lean:ensures true
func Paren(p *P) { ((*p).c).part(p) }

//lean:ensures true
func Path(p *P) { move(&p.next.c, p) }

//lean:ensures true
func Index(p *P) { key(&p.xs[p.k], p) }

//lean:ensures true
func State(p *P) { state(&p.xs[g]) }

//lean:ensures true
func Local() int { a := []int{0, 0}; state(&a[g]); return a[0] }

//lean:ensures true
func Method(p, q *P) bool { x := p.c.eq(&q.c); return x }

//lean:ensures true
func Trusted(p *P) int { x := trusted(&p.n, p); return x }

//lean:ensures true
func Box(p *P) int { b := box{q: p}; x := b.in(&p.n); return x }

func many(x *int, ys ...*int) int { *x = 9; return *ys[len(ys)-1] }

//lean:ensures true
func Variadic(p, q *P) int { x := many(&p.n, &p.k, &q.n); return x }

type W[T any] struct{ v T }

func (w W[T]) state(x *int) { *x = 5; g = 1 }

//lean:ensures true
func Generic() int { a := []int{0, 0}; w := W[int]{}; w.state(&a[g]); return a[0] }

func (c *C) get(d *C) int { d.v = 1; return c.v }

// Receiver writes the argument and reads the receiver.
//
//lean:ensures true
func Receiver(p, q *P) int { x := p.c.get(&q.c); return x }
