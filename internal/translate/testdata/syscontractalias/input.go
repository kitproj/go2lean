// Package input calls functions with a contract from a concurrent program,
// with arguments that can share memory (issue #1279).
package input

type box struct{ n, m int }

type node struct {
	n    int
	next *node
}

//lean:requires p != nil && q != nil
//lean:ensures *p == 1
func set(p, q *int) {
	*p = 1
	*q = 2
}

//lean:requires b != nil && p != nil
//lean:ensures b.n == 1
func (b *box) set(p *int) {
	b.n = 1
	*p = 2
}

//lean:requires a != nil && b != nil
//lean:ensures result == (a.n < b.n)
func less(a, b *box) bool { return a.n < b.n }

// No contract: it has a sequential model only because set2 calls it.
func swap(p, q *int) { *p, *q = *q, *p }

func set2() int {
	n, m := 1, 2
	swap(&n, &m)
	return n
}

func through(p, q *int) {
	set(p, q)
}

//lean:system
func Run() {
	n, m := 0, 0
	var b, c box
	p := &n
	set(&n, &m)     // two variables
	set(&b.n, &c.n) // two variables
	b.set(&n)       // two variables
	ok := less(&b, &b)
	_ = ok       // less writes nothing
	swap(&n, &n) // no contract
	set(&n, &n)
	set(p, &n)
	set(&b.n, &b.m)
	b.set(&b.n)
	through(&n, &n)
	done := make(chan bool)
	go func() {
		set(&n, &n)
		done <- true
	}()
	<-done
}
