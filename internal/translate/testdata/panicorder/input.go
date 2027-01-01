// Package panicorder has operands that can panic, and calls in the same expression, that the
// model does in the order of Go, or where the order makes no difference (issue #1855).
package panicorder

import "os"

type P struct {
	n int
	s []int
}

func (p *P) Get(n int) int { return n }

//lean:heap
type N struct{ n int }

type I interface{ M(n int) int }

type T struct{}

func (T) M(n int) int { return n }

func add(a, b int) int { return a + b }

func inc(n int) int { return n + 1 }

func sum(s []int) int {
	n := 0
	for _, v := range s {
		n += v
	}
	return n
}

//lean:requires false
func stop() int {
	os.Exit(8)
	return 1
}

// The call returns or panics, so the function panics in each order.
//
//lean:on_panic true
func Returns(p *P) int { return add(p.n, sum(p.s)) + p.s[inc(1)] }

// Go does these in the order of the model.
//
//lean:on_panic true
func Same(p *P, s []int) int {
	if s[0] == 1 && stop() == 2 {
		return add(inc(s[0]), stop())
	}
	s[0] = stop()
	p.n = stop()
	p.s[1] = stop()
	if p.Get(stop()) == 1 {
		return 2
	}
	return s[stop()]
}

// Before the panic, in a statement of its own.
//
//lean:on_panic true
func Split(p *P) int {
	n := p.n
	return n + stop()
}

// Default has a proof that the operand does not panic.
//
//lean:requires false
func Default(s []int) int { return s[0] + stop() }

//lean:may_panic
func Uses(p *P) int { return p.n + sum(p.s) }

// Go and the model do the call before they look for the method.
//
//lean:on_panic true
func Interface(i I) int { return i.M(stop()) }

//lean:on_panic true
func Node(p *N) { p.n = stop() }
