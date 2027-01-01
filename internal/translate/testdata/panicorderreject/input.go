// Package panicorderreject has operands that can panic before a call that need not return, in
// functions whose proof tolerates a panic. Go runs the call first (issue #1855).
package panicorderreject

import (
	"log"
	"os"
)

type P struct {
	n int
	s []int
}

//lean:heap
type N struct {
	next *N
	n    int
	s    []int
}

func (p P) Add(n int) int { return p.n + n }

func add(a, b int) int { return a + b }

//lean:requires false
func stop() int {
	os.Exit(8)
	return 1
}

// calls reaches stop.
//
//lean:requires false
func calls() int { return stop() }

//lean:requires false
func fatal() int {
	log.Fatal("no")
	return 1
}

// spin need not end if n is negative.
//
//lean:requires n >= 0
func spin(n int) int {
	//lean:decreases n
	//lean:invariant n >= 0
	for n != 0 {
		n--
	}
	return n
}

//lean:trusted
//lean:requires false
func trusted() int { return 1 }

// opaque reaches a function with no model of its body.
//
//lean:requires false
func opaque() int { return trusted() }

//lean:decreases n
//lean:requires n >= 0
func down(n int) int {
	if n == 0 {
		return 0
	}
	return down(n - 1)
}

// Recovers reads s[0] after the exit.
//
//lean:ensures r == 3
func Recovers(s []int) (r int) {
	//lean:ensures panicking() ==> r == 3
	//lean:ensures !panicking() ==> r == old(r)
	defer func() {
		if recover() != nil {
			r = 3
		}
	}()
	return add(s[0], stop())
}

//lean:on_panic true
func Receiver(p *P) int { return p.Add(stop()) }

//lean:on_panic true
func Operator(p *P) int { return p.n + calls() }

//lean:on_panic true
func Deref(p *int) int { return *p + fatal() }

//lean:on_panic true
func Divide(a, b int) int { return add(a/b, trusted()) }

//lean:may_panic
func Loop(s []int) int { return add(s[0], spin(-1)) }

//lean:on_panic true
func Literal(s []int) []int { return []int{s[0], stop()} }

//lean:on_panic true
func Fields(p *P) P { return P{n: p.n, s: []int{stop()}} }

//lean:on_panic true
func Values(p *P) (int, int) { return p.n, stop() }

//lean:on_panic true
func Assign(p *P) int {
	x, y := p.n, stop()
	return x + y
}

//lean:on_panic true
func Update(s []int) { s[0] += stop() }

//lean:on_panic true
func Index(p *P) int { return p.s[stop()] }

//lean:on_panic true
func Slice(p *P) int { return len(p.s[:stop()]) }

//lean:on_panic true
func FuncValue(s []int, f func() int) int { return s[0] + f() }

//lean:on_panic true
func Places(s, u []int) (x int) {
	s[u[0]], x = 1, stop()
	return x
}

// helper is accepted, and a function that tolerates a panic cannot use it.
//
//lean:requires false
func helper(s []int) int { return s[0] + stop() }

//lean:on_panic true
func Helper(s []int) int { return helper(s) }

//lean:on_panic true
func Opaque(p *P) int { return p.n + opaque() }

//lean:may_panic
func Recursive(p *P) int { return p.n + down(-1) }

//lean:on_panic true
func Spec(p *P) int {
	var x, y = p.n, stop()
	return x + y
}

//lean:on_panic true
func Node(p *N) { p.next.n = stop() }

//lean:on_panic true
func NodeElement(p *N) { p.next.s[0] = stop() }

// A wait is permitted, and //lean:on_panic does not permit an exit.
//
//lean:may_block
//lean:on_panic true
func Waits(s []int) int { return s[0] + stop() }
