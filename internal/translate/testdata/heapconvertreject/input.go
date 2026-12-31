// Package heapconvertreject has code that go2lean leaves out and that gives a //lean:heap
// node a second name of another type (issue #1730).
package heapconvertreject

//lean:heap
type a struct{ n int }

//lean:heap
type b struct{ n int }

// f is true in the model for each p and q: they are in two stores.
//
//lean:requires p != nil && q != nil
//lean:ensures r == 1
func f(p *a, q *b) (r int) {
	p.n = 1
	q.n = 2
	return p.n
}

func F() int {
	p := &a{}
	return f(p, (*b)(p))
}

//lean:heap
type c struct{ s, t string }

//lean:heap
type c2 struct{ s, t string }

type plain struct{ s, t string }

//lean:requires p != nil && q != nil
//lean:ensures r == "a"
func g(p *c, q *c2) (r string) {
	p.s = "a"
	q.s = "b"
	return p.s
}

// Two steps, through a type that is not marked.
func G() string {
	p := &c{}
	q := (*plain)(p)
	return g(p, (*c2)(q))
}

//lean:heap
type e struct{ x string }

//lean:heap
type e2 struct{ x string }

//lean:requires p != nil && q != nil
//lean:ensures r == "a"
func i(p *e, q *e2) (r string) {
	p.x = "a"
	q.x = "b"
	return p.x
}

func toE2[P interface{ *e }](p P) *e2 { return (*e2)(p) }

func I() string {
	p := &e{}
	return i(p, toE2(p))
}

//lean:heap
type v struct{ x bool }

//lean:heap
type v2 struct{ x bool }

var one = &v{}

// A function literal of a variable.
var two = func() *v2 { return (*v2)(one) }

//lean:requires p != nil && q != nil
//lean:ensures r
func j(p *v, q *v2) (r bool) {
	p.x = true
	q.x = false
	return p.x
}

func J() bool { return j(one, two()) }
