// Package results has functions with named results. A named result starts with
// its zero value (issue #1128): each program panics if a value is not the one
// of Go.
package results

type point struct {
	x, y int
	name string
}

func noChan() (c chan int) { return }

func structValue() (p point) {
	p.y = 5
	return
}

func nested() (a [2]point, m map[string]int, s []int, ok bool) {
	a[1].x = 3
	s = append(s, 7)
	return
}

//lean:system
func ZeroOK() {
	first := make(chan int, 1)
	first <- 1
	c := noChan()
	if c != nil {
		panic("a channel")
	}
	p := structValue()
	if p.x != 0 || p.y != 5 || p.name != "" {
		panic("a struct")
	}
	a, m, s, ok := nested()
	if a[0].x != 0 || a[1].x != 3 || a[1].name != "" || m != nil || len(s) != 1 || s[0] != 7 || ok {
		panic("the others")
	}
}

// A receive from a nil channel waits forever.
//
//lean:system
func NilResultDeadlock() {
	first := make(chan int, 1)
	first <- 1
	c := noChan()
	<-c
}
