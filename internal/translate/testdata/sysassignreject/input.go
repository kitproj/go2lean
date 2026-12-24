package input

import "sync"

type state struct {
	mu sync.Mutex
	n  int
}

type plain struct{ n int }

func (p *plain) set() { p.n = 3 }

type inner struct{ n int }

func (i *inner) set() { i.n = 1 }

type outer struct {
	a int
	*inner
}

// Each one is a value that the model does not have.
//
//lean:system
func Whole() {
	s := state{}
	s.mu.Lock()
	s = state{}
	p := plain{}
	p.set()
	p = plain{n: 1}
}

//lean:system
func RangeString() {
	n := 0
	for range "abc" {
		n++
	}
}

//lean:system
func RangeTarget() {
	xs := []int{0, 0}
	for xs[0] = range 3 {
	}
}

//lean:system
func BlankCopy() {
	var mu sync.Mutex
	_ = mu
}

//lean:system
func PromotedPointer() {
	o := &outer{}
	o.set()
}
