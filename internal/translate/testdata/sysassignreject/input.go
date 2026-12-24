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

type box struct {
	xs []int
	k  int
	s  string
}

func parts() ([]int, int) { return nil, 1 }

// Go writes the element of the old slice or map (issue #992).
//
//lean:system
func ReplacedTarget() {
	xs := []int{1, 2}
	xs, xs[0] = []int{9, 9}, 5
	ys := [][]int{{1}, {2}}
	ys[0], ys[0][0] = []int{9}, 5
	m := map[int]int{}
	m, m[1] = map[int]int{}, 5
	p := &box{xs: []int{1}}
	p.xs, p.xs[0] = []int{9}, 5
	xs, xs[0] = parts()
}

//lean:system
func SelectTargets() {
	ch := make(chan int, 1)
	ch <- 1
	bs := []bool{false, false}
	i := 0
	select {
	case i, bs[i] = <-ch:
	}
	p := &box{}
	is := []int{0}
	select {
	case is[p.k] = <-ch:
	}
}

// The loop changes the slice, or the index that gives it (issue #990).
//
//lean:system
func RangeChanged() {
	xs := []int{1, 2, 3}
	ch := make(chan []int, 1)
	for range xs {
		for xs = range ch {
		}
	}
	ys := [][]int{{1}, {2}}
	k := 0
	for range ys[k] {
		k = 1
	}
}

// A loop variable with one local for each field (issue #949).
//
//lean:system
func RangeStruct() {
	ch := make(chan plain, 1)
	p := plain{}
	p.set()
	for p = range ch {
	}
	for q := range ch {
		q.set()
	}
	for _, r := range []plain{{1}} {
		r.set()
	}
	for s := (plain{}); s.n == 0; {
		s.set()
	}
}

// The model has a number for a string (issue #1023).
//
//lean:system
func StringAdd() {
	p := &box{}
	p.s += "b"
	s := "a"
	done := make(chan bool)
	go func() {
		s += "b"
		done <- true
	}()
	<-done
}

//lean:system
func (p *plain) Method() { p.n = 1 }
