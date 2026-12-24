// Package assigns has the forms of assignment and arithmetic that the model
// had wrong. The end of the name says what Go does, and what the search must
// find: a program with OK panics if a value is not the one of Go.
package assigns

import (
	"math"
	"sync"
	"sync/atomic"
)

// _ = <-ch waits (issue #950).
//
//lean:system
func BlankReceiveDeadlock() {
	ch := make(chan int)
	_ = <-ch
}

// _ = xs[i] panics if there is no such element.
//
//lean:system
func BlankIndexPanic() {
	xs := []int{1}
	i := 1
	_ = xs[i]
}

//lean:system
func BlankAtomicOK() {
	var n atomic.Int64
	_ = n.Add(1)
	if n.Load() != 1 {
		panic("the Add did not run")
	}
}

// _ = x is a read of x.
//
//lean:system
func BlankReadRace() {
	x := 0
	done := make(chan int, 1)
	go func() {
		x = 1
		done <- 1
	}()
	_ = x
	<-done
}

type cell struct {
	mu sync.Mutex
	n  int
}

// _ = p of a pointer to a struct has no effect.
//
//lean:system
func BlankPointerOK() {
	c := &cell{}
	_ = c
	_ = &c.mu
	ch := make(chan int, 1)
	_ = ch
	c.n = 1
}

// The body cannot change the count of a range (issue #990).
//
//lean:system
func RangeCountOK() {
	n, last := 0, 0
	for i := range 4 {
		n++
		i += 10
		last = i
	}
	for i := range []int{7, 8, 9} {
		n++
		i++
		last += i
	}
	if n != 7 || last != 19 {
		panic("the iterations")
	}
}

// After a range with = the variable has the value of the last iteration.
//
//lean:system
func RangeAssignOK() {
	i, k, v := 9, 9, 9
	for i = range 3 {
	}
	for k = range 0 {
	}
	ch := make(chan int, 2)
	ch <- 5
	ch <- 6
	close(ch)
	for v = range ch {
	}
	if i != 2 || k != 9 || v != 6 {
		panic("the last value")
	}
}

// The indexes and the pointers of the left side are those of before the
// assignment (issue #992).
//
//lean:system
func ParallelIndexOK() {
	xs := []int{1, 2, 3}
	i := 0
	i, xs[i] = 2, 9
	m := map[int]int{}
	k := 1
	k, m[k] = 5, 7
	a, b := 0, 0
	p, q := &a, &b
	p, *p = q, 5
	*p = 6
	if xs[0] != 9 || xs[2] != 3 || i != 2 || m[1] != 7 || len(m) != 1 || k != 5 || a != 5 || b != 6 {
		panic("the place of an assignment")
	}
}

// Integers wrap at the size of their type (issue #993).
//
//lean:system
func WrapOK() {
	var u uint8
	u--
	var w uint = 0
	w -= 2
	s := int8(127)
	s++
	t := int16(-32768)
	t = -t
	x := math.MaxInt
	x = x + 1
	y := int32(1 << 30)
	y *= 4
	z := uint32(1 << 31)
	z = z * 3
	xs := []uint16{65535}
	xs[0]++
	c := &cell{n: math.MinInt}
	c.n--
	d := 5
	d = d - 7
	if u != 255 || w != math.MaxUint-1 || s != -128 || t != -32768 || x != math.MinInt {
		panic("wrap")
	}
	if y != 0 || z != 1<<31 || xs[0] != 0 || c.n != math.MaxInt || d != -2 {
		panic("wrap")
	}
}

//lean:system
func AtomicWrapOK() {
	var n atomic.Int32
	n.Store(math.MaxInt32)
	if n.Add(1) != math.MinInt32 {
		panic("Int32")
	}
	var m int64 = math.MinInt64
	if atomic.AddInt64(&m, -1) != math.MaxInt64 {
		panic("Int64")
	}
}

type in struct {
	n  int
	mu sync.Mutex
}

func (i *in) set() {
	i.mu.Lock()
	i.n = 7
	i.mu.Unlock()
}

type mid struct {
	b, c int
	in
}

type out struct {
	a int
	k sync.Mutex
	mid
}

// The receiver of a promoted method is the embedded struct (issue #951).
//
//lean:system
func PromotedOK() {
	o := &out{}
	o.set()
	if o.a != 0 || o.mid.b != 0 || o.mid.c != 0 || o.mid.in.n != 7 {
		panic("the receiver")
	}
}

// The method locks a lock that main has.
//
//lean:system
func PromotedDeadlock() {
	o := &out{}
	o.mid.in.mu.Lock()
	o.set()
}
