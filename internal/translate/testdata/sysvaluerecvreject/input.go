// Package sysvaluerecvreject has the methods with a value receiver that stay errors.
package sysvaluerecvreject

import (
	"sync"
	"sync/atomic"
)

type box struct {
	mu sync.Mutex
	n  int
}

func (b box) get() int { return b.n }

type hits struct {
	in struct{ n atomic.Int64 }
}

func (h *hits) add() { h.in.n.Add(1) }

func (h hits) zero() int { return 0 }

type locked sync.Mutex

func (l locked) zero() int { return 0 }

//lean:system
func Locks() {
	b := &box{}
	b.get()
	h := &hits{}
	h.add()
	h.zero()
	var l locked
	l.zero()
}

type list []int

func (l list) set() { l[0] = 1 }

func (l list) first() int { return l[0] }

type lists struct {
	xs []int
	p  *int
}

func (l lists) first() int { return l.xs[0] }

type table map[int]int

func (t table) put(k int) { t[k] = 1 }

//lean:system
func Elements() {
	l := list{1}
	l.set()
	go l.first()
	l[0] = 2
	s := &lists{xs: []int{1}}
	s.first()
	t := table{}
	t.put(1)
	shared := list{1}
	go func() { shared = list{2} }()
	shared.first()
}

type pair struct{ a, b int }

func (p pair) plus(n int) int { return p.a + n }

type outer struct{ pair }

//lean:system
func Order() {
	p := &pair{}
	ch := make(chan int)
	n := p.plus(<-ch)
	m := p.plus(1) + p.a
	o := &outer{}
	k := o.plus(1)
	f := p.plus
	_, _, _, _ = n, m, k, f
	defer p.plus(1)
}

type count int

func (c *count) inc() { *c++ }

func (c count) get() int { return int(c) }

//lean:system
func Pointers() {
	c := count(1)
	c.inc()
	through(&c)
}

func through(p *count) {
	p.get()
}
