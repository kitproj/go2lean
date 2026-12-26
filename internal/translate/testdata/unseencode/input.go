// Package unseencode has functions that use the heap and run only function values that
// go2lean knows, and trusted functions that run others: these have no frame (issue
// #1151).
package unseencode

import (
	"reflect"
	"slices"
	"sync"
)

type S struct{ f func(*P) int }

//lean:heap
type P struct{ n int }

var g int

func Set(v int) { g = v }

func each(xs []int, f func(int) int) int {
	s := 0
	for _, x := range xs {
		s += f(x)
	}
	return s
}

func inc(x int) int { return x + 1 }

func add(k int) func(int) int { return func(x int) int { return x + k } }

func same(f func(int) int) func(int) int { return f }

var double = func(x int) int { return 2 * x }

type I interface{ Do(p *P) int }

type D struct{ k int }

func (d D) Do(p *P) int { return d.k }

//lean:may_panic
//lean:ensures true
func literal(p *P) int { f := func(x int) int { return x + 1 }; return p.n + f(1) }

//lean:may_panic
//lean:ensures true
func toHelper(p *P, xs []int) int { return p.n + each(xs, func(x int) int { return x }) }

//lean:may_panic
//lean:ensures true
func named(p *P, xs []int) int { return p.n + each(xs, inc) }

//lean:may_panic
//lean:ensures true
func made(p *P) int { f := add(2); return p.n + f(1) }

//lean:may_panic
//lean:ensures true
func passed(p *P) int { f := same(inc); return p.n + f(1) }

//lean:may_panic
//lean:ensures true
func variable(p *P) int { return p.n + double(1) }

//lean:may_panic
//lean:ensures true
func library(p *P, xs []int) int {
	return p.n + slices.IndexFunc(xs, func(x int) bool { return x > 1 })
}

//lean:may_panic
//lean:ensures true
func notCalled(p *P, f func() int) bool { p.n = 1; return f == nil }

//lean:may_panic
//lean:ensures true
func noState(f func(*P) int, p *P) int { return f(p) }

//lean:may_panic
//lean:ensures true
func iface(p *P, i I) int { return p.n + i.Do(p) }

// The trusted functions have no frame.

//lean:trusted
//lean:ensures true
func tParam(p *P, f func(*P) int) int { _ = f(p); return p.n }

//lean:trusted
//lean:ensures true
func tCaptured(p *P, f func() int) int { _ = f(); return p.n }

//lean:trusted
//lean:ensures true
func tField(p *P, s S) int { _ = s.f(p); return p.n }

//lean:trusted
//lean:ensures true
func tHelper(p *P, f func(int) int) int { return p.n + each(nil, f) }

//lean:trusted
//lean:ensures true
func tOnce(p *P, f func()) int { var o sync.Once; o.Do(f); return p.n }

//lean:trusted
//lean:ensures true
func tReflect(p *P, f func()) int { x := any(f); reflect.ValueOf(x).Call(nil); return p.n }

//lean:trusted
//lean:ensures true
func tAny(p *P, x any) int { x.(func())(); return p.n }

//lean:trusted
//lean:ensures true
func tSwitch(p *P, x any) int {
	switch f := x.(type) {
	case func():
		f()
	}
	return p.n
}

// tKnown keeps its frame.

//lean:trusted
//lean:ensures true
func tKnown(p *P, xs []int) int { return p.n + each(xs, inc) }

//lean:may_panic
//lean:ensures true
func caller(p *P) int { return tCaptured(p, nil) }

// callerField calls a trusted function that has no frame, so it has none.
//
//lean:may_panic
//lean:ensures true
func callerField(p *P, s S) int { return tField(p, s) }
