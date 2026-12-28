// Package mutexnewreject has misuses of the mutex of a new value, and copies
// and overwrites of a locked mutex (issue #972). Go ends each function with a
// fatal error or a deadlock, but for the ones that say so.
package mutexnewreject

import (
	"maps"
	"slices"
	"sync"
)

type S struct {
	mu sync.Mutex
	n  int
}

type P struct {
	s  *S
	mu *sync.Mutex
	n  int
}

func use(s *S) int { return s.n }

func useValue(s S) int { return s.n }

func fill(xs []S) {}

// The value escapes after the misuse.

func ReturnPointer() *S {
	s := &S{n: 1}
	s.mu.Unlock()
	return s
}

func ReturnValue() S {
	var s S
	s.mu.Unlock()
	return s
}

func ReturnNew() *sync.Mutex {
	mu := new(sync.Mutex)
	mu.Unlock()
	return mu
}

func ReturnDeferred() *S {
	s := &S{n: 1}
	defer s.mu.Unlock()
	return s
}

func StoreAfter(p *P) {
	s := &S{n: 1}
	s.mu.Unlock()
	p.s = s
}

func CallAfter() int {
	s := &S{n: 1}
	s.mu.Unlock()
	return use(s)
}

func LiteralAfter() int {
	s := S{n: 1}
	s.mu.Unlock()
	f := func() int { return s.n }
	return f()
}

// The value escapes on one path, or no call follows.

func CallOnOnePath(a bool) int {
	s := &S{n: 1}
	if a {
		use(s)
	}
	s.mu.Unlock()
	return s.n
}

func StoreThenUnlock(p *P) {
	s := &S{n: 1}
	p.s = s
	s.mu.Unlock()
}

func LiteralBefore() int {
	s := S{n: 1}
	f := func() int { return s.n }
	s.mu.Unlock()
	return f()
}

func OtherCall(p *S) int {
	s := &S{n: 1}
	n := use(p)
	s.mu.Unlock()
	return n + s.n
}

func CallWhileLocked() int {
	s := &S{n: 1}
	s.mu.Lock()
	n := use(s)
	s.mu.Lock()
	return n
}

// The call is in the literal, which does not run.
func CallInLiteral() int {
	s := S{n: 1}
	n := 1
	f := func() int { return s.n + useInt(n) }
	s.mu.Unlock()
	return f()
}

func useInt(n int) int { return n }

func CompareNil(p *S) int {
	s := &S{n: 1}
	if s == nil {
		return 0
	}
	n := use(p)
	s.mu.Unlock()
	return n
}

func NewInLoop(n int) int {
	t := 0
	for i := range n {
		s := &S{n: i}
		s.mu.Unlock()
		t += use(s)
	}
	return t
}

// More forms of a new value.

func Make() int {
	ms := make([]sync.Mutex, 2)
	ms[0].Unlock()
	return 1
}

func MakeIndex(n int) int {
	xs := make([]S, n)
	for i := range xs {
		xs[i].mu.Unlock()
	}
	return 1
}

func Inner() int {
	p := P{s: &S{}}
	p.s.mu.Unlock()
	return 1
}

func InnerPointer() int {
	p := &P{n: 1, s: &S{n: 2}}
	p.s.mu.Unlock()
	return 1
}

func InnerPosition() int {
	p := P{&S{}, nil, 1}
	p.s.mu.Unlock()
	return 1
}

func InnerMutex() int {
	p := P{mu: &sync.Mutex{}}
	p.mu.Unlock()
	return 1
}

func InnerWrite(p *P) {
	p.s = &S{}
	p.s.mu.Unlock()
}

func SliceLiteral() int {
	xs := []S{{}}
	xs[0].mu.Unlock()
	return 1
}

func PointersLiteral() int {
	xs := []*S{{n: 1}, {n: 2}}
	xs[1].mu.Unlock()
	return 1
}

func ArrayLiteral() int {
	xs := [2]S{{n: 1}, {n: 2}}
	xs[1].mu.Unlock()
	return 1
}

func Append() int {
	var xs []S
	xs = append(xs, S{n: 1})
	xs[0].mu.Unlock()
	return 1
}

func Named() (result int, s S) {
	s.mu.Unlock()
	return 1, S{}
}

func Zero() int {
	var p struct{ in S }
	p.in.mu.Unlock()
	return 1
}

// Copies of a locked mutex.

func ConvertMutex() int {
	var m sync.Mutex
	m.Lock()
	m2 := sync.Mutex(m)
	m2.Lock()
	return 1
}

func ConvertStruct() int {
	var s S
	s.mu.Lock()
	t := S(s)
	t.mu.Lock()
	return t.n
}

func ConvertAny() int {
	var s S
	s.mu.Lock()
	x := any(s)
	t := x.(S)
	t.mu.Lock()
	return t.n
}

func AppendCopy() int {
	var s S
	s.mu.Lock()
	var xs []S
	xs = append(xs, s)
	xs[0].mu.Lock()
	return 1
}

func AppendSlice(xs []S) int {
	xs[0].mu.Lock()
	ys := append([]S{}, xs...)
	ys[0].mu.Lock()
	return 1
}

func AppendGrow(xs []S) int {
	xs[0].mu.Lock()
	ys := append(xs, S{})
	ys[0].mu.Lock()
	return 1
}

func CopyFrom(xs []S) int {
	xs[0].mu.Lock()
	ys := make([]S, len(xs))
	copy(ys, xs)
	ys[0].mu.Lock()
	return 1
}

func Clone(xs []S) int {
	xs[0].mu.Lock()
	ys := slices.Clone(xs)
	ys[0].mu.Lock()
	return 1
}

// The result of the call is right in Go: go2lean rejects the argument.
func Argument(s *S) int {
	s.mu.Lock()
	n := useValue(*s)
	s.mu.Unlock()
	return n
}

// Overwrites of a locked mutex.

func Clear(xs []S) {
	xs[0].mu.Lock()
	clear(xs)
	xs[0].mu.Unlock()
}

func CopyTo(xs, ys []S) {
	xs[0].mu.Lock()
	copy(xs, ys)
	xs[0].mu.Unlock()
}

func Reverse(xs []S) {
	xs[0].mu.Lock()
	slices.Reverse(xs)
	xs[0].mu.Unlock()
}

func ReversePointers(xs []*S) {
	xs[0].mu.Lock()
	slices.Reverse(xs)
	xs[0].mu.Unlock()
}

func CopyPointers(xs, ys []*S) {
	xs[0].mu.Lock()
	copy(xs[:1], ys)
	xs[0].mu.Unlock()
}

func AppendOver(xs []*S, s *S) {
	xs[0].mu.Lock()
	_ = append(xs[:0], s)
	xs[0].mu.Unlock()
}

// Right in Go, for a map with no locked mutex.
func CloneMap(m map[int]S) map[int]S { return maps.Clone(m) }

// One mutex, perhaps, with two indexes.

func WriteElement(i int, xs []S) {
	xs[i].mu.Lock()
	xs[0] = S{}
	xs[i].mu.Lock()
}

func DeferOther(i, j int, xs []S) {
	xs[i].mu.Lock()
	defer xs[j].mu.Unlock()
	xs[i].mu.Unlock()
}

func LenTwice(xs []S) {
	xs[len(xs)-1].mu.Lock()
	xs[len(xs)-1].mu.Lock()
}

func LenChanges(xs []S) {
	xs[len(xs)-1].mu.Lock()
	xs = xs[:1]
	xs[len(xs)-1].mu.Unlock()
}

func call(f func() int) int { return f() }

// Right in Go: go2lean does not follow a jump to a label in a literal.
func LabelInLiteral(n int) int {
	return call(func() int {
		var mu sync.Mutex
	outer:
		for range n {
			for range n {
				mu.Lock()
				mu.Unlock()
				continue outer
			}
		}
		return 1
	})
}
