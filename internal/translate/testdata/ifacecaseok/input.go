// Package ifacecaseok has code that is left out of the model and that gives its interface
// only values with a case, or values that nothing gets (issue #1768).
package ifacecaseok

type D interface{ Do() int }

type K struct{}

func (K) Do() int { return 1 }

type L []int

func (l L) Do() int { return 2 }

type P struct{ n int }

func (p *P) Do() int { return 2 }

type G[T any] struct{ x T }

func (g G[T]) Do() int { return 2 }

func wait() {
	c := make(chan int, 1)
	c <- 1
	<-c
}

func two() (L, int) { return L{1}, 1 }

//lean:requires d != nil
//lean:ensures result == 1
func F(d D) int { return d.Do() }

func Case() int {
	wait()
	var d D
	d = nil
	d = K{}
	return F(d)
}

// More holds only values that D has a case for too.
type More interface {
	D
	More() int
}

func FromMore(m More) int {
	wait()
	return F(m)
}

// Checks of the types, and questions: nothing gets the value.
var _ D = L(nil)

var _ D = (*P)(nil)

var _ = D(&P{})

func Ask(x any) bool {
	wait()
	_ = D(L{1})
	_, ok := x.(D)
	return ok
}

// The values stay values of their own types.
func Own() int {
	wait()
	l, _ := two()
	return l.Do() + (&P{}).Do() + G[int]{}.Do()
}

// The function makes the value and uses it alone, and is trusted to do so.
//
//lean:trusted
//lean:ensures result >= 0
func Trusted() int {
	var d D = L{1}
	return d.Do()
}
