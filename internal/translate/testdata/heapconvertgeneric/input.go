// Package heapconvertgeneric has code that go2lean leaves out and that gives a node of a
// generic //lean:heap type the type of another instance (issue #1730).
package heapconvertgeneric

// No field has the type parameter, so all the instances have the same fields.
//
//lean:heap
type cell[T any] struct{ n int }

func set[T any](c *cell[T], n int) {
	if c != nil {
		c.n = n
	}
}

func get[T any](c *cell[T]) int {
	if c == nil {
		return 0
	}
	return c.n
}

//lean:ensures true
func f(p *cell[int], q *cell[int64]) int {
	set(p, 1)
	set(q, 2)
	return get(p)
}

func F(ch chan int) int {
	<-ch
	p := &cell[int]{}
	return f(p, (*cell[int64])(p))
}
