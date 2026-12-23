// Package srcpanic calls the Error of a type that the model does not have,
// which can panic (issue #930).
package srcpanic

import ()

var N int

type G[T any] struct{ S []string }

func (g G[T]) Error() string { return g.S[0] }

//lean:trusted
func mk() error { return G[int]{} }

//lean:ensures true
func Run() int {
	err := mk()
	_ = err.Error()
	return N
}
