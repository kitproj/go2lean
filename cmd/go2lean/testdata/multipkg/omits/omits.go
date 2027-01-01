// Package omits has a struct with a field that go2lean has no model for (issue #1789).
package omits

import "io"

type S struct {
	N   int
	Out io.Writer
}

//lean:ensures result.N == n
func Make(n int) S { return S{N: n} }

//lean:ensures true
func (s S) Twice() int { return 2 * s.N }

//lean:requires s != nil
//lean:ensures s.N == n
func (s *S) Set(n int) { s.N = n }

func (s S) Writes() bool { return s.Out != nil }
