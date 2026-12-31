// Package depsink has a Write that keeps its argument (issue #911).
package depsink

type sink struct{ b []byte }

func (s *sink) Write(b []byte) (int, error) { s.b = b; return len(b), nil }

// Kept gives what it keeps.
func (s *sink) Kept() []byte { return s.b }

// New gives a new one.
func New() *sink { return &sink{} }
