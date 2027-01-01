// Package badomits has the places where the importer can see the field of omits.S that its
// model leaves out.
package badomits

import "example.com/multipkg/omits"

func Name(s omits.S) bool { return s.Out == nil }

func Key() omits.S { return omits.S{Out: nil} }

func NoKeys() omits.S { return omits.S{1, nil} }

func Equal(s, t omits.S) bool { return s == t }

func Any(s omits.S) any { return s }

func Value(f func(omits.S) int, s omits.S) int { return f(s) }

func Method(s omits.S) bool { return s.Writes() }

func Field(f func(omits.S) bool, h omits.Holder, s omits.S) bool { return h.B.Same(f, s) }
