// Package typeskip has parameters that the Go test cannot write: the test skips them, and
// tests the others.
package typeskip

import "example.com/multipkg/typebox"

func Hidden(h typebox.Hidden) int { return h.B }

func Inner(i typebox.Inner) int { return i.K.A }

func MkHidden(n int) typebox.Hidden { return typebox.MkHidden(n) }

func MkInner(n int) typebox.Inner { return typebox.MkInner(n) }
