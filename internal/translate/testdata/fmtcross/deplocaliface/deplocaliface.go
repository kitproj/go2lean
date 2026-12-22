// Package deplocaliface gives a value of a type that is local to a function
// (issue #809), whose String method calls Error of an interface: pure for
// this package, and not for its importers (issue #731).
package deplocaliface

type I interface{ Foo() int }

type Fixed struct{ N int }

func (f Fixed) Error() string { return "fixed" }

// A has no method Foo, so it is not an I, but the local type is.
type A struct{}

func (A) String() string {
	var err error = Fixed{}
	return err.Error()
}

type B struct{}

func (B) Foo() int { return 1 }

//lean:trusted
func New() I {
	type L struct {
		A
		B
	}
	return L{}
}
