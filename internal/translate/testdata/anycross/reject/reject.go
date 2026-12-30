// Package reject gives an any to package dep, or takes one from it (issue #1618).
package reject

import "example.com/anycross/dep"

func Arg(n int) bool { return dep.Is(n) }

func PassOn(x any) bool { return dep.Is(x) }

func Nil() bool { return dep.Is(nil) }

func Result(n int) bool {
	x := dep.Give(n)
	return x == nil
}

func Variadic(n int) int { return dep.Count(n, "a") }

func NoArgs() int { return dep.Count() }

func Map(m map[string]any) int { return dep.Size(m) }

func Func() int { return dep.Call(func(x any) bool { return x == nil }) }

func Method(s dep.S) bool { return s.Is(1) }

func Deferred(n int) { defer dep.Is(n) }

func First(n int) bool {
	x, _ := dep.Two(n)
	return x == nil
}

func Compared(n int) bool { return dep.Give(n) != nil }

// The other call on the right side is not the one that _ drops.
func Inner(n int) {
	_ = dep.Is(dep.Give(n))
	_ = dep.Give(n) == nil
}
