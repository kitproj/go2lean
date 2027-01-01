package closureargreject

// Issue #1750: the literal stays an error if the called function does more
// than call it, or if go2lean does not make a copy of the function.

var kept func(int)

func keep(f func(int)) { kept = f }

func later(f func(int), x int) { defer f(x) }

func isNil(f func(int)) bool { return f == nil }

func each[T any](xs []T, f func(T)) {
	for _, x := range xs {
		f(x)
	}
}

func run(f func(int)) { f(1) }

//lean:ensures true
func Kept() int {
	n := 0
	keep(func(x int) { n += x })
	return n
}

//lean:ensures true
func Later(a int) int {
	n := 0
	later(func(x int) { n += x }, a)
	return n
}

//lean:ensures true
func Compared() int {
	n := 0
	if isNil(func(x int) { n += x }) {
		return 1
	}
	return n
}

//lean:ensures true
func Generic(xs []int) int {
	n := 0
	each(xs, func(x int) { n += x })
	return n
}

// A function that the caller gives.
//
//lean:ensures true
func Param(g func(func(int))) int {
	n := 0
	g(func(x int) { n += x })
	return n
}

// The function hides the name run.
//
//lean:ensures true
func Hidden() int {
	n, run2 := 0, run
	run := 3
	_ = run2
	run2(func(x int) { n += x })
	return n + run
}
