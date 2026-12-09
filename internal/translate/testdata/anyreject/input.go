package anyreject

import "fmt"

type Pair struct{ A, B int }

// A struct that holds an any: GoAny has a case for each struct.
type Box struct{ V any }

func Ptr(x any) bool {
	_, ok := x.(*Pair)
	return ok
}

func Slice(x any) bool {
	_, ok := x.([]int)
	return ok
}

func Iface(x any) bool {
	_, ok := x.(fmt.Stringer)
	return ok
}

func PutPtr(p *Pair) any { return p }

func PutSlice(s []int) any { return s }

func PutMap(m map[string]int) any { return m }

func Switch(x any) int {
	switch x.(type) {
	case []int:
		return 1
	case fmt.Stringer:
		return 2
	}
	return 0
}

func Equal(x, y any) bool { return x == y }

func EqualConst(x any) bool { return x == 5 }

func ErrPtr(err error) bool {
	_, ok := err.(interface{ Timeout() bool })
	return ok
}
