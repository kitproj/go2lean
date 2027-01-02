// Package rangeswap has a swap in or beside a range loop that changes nothing for the loop
// (issue #2018).
package rangeswap

type T struct{ a, c, d []int }

// NoWrite: nothing writes the memory of the loop.
func NoWrite(t *T) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			t.a, t.c = t.c, t.a
		}
		s += v
	}
	return s
}

// Unrelated swaps two other slices.
func Unrelated(t *T, y int) int {
	s := 0
	for i, v := range t.a {
		if i == 0 {
			t.c, t.d = t.d, t.c
			t.c[0] = y
		}
		s += v
	}
	return s
}

// Index reads the elements itself.
func Index(t *T, y int) int {
	s := 0
	for i := range t.a {
		if i == 0 {
			t.a, t.c = t.c, t.a
			t.c[1] = y
		}
		s += t.c[i]
	}
	return s
}

// Steps swaps after the loop.
func Steps(t *T, y int) int {
	for range 2 {
		for i, v := range t.a {
			t.c[i] = v + y
		}
		t.a, t.c = t.c, t.a
	}
	return t.a[0]
}
