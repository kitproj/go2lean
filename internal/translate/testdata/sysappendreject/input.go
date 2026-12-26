// Package input has an append that can write the elements of a slice with
// another name, in an expression of a concurrent program (issue #1233).
package input

import "slices"

//lean:system
func Main() {
	xs := []int{1, 2}
	n := len(append(xs[:1], 9))
	ys := slices.Clone(append(xs[:1], 9))
	k := append(xs[:1], 9)[0]
	for range append(xs[:1], 9) {
		n++
	}
	if len(append(xs, 9)) > 2 && xs[1] == 9 {
		panic("Go wrote xs[1]")
	}
	_, _, _ = n, ys, k
}

// Accepted: these are not in the errors.
//
//lean:system
func Accepted() {
	xs := []int{1, 2}
	xs = append(xs, 3)
	n := len(append(slices.Clone(xs), 9)) + len(append([]int{1}, 2))
	ys := append(slices.Clone(xs), 4)
	m := map[int][]int{}
	m[1] = append(m[1], n)
	_ = ys
}
