// Package aliaspartwrite writes the elements of a slice through a part of it, where no
// name of an element lives, or the elements keep their memory (#1687).
package aliaspartwrite

type N struct{ k int }

func nn(k int) *N { return &N{k: k} }

// Before uses the name only before the copy.
func Before(a int) int {
	ps := []*N{nn(a), nn(2)}
	n := ps[1]
	n.k += a
	r := n.k
	copy(ps[1:], []*N{nn(3)})
	return r*10 + ps[1].k
}

// Place has the address of an int element, which the copy writes.
func Place(a int) int {
	xs := []int{a, 2, 3}
	p := &xs[1]
	copy(xs[1:], []int{a + 5})
	*p += 8
	return xs[1] + *p
}

// Again takes the name after the copy.
func Again(a int) int {
	ps := []*N{nn(a), nn(2)}
	copy(ps[1:], []*N{nn(3)})
	n := ps[1]
	n.k += a
	return ps[1].k
}
