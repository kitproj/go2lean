// Package borrowreject has places as arguments that the translator rejects
// (issue #85).
package borrowreject

type Box struct {
	items []int
	n     int
}

func two(a, b []int) {
	a[0], b[0] = b[0], a[0]
}

func fill(a []int) {
	a[0] = 1
}

func setBox(b *Box, c Box) {
	b.n = len(c.items)
}

func set(p *int) {
	*p = 1
}

func get(p *int) int {
	return *p
}

func (b *Box) Len() int {
	return len(b.items)
}

var global Box

func idx() int { return 0 }

// SwapHalves: two parts of one slice overlap in level 1.
func SwapHalves(a []int, k int) {
	two(a[:k], a[k:])
}

// SameField: one field two times.
func SameField(b *Box) {
	two(b.items, b.items)
}

// Prefix: &b and a copy of b, which has the slice of b.
func Prefix() {
	var b Box
	setBox(&b, b)
}

// MapEntry: an entry of a map is not a place.
func MapEntry(m map[string][]int) {
	fill(m["a"])
}

// Global: a place in a variable of the package.
func Global() {
	fill(global.items)
}

// IndexCall: the write back evaluates the index again.
func IndexCall(a [][]int) {
	fill(a[idx()])
}

// IndexWritten: the index reads a variable that the call writes.
func IndexWritten(a [][]int, i int) {
	setInt(&i, a[i])
}

func setInt(p *int, a []int) {
	*p = a[0]
	a[0] = 2
}

// ValueParam: the caller sees the writes to the slice of b.
func ValueParam(b Box) {
	fill(b.items)
}

// ReadOnly: a call that reads through the pointer can keep it.
func ReadOnly() int {
	x := 1
	return get(&x)
}

// ReadOnlyRecv: the same for a method with a pointer receiver.
func ReadOnlyRecv() int {
	var b Box
	return b.Len()
}
