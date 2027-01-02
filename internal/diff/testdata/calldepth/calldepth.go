// Package calldepth keeps the old value of an entry or an element, and then calls a function that
// replaces it, as PeekOrAdd of golang-lru does.
package calldepth

type box struct {
	m    map[int][]int
	rows [][]int
	in   *inner
}

type inner struct{ a []int }

func newBox(x int) *box {
	return &box{m: map[int][]int{0: {x, 1}}, rows: [][]int{{x, 2}, {x, 3}}, in: &inner{a: []int{x, 4}}}
}

func (b *box) peek(k int) (v []int, ok bool) { v, ok = b.m[k]; return }

func (b *box) row(i int) (v []int, ok bool) { return b.rows[i], true }

func (b *box) inside() (v []int, ok bool) { return b.in.a, true }

func (b *box) put(k, y int) { b.m[k] = []int{y, y} }

func (b *box) swap() { b.rows[0], b.rows[1] = b.rows[1], b.rows[0] }

func (b *box) set(y int) { b.in.a = []int{y, y} }

func (b *box) all(y int) {
	b.put(0, y)
	b.set(y)
	for i := range b.rows {
		b.rows[i] = []int{y, y}
	}
}

func (b *box) old(k, y int) (prev []int, ok bool) {
	prev, ok = b.peek(k)
	b.put(k, y)
	return
}

// Entry gives the old entry and the new one.
func Entry(x, y int) (int, int, int) {
	b := newBox(x)
	v, _ := b.old(0, y)
	return v[0], v[1], b.m[0][0]
}

func (b *box) deleted(y int) (v []int, ok bool) {
	v, ok = b.peek(0)
	delete(b.m, 0)
	b.put(1, y)
	return
}

// Deleted gives an entry that is not there any more.
func Deleted(x, y int) (int, int) {
	b := newBox(x)
	v, _ := b.deleted(y)
	return v[0], len(b.m)
}

func (b *box) swapped() (v []int, ok bool) {
	v, ok = b.row(0)
	b.swap()
	return
}

// Swapped gives the old row 0, which is row 1 then.
func Swapped(x, y int) (int, int) {
	b := newBox(x)
	v, _ := b.swapped()
	return v[1], v[0] + y
}

func (b *box) changed(y int) (e, r, a []int, ok bool) {
	e, ok = b.peek(0)
	r, ok = b.row(1)
	a, ok = b.inside()
	b.all(y)
	return
}

// All has a name of each part.
func All(x, y int) (int, int, int, int) {
	b := newBox(x)
	e, r, a, _ := b.changed(y)
	return e[1], r[1], a[1], e[0] + r[0] + a[0]
}
