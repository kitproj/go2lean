// Package indexoncereject has assignments that Go does in an order that the
// model does not have (issue #1012).
package indexoncereject

var calls int

func next() int { calls++; return calls - 1 }

type box struct {
	s []int
	m map[string]int
}

// Append reads the element 1 and writes the element 0.
func Append() int {
	calls = 0
	s := [][]int{{3, 1}, {2, 1}}
	s[next()] = append(s[next()], 5)
	return len(s[0])
}

func AppendAll(b []int) int {
	calls = 0
	m := map[int][]int{0: {3, 1}, 1: {2, 1}}
	m[next()] = append(m[next()], b...)
	return len(m[0])
}

// Row writes 5 to the old row.
func Row() int {
	s := [][]int{{1, 2}, {3}}
	s[0], s[0][0] = []int{8, 9}, 5
	return s[0][0]
}

func Field() int {
	b := box{s: []int{1}}
	b.s, b.s[0] = []int{3, 4}, 5
	return b.s[0]
}

func Map() int {
	b := box{m: map[string]int{}}
	b.m, b.m["x"] = map[string]int{}, 5
	return len(b.m)
}

func Entry() int {
	m := map[string][]int{"a": {7}}
	m["a"], m["a"][0] = []int{1, 2}, 5
	return m["a"][0]
}

func two() ([]int, int) { return []int{1, 2}, 5 }

func Results() int {
	m := map[string][]int{"a": {7}}
	m["a"], m["a"][0] = two()
	return m["a"][0]
}

// Inside: the target before can hold the slice that the second goes
// through.
func Inside() int {
	u := []box{{s: []int{1}}, {s: []int{2}}}
	u[0], u[0].s[0] = box{s: []int{7}}, 5
	return u[0].s[0]
}

func Pointer(p *[][]int) {
	(*p)[0], (*p)[0][0] = []int{7}, 9
}

type node struct {
	v    int
	next *node
}

func Next() int {
	n := &node{v: 1, next: &node{v: 2}}
	n.next, n.next.v = &node{v: 3}, 5
	return n.next.v
}
