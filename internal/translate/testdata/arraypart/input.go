// Package arraypart has parts of an array of a package-level variable and of a //lean:heap node that
// no write can change while something has them (issue #1977).
package arraypart

import (
	"io"
	"slices"
)

var (
	table [8]int
	buf   [8]byte
	count int
)

func set(x int) {
	table[4] = x
	buf[4] = 'a'
}

func first(b []int) int {
	return b[0]
}

// tick writes the state, but not the array.
func tick(b []int) int {
	count++
	return b[0]
}

type row []int

func (r row) first() int {
	return r[0]
}

// Direct is for parts that a call or an operator reads at once, in a function that writes the array.
func Direct() int {
	set(5)
	n := table[4:][0] + len(table[2:]) + first(table[4:]) + tick(table[4:]) + row(table[4:]).first()
	set(7)
	n += slices.Index(table[2:], 7) + len(string(buf[1:]))
	for _, x := range table[4:6] {
		n += x
	}
	return n
}

// Copied is for a copy of a part.
func Copied() int {
	set(7)
	c := append([]int{1}, table[4:]...)
	set(9)
	return c[1]
}

// Named is for a part with a name, in a function that does not write the array.
func Named() int {
	b := table[4:]
	count++
	return b[0] + first(b)
}

// Sum writes the array after the call that reads a part of it.
func Sum() int {
	set(3)
	set(first(table[4:]) + 1)
	return table[4]
}

// Write gives a part to a writer of the caller.
func Write(w io.Writer) int {
	set(1)
	n, _ := w.Write(buf[2:])
	return n
}

//lean:heap
type node struct {
	h [8]int
	n int
}

func (n *node) set(x int) { n.h[4] = x }

func (n *node) named() int {
	b := n.h[4:]
	n.n++
	return b[0]
}

// Node is the same for a node.
func Node() int {
	n := &node{n: 1}
	n.set(5)
	r := first(n.h[4:]) + len(n.h[2:]) + n.named()
	n.set(7)
	return r + first(n.h[4:])
}
