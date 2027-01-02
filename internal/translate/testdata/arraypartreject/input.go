// Package arraypartreject has parts of an array of a package-level variable and of a //lean:heap node
// that can be read after a write of the array: the model has a copy (issue #1977).
package arraypartreject

import (
	"bytes"
	"io"
)

var (
	table [8]int
	grid  [2][8]int
	buf   [8]byte
)

func set() {
	table[4] = 7
	grid[1][4] = 7
	buf[4] = 7
}

func id(b []int) []int { return b }

func write(b []int) int {
	table[4] = 7
	return b[0]
}

func call(b []int) int {
	set()
	return b[0]
}

func generic[T int | uint8](b []T) T {
	set()
	return b[0]
}

func variadic(b ...int) int {
	set()
	return b[0]
}

type row []int

func (r row) call() int {
	set()
	return r[0]
}

type box struct{ b []int }

func keep(p *box, b []int) { p.b = b }

// Args gives a part to a function that writes the array.
func Args(i int) int {
	switch i {
	case 0:
		return write(table[4:])
	case 1:
		return call(table[:])
	case 2:
		return variadic(table[4:]...)
	}
	return row(table[4:]).call()
}

func Generic() int {
	return generic(table[4:])
}

func Named() int {
	b := table[4:]
	set()
	return b[0]
}

func If() int {
	if b := table[4:]; len(b) > 0 {
		set()
		return b[0]
	}
	return 0
}

func Converted() int {
	b := row(table[4:])
	set()
	return b[0]
}

func Given() int {
	b := id(table[4:])
	set()
	return b[0]
}

func Kept() int {
	var p box
	keep(&p, table[4:])
	set()
	return p.b[0]
}

// back gives the part to its caller.
func back(p *box) {
	keep(p, table[4:])
}

func Back() int {
	var p box
	back(&p)
	set()
	return p.b[0]
}

func Inner() int {
	b := grid[1][4:]
	set()
	return b[0]
}

func Rows() int {
	b := grid[1:]
	set()
	return b[0][4]
}

func Reader() int {
	r := bytes.NewReader(buf[4:])
	set()
	b, _ := r.ReadByte()
	return int(b)
}

func Later() (r int) {
	b := table[4:]
	defer func() { r = b[0] }()
	set()
	return 0
}

func Part() int {
	b := table[2:][2:]
	set()
	return b[0]
}

func PartCall() int {
	return call(table[2:][2:])
}

var out int

func store(b []int) { out = b[0] }

func Deferred() {
	defer store(table[4:])
	set()
}

// Outside calls a writer of the caller, which can call set.
func Outside(w io.Writer) int {
	b := table[4:]
	w.Write(nil)
	return b[0]
}

//lean:heap
type node struct {
	h [8]int
	n int
}

func (n *node) set() { n.h[4] = 7 }

func (n *node) clear() { n.h = [8]int{} }

func NodeNamed(n *node) int {
	b := n.h[4:]
	n.set()
	return b[0]
}

func NodeCleared(n *node) int {
	b := id(n.h[4:])
	n.clear()
	return b[0]
}

func NodeBack(n *node, p *box) {
	keep(p, n.h[4:])
}

func NodeOutside(n *node, w io.Writer) int {
	b := n.h[4:]
	w.Write(nil)
	return b[0]
}
