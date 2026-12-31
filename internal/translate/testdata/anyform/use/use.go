// Package use puts structs with fields of another package in an any: the forms have
// the import path of the package of each type (issue #1618).
package use

import "example.com/anyform/dep"

type Kind int

type Pt struct {
	X Kind
	n int
}

type Pair struct {
	Mine   Pt
	Theirs dep.Pt
	Kinds  []dep.Kind
	byte   byte
	rune   rune
}

// A field and a method with the name of the form.
type Odd struct{ anyForm int }

type Odder struct{ N int }

func (o Odder) anyForm() int { return o.N }

func Put(n int) []any {
	return []any{Pair{Theirs: dep.New(n)}, Pt{X: 1}, Kind(n), Odd{n}, Odder{n}, Odder{n}.anyForm()}
}

func Get(x any) int {
	switch v := x.(type) {
	case Pair:
		return int(v.Theirs.X) + len(v.Kinds)
	case Kind:
		return int(v)
	case Odd:
		return v.anyForm
	}
	return 0
}
