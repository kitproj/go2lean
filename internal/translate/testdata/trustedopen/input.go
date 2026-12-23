// Package trustedopen has a trusted function that calls a method of its
// parameter, and a type switch that gives it a value of the standard library
// (issue #892): the method can write the slice.
package trustedopen

import "strings"

type J interface {
	Read(p []byte) (int, error)
}

type A struct{ n int }

func (A) Read(p []byte) (int, error) { return 0, nil }

//lean:trusted
func G(s []byte) {
	switch y := any(strings.NewReader("a")).(type) {
	case J:
		F(y, s)
	}
}

//lean:trusted
func F(x J, s []byte) { x.Read(s) }

type K interface{ Swap(i, j int) int }

// B is the only type with this method.
type B struct{ n int }

func (B) Swap(i, j int) int { return i }

// Swap only reads s: no other value has the method.
//
//lean:trusted
func Swap(x K, s []int) int { return x.Swap(s[0], s[1]) }

type L interface{ Get(s []int) int }

func (A) Get(s []int) int { return s[0] }

// Assign puts another value in x: go2lean does not follow it.
//
//lean:trusted
func Assign(x L, s []int) { x = A{1}; x.Get(s) }

//lean:ensures true
func Run(s []byte) int {
	G(s)
	F(A{1}, s)
	return len(s)
}
