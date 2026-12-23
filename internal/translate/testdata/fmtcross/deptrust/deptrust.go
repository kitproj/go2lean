// Package deptrust has a state, and functions for a //lean:trusted function of
// another package.
package deptrust

var N int

//lean:ensures result == N
func Get() int { return N }

// The hook changes N.
var hook func()

func init() { hook = Inc }

func Do() { hook() }

func Inc() { N++ }

type C struct{ X int }

func (C) Foo() { N++ }

type J interface{ Put(s []int) }

type B struct{ X int }

func (B) Put(s []int) {}

// Call only reads s for the values that this package can put in j.
//
//lean:trusted
func Call(j J, s []int) { j.Put(s) }

// D writes the slice.
type D struct{ X int }

func (D) Fill(s []int) { s[0] = 2 }
