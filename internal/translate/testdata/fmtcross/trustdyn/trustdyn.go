// Package trustdyn gives a value of another package to an interface of its own,
// in a //lean:trusted body: the method writes the slice (issue #892).
package trustdyn

import "example.com/fmtcross/deptrust"

type J interface{ Fill(s []int) }

type A struct{ N int }

func (A) Fill(s []int) {}

//lean:trusted
func Give(s []int) { Call(deptrust.D{X: 1}, s) }

//lean:trusted
func Call(x J, s []int) { x.Fill(s) }

type K interface{ Get(s []int) }

func (A) Get(s []int) {}

//lean:trusted
func Read(x K, s []int) { x.Get(s) }

//lean:ensures true
func Run() int {
	s := []int{1}
	Call(A{1}, s)
	return s[0]
}
