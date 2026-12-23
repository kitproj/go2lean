// Package twoifaces puts a value in the second interface of a type of deptwo.
package twoifaces

import (
	"fmt"

	"example.com/fmtcross/deptwo"
)

var N int

type I interface{ Foo() int }

type A struct{}

func (A) Get() int       { return 1 }
func (A) String() string { N++; return "a" }

//lean:trusted
func New() I { return deptwo.W{E: A{}} }

//lean:ensures true
func Run() { fmt.Println(New()) }
