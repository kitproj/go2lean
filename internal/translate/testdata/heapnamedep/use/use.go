// Package use has a trusted function that gives a node to another package (issue #1095).
package use

import "example.com/heapnamedep/lib"

//lean:heap
type P struct{ n int }

//lean:trusted
//lean:ensures true
func t1(p *P) *int { return lib.First(p).(*int) }

//lean:trusted
//lean:ensures true
func ok1(p *P) []int { return []int{p.n, lib.Len("a")} }

//lean:trusted
//lean:ensures true
func ok2(p *P) int { return *lib.First(p).(*int) }
