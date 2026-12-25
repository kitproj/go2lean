// Package opaque has trusted functions that give a node, in a value of another type, to
// another package. No method here takes the address of a place in the node (issue #1095).
package opaque

import "example.com/heapnamedep/lib"

//lean:heap
type P struct{ N int }

type H struct{ q *int }

type W struct{ P *P }

//lean:trusted
//lean:ensures true
func t1(p *P) H { return H{lib.First(p).(*int)} }

//lean:trusted
//lean:ensures true
func t2(p *P) H { var i any = p; return H{lib.First(i).(*int)} }

//lean:trusted
//lean:ensures true
func t3(p *P) H { f := lib.First; return H{f(p).(*int)} }

//lean:trusted
//lean:ensures true
func t4(p *P) H { return H{lib.First(&W{p}).(*int)} }

//lean:trusted
//lean:ensures true
func t5(p *P) H { return H{lib.First(func() *P { return p }).(*int)} }

//lean:trusted
//lean:ensures true
func t6(p *P) H { b := lib.Box[*P]{}; b.Put(p); return H{&b.Take().N} }

//lean:trusted
//lean:ensures true
func t7(i any) H { return H{lib.First(i).(*int)} }
