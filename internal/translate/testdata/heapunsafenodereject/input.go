// Package heapunsafenodereject has trusted functions that write a package-level variable
// as a //lean:heap node, or keep a second name for plain memory (issue #1168).
package heapunsafenodereject

import "unsafe"

type Z struct{ N int }

//lean:heap
type P struct{ N int }

var table = []int{1}

//lean:trusted
//lean:ensures true
func global() { (*P)(unsafe.Pointer(&table[0])).N = 40 }

//lean:may_panic
//lean:ensures result == 1
func F() int { global(); return table[0] }

//lean:trusted
//lean:ensures result != nil
func node(z *Z) *P { return (*P)(unsafe.Pointer(z)) }
