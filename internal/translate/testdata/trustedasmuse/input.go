// Package p calls a function with no body from a function that is translated.
package p

func fill(dst []byte, v byte)

//lean:trusted
//lean:ensures len(dst) == len(old(dst))
func Fill(dst []byte, v byte) { fill(dst, v) }

//lean:ensures len(b) == len(old(b))
func Twice(b []byte) {
	Fill(b, 1)
	fill(b, 2)
}

func wipe(dst []byte)

//lean:trusted
//lean:ensures len(dst) == len(old(dst))
func Wipe(dst []byte) { wipe(dst) }

// helper has no contract, but Reached has one and calls it.
func helper(b []byte) { wipe(b) }

//lean:ensures len(b) == len(old(b))
func Reached(b []byte) { helper(b) }
