// Package abs is the first go2lean example.
//
// The Lean model is lean/Examples/Gen/Abs.lean, and the proof is
// lean/Examples/Proofs/Abs.lean.
package abs

// Abs returns the absolute value of x.
//
// Without the requires line the proof fails: -math.MinInt64 overflows to
// math.MinInt64, which is negative.
//
//lean:requires x != math.MinInt64
//lean:ensures  result >= 0
func Abs(x int64) int64 {
	if x < 0 {
		return -x
	}
	return x
}
