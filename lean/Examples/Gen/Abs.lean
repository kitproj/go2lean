/-
Model of examples/abs/abs.go.

M0: written by hand, in the form that the translator will make (issue #2).
The translator will overwrite this file.
-/
import Go2Lean

open Go2Lean Std.WP

namespace Examples.Abs

/-- `func Abs(x int64) int64` -/
def Abs (x : Int64) : GoM Int64 := do
  if x < 0 then
    return -x
  return x

/-- The contract of `Abs`:
`//lean:requires x != math.MinInt64` and `//lean:ensures result >= 0`. -/
def Abs.spec : Prop :=
  ∀ x : Int64, x ≠ Int64.minValue →
    ⦃ True ⦄ Abs x ⦃ fun result => result ≥ 0 ⦄

/-- The same contract without the requires line. It is false, and the proof
file shows the counterexample. -/
def Abs.specNoRequires : Prop :=
  ∀ x : Int64, ⦃ True ⦄ Abs x ⦃ fun result => result ≥ 0 ⦄

end Examples.Abs
