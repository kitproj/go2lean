/-
Proof of the contract of examples/abs/abs.go.

The translator makes this file one time, and does not change it after that.
-/
import Examples.Gen.Abs

open Go2Lean Std.WP

namespace Examples.Abs

theorem Abs.correct : Abs.spec := by
  intro x _
  go_verify [Abs]

/-- Without the requires line the contract is false: `Abs MinInt64` returns
`MinInt64`, which is negative. (If you try to prove `Abs.specNoRequires` with
`go_verify`, `bv_decide` gives this counterexample.) -/
theorem Abs.specNoRequires_false : ¬ Abs.specNoRequires := by
  intro h
  obtain ⟨r, hr, hpos⟩ := GoM.ok_of_triple (h Int64.minValue) trivial
  have hrun : Abs Int64.minValue = .ok Int64.minValue := rfl
  rw [hrun] at hr
  cases hr
  exact absurd hpos (by decide)

end Examples.Abs
