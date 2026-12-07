/-
Proof of the contract of examples/binsearch/binsearch.go.

The translator makes this file one time, and does not change it after that.
-/
import Examples.Gen.BinSearch

open Go2Lean Std.WP

namespace Examples.BinSearch

theorem Search.correct : Search.spec := by
  intro a target hsorted
  -- A Go length is less than 2^63. With this fact, `go_norm` shows that
  -- `lo + (hi-lo)/2` does not overflow.
  have hsz := a.size_lt
  vcgen [Search]
  all_goals go_norm
  -- `grind` proves the bounds, the termination measure, the absence of
  -- panics, and the loop exit.
  all_goals try grind
  -- The two loop steps need the sorted order of `a`.
  case vc8 =>
    -- a[mid] < target, thus lo := mid + 1.
    obtain ⟨_, ⟨_, _, _⟩, hlo, hhi⟩ := ‹_ ∧ _›
    refine ⟨by omega, ⟨by omega, by omega, by omega⟩, ?_, hhi⟩
    intro i hilt
    by_cases hil : (i : Int) < lo.toInt
    · exact hlo i hil
    · have := hsorted i (lo.toInt + (hi.toInt - lo.toInt) / 2).toNat (by omega) (by omega)
      omega
  case vc9 =>
    -- target <= a[mid], thus hi := mid.
    obtain ⟨_, ⟨_, _, _⟩, hlo, hhi⟩ := ‹_ ∧ _›
    refine ⟨by omega, ⟨by omega, by omega, by omega⟩, hlo, ?_⟩
    intro i hige hs
    have := hsorted (lo.toInt + (hi.toInt - lo.toInt) / 2).toNat i (by omega) hs
    omega

end Examples.BinSearch
