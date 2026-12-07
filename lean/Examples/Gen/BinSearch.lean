/-
Model of examples/binsearch/binsearch.go.

M0: written by hand, in the form that the translator will make (issue #2).
The translator will overwrite this file.
-/
import Go2Lean

open Go2Lean Std.WP

namespace Examples.BinSearch

/-- `func Search(a []int64, target int64) int`

The `invariant` and `decreasing` clauses come from the `//lean:invariant` and
`//lean:decreases` comments. Lean removes them when it runs the code. -/
def Search (a : Slice Int64) (target : Int64) : GoM GoInt := do
  let mut lo : GoInt := 0
  let mut hi : GoInt := a.len
  while lo < hi
    invariant done =>
      (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ (a.size : Int)) ∧
      (∀ i : Nat, (i : Int) < lo.toInt → a.at! i < target) ∧
      (∀ i : Nat, hi.toInt ≤ (i : Int) → i < a.size → target ≤ a.at! i) ∧
      (done → ¬ lo < hi)
    decreasing (hi.toInt - lo.toInt).toNat
  do
    let mid := lo + (hi - lo) / 2
    let v ← a.get mid
    if v < target then
      lo := mid + 1
    else
      hi := mid
  return lo

/-- The contract of `Search`, from the `//lean:requires` and `//lean:ensures`
comments. A Go `forall i int` with a `0 <= i` guard becomes a `Nat` quantifier. -/
def Search.spec : Prop :=
  ∀ (a : Slice Int64) (target : Int64),
    (∀ i j : Nat, i ≤ j → j < a.size → a.at! i ≤ a.at! j) →
    ⦃ True ⦄ Search a target ⦃ fun result =>
      (0 ≤ result.toInt ∧ result.toInt ≤ (a.size : Int)) ∧
      (∀ i : Nat, (i : Int) < result.toInt → a.at! i < target) ∧
      (∀ i : Nat, result.toInt ≤ (i : Int) → i < a.size → target ≤ a.at! i) ⦄

end Examples.BinSearch
