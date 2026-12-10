/-
The Go2Lean monad.

A Go function `func F(...) T` becomes a Lean function `F : ... → GoM T`.
`GoM` is `Except GoError`: a function returns a value, or it stops with a panic
or with an exit (`os.Exit`, `log.Fatal`).

Proofs use the `Std.WP` program logic and the `vcgen` tactic. A Hoare triple
`⦃ P ⦄ F x ⦃ fun r => Q r ⦄` has the error postcondition `⊥`, thus it also
proves that `F x` does not panic.

Go `for cond { … }` loops become Lean `while cond invariant … decreasing … do …`
loops. The translator requires a `//lean:decreases` measure on each loop, so
each proof is a proof of total correctness: the loop terminates.

M0 has no heap. Stage C (issue #5) adds heap state to `GoM`.
-/
import Std.WP

namespace Go2Lean

/-- The reasons that a Go program can stop. -/
inductive GoError where
  /-- A Go run-time panic, for example "index out of range". -/
  | panic (msg : String)
  /-- The program ends with `os.Exit(code)`, or with `log.Fatal` (code 1).
  It runs no deferred call and nothing catches it: a contract permits it
  with `//lean:may_panic`, as it permits a panic. -/
  | exit (code : Int)
  deriving Repr, DecidableEq, Inhabited

/-- The monad of a translated Go function. -/
abbrev GoM := Except GoError

end Go2Lean

namespace Go2Lean

open Std.WP

/-- Soundness: if the triple is proved and the precondition is true, then the
function returns a value (it does not panic), and the postcondition is true
for that value. This connects a proof to what the program does. -/
theorem GoM.ok_of_triple {α : Type} {x : GoM α} {P : Prop} {Q : α → Prop}
    (h : ⦃ P ⦄ x ⦃ Q ⦄) (hp : P) : ∃ r, x = .ok r ∧ Q r := by
  have hf := WP.wp_monotone_bot (x := x) (eposts := fun _ => False) (h.le_wp hp)
  have := Except.of_eq_wp (prog := x) rfl
    (fun r => match r with | .ok a => Q a | .error _ => False) hf
  cases x with
  | ok a => exact ⟨a, rfl, this⟩
  | error e => exact this.elim

/-! Refutations (`go2lean refute`): a triple is false if its precondition is
true and the program panics, or returns a value for which the postcondition
is false. `decide` computes `GoM.refutes` for a concrete input. -/

/-- `x` panics, or returns a value for which `Q` is false. -/
def GoM.refutes {α : Type} (x : GoM α) (Q : α → Prop) [DecidablePred Q] : Bool :=
  match x with
  | .ok r => !decide (Q r)
  | .error _ => true

/-- `x` returns a value for which `Q` is false (a panic is not enough:
the contract has `//lean:may_panic`). -/
def GoM.refutesOk {α : Type} (x : GoM α) (Q : α → Prop) [DecidablePred Q] : Bool :=
  match x with
  | .ok r => !decide (Q r)
  | .error _ => false

/-- A triple is false if its precondition is true and `GoM.refutes` is. -/
theorem GoM.not_triple {α : Type} {x : GoM α} {P : Prop} {Q : α → Prop} [DecidablePred Q]
    (h : ⦃ P ⦄ x ⦃ Q ⦄) (hp : P) (hx : GoM.refutes x Q = true) : False := by
  obtain ⟨r, hr, hq⟩ := GoM.ok_of_triple h hp
  subst hr
  simp [GoM.refutes, hq] at hx

/-- A triple with an error postcondition (`//lean:may_panic`) is false if
its precondition is true and `GoM.refutesOk` is. -/
theorem GoM.not_triple_mayPanic {α : Type} {x : GoM α} {P : Prop} {Q : α → Prop}
    {E : GoError → Prop} [DecidablePred Q]
    (h : ⦃ P ⦄ x ⦃ Q; E ⦄) (hp : P) (hx : GoM.refutesOk x Q = true) : False := by
  have := Except.of_eq_wp (prog := x) rfl
    (fun r => match r with | .ok a => Q a | .error e => E e) (h.le_wp hp)
  cases x with
  | ok a => simp [GoM.refutesOk, this] at hx
  | error e => simp [GoM.refutesOk] at hx

end Go2Lean
