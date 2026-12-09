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

end Go2Lean
