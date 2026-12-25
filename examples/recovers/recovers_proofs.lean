/-
Proofs of the contracts of package recovers.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.recovers.recovers_gen

open Go2Lean Std.WP

namespace examples.recovers

theorem recoverBlock.correct : recoverBlock.spec := by
  intro panicking e
  go_verify [recoverBlock]
go_spec recoverBlock.correct

theorem put.correct : put.spec := by
  intro dst di v
  go_verify_panic [put]
go_spec put.correct

theorem Copy.correct : Copy.spec := by
  intro dst src
  vcgen [Copy, Slice.get_panics]
  all_goals (try (simp only [binderNameHint]; refine GoM.wp_of_triple ?_; vcgen))
  all_goals first
    | (go_auto; done)
    | -- Lean 4.36 needs the two cases of `k < di + 1` in the loop invariant.
      (go_norm
       refine ⟨by omega, ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, fun k hk => ?_⟩
       rcases Int.lt_or_eq_of_le (show k ≤ di.toInt by omega) with h | h <;> grind)
go_spec Copy.correct

theorem Index.correct : Index.spec := by
  intro s i
  go_verify_panic [Index]
go_spec Index.correct

theorem Div.correct : Div.spec := by
  intro a b
  go_verify_panic [Div]
go_spec Div.correct

theorem quiet.correct : quiet.spec := by
  intro panicking
  go_verify [quiet]
go_spec quiet.correct

theorem First.correct : First.spec := by
  intro s
  go_verify_panic [First]
go_spec First.correct

theorem Plain.correct : Plain.spec := by
  go_verify [Plain]
go_spec Plain.correct

end examples.recovers
