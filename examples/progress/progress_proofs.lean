/-
Proofs of the contracts of package progress.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.progress.progress_gen

open Go2Lean Std.WP

namespace examples.progress

theorem parseInt64.correct : parseInt64.spec := by
  intro s
  go_verify [parseInt64]
go_spec parseInt64.correct

theorem Progress.parts'.correct : Progress.parts'.spec := by
  intro «in»
  go_verify [Progress.parts']
go_spec Progress.parts'.correct

theorem Progress.N.correct : Progress.N.spec := by
  intro «in»
  go_verify [Progress.N]
go_spec Progress.N.correct

theorem Progress.M.correct : Progress.M.spec := by
  intro «in»
  go_verify [Progress.M]
go_spec Progress.M.correct

theorem Progress.IsValid.correct : Progress.IsValid.spec := by
  intro «in»
  go_verify [Progress.IsValid]
go_spec Progress.IsValid.correct

theorem ParseProgress.correct : ParseProgress.spec := by
  intro s
  go_verify [ParseProgress]
go_spec ParseProgress.correct

/-- The index of ":" is at most the length (`Strings.indexGo_spec`). -/
theorem RecoverIndexFromNodeName.correct : RecoverIndexFromNodeName.spec := by
  intro name
  have := Strings.indexGo_spec name (GoString.ofList [58])
  go_verify [RecoverIndexFromNodeName]
go_spec RecoverIndexFromNodeName.correct

end examples.progress
