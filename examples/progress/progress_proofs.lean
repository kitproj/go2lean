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

/-! ## Issue #114

Before issue #114, `go_verify` stopped on these two goals with "maximum
recursion depth has been reached", and did not show them. A step of
`go_verify` tried `assumption`, which compared a bound of an `Int64`
hypothesis with the goal and unfolded `Int64.toInt`. Now `go_verify` shows
each goal that it cannot prove. `#guard_msgs` checks the message: the
error and the goal. -/

-- The goal of `RecoverIndexFromNodeName` without the fact of
-- `Strings.indexGo_spec`: the proof above adds it.
/--
error: go_verify could not prove this condition. Write its proof by hand in the proof file, or correct the contract or the code.
case vc3
name : GoString
a✝⁴ :
  ((Strings.indexGo name (GoString.ofList [40] RecoverIndexFromNodeName._proof_1)).toInt < 0 ∨
      (Strings.indexGo name (GoString.ofList [58] RecoverIndexFromNodeName._proof_2)).toInt < 0) ∨
    (Strings.indexGo name (GoString.ofList [40] RecoverIndexFromNodeName._proof_1)).toInt <
      (Strings.indexGo name (GoString.ofList [58] RecoverIndexFromNodeName._proof_2)).toInt
a✝³ a✝² : Int64
a✝¹ : a✝³.toInt = (Strings.indexGo name (GoString.ofList [40] RecoverIndexFromNodeName._proof_1)).toInt
a✝ : a✝².toInt = (Strings.indexGo name (GoString.ofList [58] RecoverIndexFromNodeName._proof_2)).toInt
hbound✝³ : name.data.size < 2 ^ 63
hbound✝² : -2 ^ 63 ≤ a✝³.toInt
hbound✝¹ : a✝³.toInt < 2 ^ 63
hbound✝ : -2 ^ 63 ≤ a✝².toInt
hbound : a✝².toInt < 2 ^ 63
h✝ : ¬(a✝³.toInt < 0 ∨ a✝².toInt < 0)
⊢ a✝².toInt ≤ ↑name.data.size
-/
#guard_msgs (error) in
example : RecoverIndexFromNodeName.spec := by
  intro name
  go_verify [RecoverIndexFromNodeName]

-- The goal of `NewProgress` in argo-workflows: `ParseProgress` asks for
-- `len(s) < 1000000000000`, and `NewProgress` gives it the text of
-- `fmt.Sprintf("%v/%v", n, m)`. The model of `fmt.Sprintf` does not give the
-- length of the text (`sprintfText` is `opaque`), so no proof can show it.
/--
error: go_verify could not prove this condition. Write its proof by hand in the proof file, or correct the contract or the code.
case vc1
n m : Int64
hbound✝² : -2 ^ 63 ≤ n.toInt
hbound✝¹ : n.toInt < 2 ^ 63
hbound✝ : -2 ^ 63 ≤ m.toInt
hbound : m.toInt < 2 ^ 63
⊢ ↑(sprintfText (GoString.ofList [37, 118, 47, 37, 118] _example._proof_1)
            [fmtArg "int64" n, fmtArg "int64" m]).data.size <
    1000000000000
-/
#guard_msgs (error) in
example (n m : Int64) :
    ⦃ True ⦄ Std.fmtSprintf (GoString.ofList [37, 118, 47, 37, 118]) [fmtArg "int64" n, fmtArg "int64" m]
    ⦃ fun s => (s.size : Int) < 1000000000000 ⦄ := by
  go_verify []

end examples.progress
