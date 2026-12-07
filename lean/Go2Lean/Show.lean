/-
`GoShow` prints a value the same way as Go's `fmt.Sprint`, for the
differential test (`go2lean run-diff`): integers in decimal, `true` and
`false`, slices as `[1 2 3]`, and structs as `{1 2}` (the translator makes
the struct instances).
-/
import Go2Lean.Slice

namespace Go2Lean

class GoShow (α : Type) where
  goShow : α → String

export GoShow (goShow)

instance : GoShow Int8 := ⟨fun x => toString x.toInt⟩
instance : GoShow Int16 := ⟨fun x => toString x.toInt⟩
instance : GoShow Int32 := ⟨fun x => toString x.toInt⟩
instance : GoShow Int64 := ⟨fun x => toString x.toInt⟩
instance : GoShow UInt8 := ⟨fun x => toString x.toNat⟩
instance : GoShow UInt16 := ⟨fun x => toString x.toNat⟩
instance : GoShow UInt32 := ⟨fun x => toString x.toNat⟩
instance : GoShow UInt64 := ⟨fun x => toString x.toNat⟩
instance : GoShow Bool := ⟨fun b => if b then "true" else "false"⟩
instance : GoShow Unit := ⟨fun _ => "()"⟩
instance {α : Type} [GoShow α] : GoShow (Slice α) :=
  ⟨fun a => "[" ++ " ".intercalate (a.data.toList.map goShow) ++ "]"⟩

/-- The result of a call: the value, or `panic`. -/
def showResult {α : Type} (fmt : α → String) : GoM α → String
  | .ok v => fmt v
  | .error (.panic _) => "panic"

end Go2Lean
