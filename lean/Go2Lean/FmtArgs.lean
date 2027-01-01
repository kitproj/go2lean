/-
`fmt.Sprintf(format, args...)`: the arguments are the elements of a slice
(#1630). An element can hold a pointer, and the program can write the memory
behind it between two calls. fmt also calls the `Format`, `String` and `Error`
methods of the elements. So the text is not a function of the arguments of the
model: each call takes a new tick of the world, and a proof knows nothing of the
text, not even that two calls give the same one.
[Go 1.24.11, fmt/print.go](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L238-L243)
-/
import Go2Lean.Strings

open Std.WP

set_option linter.unusedVariables false

namespace Go2Lean

/-- The text that `fmt.Sprintf` makes of a slice of arguments at a tick. -/
opaque sprintfArgsText : Nat → GoString :=
  fun k => placeholderAt "sprintfArgsText" k fun _ => default

namespace Std

/-- Go `fmt.Sprintf(format, args...)`. Status: havoc. -/
def fmtSprintfArgs {α : Type} (format : GoString) (args : Slice α) : GoIO GoString := do
  return sprintfArgsText (← World.fresh)

theorem fmtSprintfArgs_run {α : Type} (format : GoString) (args : Slice α) (w : World) :
    (fmtSprintfArgs format args).run w =
      .ok (sprintfArgsText w.tick, { tick := w.tick + 1 }) := rfl

@[spec] theorem fmtSprintfArgs_spec {α : Type} (format : GoString) (args : Slice α) :
    ⦃ fun _ => True ⦄ fmtSprintfArgs format args ⦃ fun _ _ => True ⦄ := by
  vcgen [fmtSprintfArgs, World.fresh]

end Std

end Go2Lean
