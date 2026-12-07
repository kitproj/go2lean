/-
The `go_spec` command.

The generated file states the contract of a Go function `F` as a definition,
`F.spec`. The proof file proves `theorem F.correct : F.spec`. `vcgen` cannot use
`F.correct` as a spec directly, because its type is the name `F.spec`, not a
Hoare triple. `go_spec F.correct` adds a copy `F.correct.triple` with the
unfolded type, and gives it the `spec` attribute. Then a proof of a function
that calls `F` uses the contract of `F`.
-/
import Lean
import Std.WP

open Lean Elab Command Meta

/-- Register a proved contract as a `vcgen` spec. -/
elab "go_spec " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo n
  let ty ← liftTermElabM <| whnfR ci.type
  let tn := n ++ `triple
  liftCoreM <| addDecl <| .thmDecl {
    name := tn
    levelParams := ci.levelParams
    type := ty
    value := mkConst n (ci.levelParams.map mkLevelParam) }
  elabCommand (← `(attribute [spec] $(mkIdent tn)))
