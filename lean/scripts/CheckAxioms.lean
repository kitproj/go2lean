/-
Fail if a theorem in the Go2Lean library or the examples uses `sorry` or an
axiom other than the three standard axioms of Lean.

Run: lake env lean --run scripts/CheckAxioms.lean
-/
import Lean

open Lean

/-- The axioms that a proof can use. `bv_decide` and `native_decide` proofs add
native axioms; they are not in this list. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The modules to check, and the name prefixes of their declarations. -/
def roots : List Name := [`Go2Lean, `Examples]

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let imports : Array Import := (roots.map fun r => ({ module := r } : Import)).toArray
  let env ← importModules imports {} (trustLevel := 1024)
  let isThm : ConstantInfo → Bool
    | .thmInfo _ => true
    | _ => false
  let thms := env.constants.toList.filterMap fun (n, ci) =>
    if isThm ci && roots.contains n.getRoot && !n.isInternalDetail then some n else none
  let mut bad := 0
  for n in thms do
    let axs ← (collectAxioms n : CoreM (Array Name)).toIO'
      { fileName := "CheckAxioms", fileMap := default } { env }
    let extra := axs.filter (!allowedAxioms.contains ·)
    unless extra.isEmpty do
      IO.eprintln s!"{n} uses {extra.toList}"
      bad := bad + 1
  IO.println s!"checked {thms.length} theorems, {bad} with sorry or other axioms"
  return if bad == 0 then 0 else 1
