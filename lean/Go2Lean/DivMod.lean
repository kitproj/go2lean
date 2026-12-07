/-
Two tactics that help `omega` with Go integer facts.

* `go_nowrap` removes each `Int.bmod x (2^64)` (wrap-around) where `omega`
  shows that `x` is in range, that is, where there is no overflow.
* `go_divmod` adds facts about each `x / y` and `x % y` where `y` is not a
  literal. `omega` knows these operations only for a literal `y`.
-/
import Lean
import Go2Lean.Int

namespace Go2Lean

theorem ediv_nonneg' {x y : Int} : 0 ≤ x → 0 ≤ y → 0 ≤ x / y :=
  fun hx hy => Int.ediv_nonneg hx hy

theorem ediv_le_self' {x y : Int} : 0 ≤ x → 0 < y → x / y ≤ x :=
  fun hx _ => Int.ediv_le_self y hx

theorem ediv_lt_self' {x y : Int} : 0 < x → 1 < y → x / y < x :=
  fun hx hy => Int.ediv_lt_of_lt_mul (by omega) (by
    have : x * 1 < x * y := Int.mul_lt_mul_of_pos_left hy hx
    omega)

theorem le_ediv_self_iff {x y : Int} : 0 < y → (y ≤ x / y ↔ y * y ≤ x) :=
  fun hy => Int.le_ediv_iff_mul_le hy

theorem mul_self_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem le_mul_self' {a : Int} : 0 ≤ a → a ≤ a * a := fun h => by
  by_cases h0 : a = 0
  · subst h0; simp
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) h
    simpa using this

theorem lt_mul_self' {a : Int} : 1 < a → a < a * a := fun h => by
  have := Int.mul_lt_mul_of_pos_left h (show 0 < a by omega)
  simpa using this

theorem emod_nonneg' {x y : Int} : y ≠ 0 → 0 ≤ x % y :=
  fun hy => Int.emod_nonneg x hy

theorem emod_lt' {x y : Int} : 0 < y → x % y < y :=
  fun hy => Int.emod_lt_of_pos x hy

end Go2Lean

open Lean Elab Tactic Meta

/-- The subterms of the goal and the hypotheses for which `p` is true. -/
private def collectTerms (p : Expr → Bool) : TacticM (Array Expr) := withMainContext do
  let mut out : Array Expr := #[]
  let mut types : Array Expr := #[← getMainTarget]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      types := types.push d.type
  for ty in types do
    let ty ← instantiateMVars ty
    let mut stack := #[ty]
    while h : stack.size > 0 do
      let e := stack.back
      stack := stack.pop
      if p e && !out.contains e then out := out.push e
      match e with
      | .app f a => stack := stack.push f |>.push a
      | .mdata _ b => stack := stack.push b
      | .forallE _ d b _ => stack := stack.push d |>.push b
      | .lam _ d b _ => stack := stack.push d |>.push b
      | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
      | .proj _ _ b => stack := stack.push b
      | _ => pure ()
  return out

private def isBmod (e : Expr) : Bool := e.isAppOfArity ``Int.bmod 2 && !e.hasLooseBVars

private def isIntDivMod (e : Expr) : Bool :=
  (e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6) &&
  e.getArg! 0 == mkConst ``Int && !e.hasLooseBVars &&
  (e.getArg! 5).int?.isNone && (e.getArg! 5).nat?.isNone && !(e.getArg! 5).isAppOf ``OfNat.ofNat

/-- Prove `ty` with `omega` in the context of the main goal, or give `none`.
A failure leaves no error message. -/
private def proveByOmega (ty : Expr) : TacticM (Option Expr) := withMainContext do
  let m ← mkFreshExprMVar ty
  let saved ← saveState
  try
    let gs ← Lean.Elab.Tactic.run m.mvarId! (evalTactic (← `(tactic| omega)))
    if gs.isEmpty then
      return some (← instantiateMVars m)
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- Remove each `bmod` where `omega` shows that there is no overflow. -/
elab "go_nowrap" : tactic => do
  for _ in [0:64] do
    let terms ← collectTerms isBmod
    let mut progress := false
    for t in terms do
      let x := t.getArg! 0
      let m := t.getArg! 1
      -- Int.bmod_eq_of_le : -(m / 2) ≤ x → x < (m + 1) / 2 → x.bmod m = x
      let lem ← withMainContext <| mkAppOptM ``Int.bmod_eq_of_le #[x, m]
      let (args, _, eqTy) ← withMainContext <| forallMetaTelescopeReducing (← inferType lem)
      let some h1 ← proveByOmega (← inferType args[0]!) | continue
      let some h2 ← proveByOmega (← inferType args[1]!) | continue
      let pf := mkApp2 lem h1 h2
      liftMetaTactic fun g => g.withContext do
        let (_, g') ← (← g.assert `hnowrap eqTy pf).intro1P
        return [g']
      let h := mkIdent `hnowrap
      evalTactic (← `(tactic| ((try simp only [$h:ident] at *); try clear $h:ident)))
      progress := true
      break
    unless progress do return

private def isIntSquare (e : Expr) : Bool :=
  e.isAppOfArity ``HMul.hMul 6 && e.getArg! 0 == mkConst ``Int && !e.hasLooseBVars &&
  e.getArg! 4 == e.getArg! 5

/-- Add facts about each square `a * a`. `omega` reads a product of two
variables as one unknown value. -/
elab "go_square" : tactic => do
  for t in ← collectTerms isIntSquare do
    let a := t.getArg! 4
    for (l, explicit) in [(``Go2Lean.mul_self_nonneg', true), (``Go2Lean.le_mul_self', false),
        (``Go2Lean.lt_mul_self', false)] do
      liftMetaTactic fun g => g.withContext do
        let pf ← if explicit then mkAppM l #[a] else mkAppOptM l #[a]
        let (_, g') ← (← g.assert `hsquare (← inferType pf) pf).intro1P
        return [g']

/-- Add facts about each `x / y` and `x % y` where `y` is not a literal. -/
elab "go_divmod" : tactic => do
  let terms ← collectTerms isIntDivMod
  for t in terms do
    let x := t.getArg! 4
    let y := t.getArg! 5
    let lemmas := if t.isAppOf ``HDiv.hDiv then
        [``Go2Lean.ediv_nonneg', ``Go2Lean.ediv_le_self', ``Go2Lean.ediv_lt_self',
         ``Go2Lean.le_ediv_self_iff]
      else [``Go2Lean.emod_nonneg', ``Go2Lean.emod_lt']
    for l in lemmas do
      liftMetaTactic fun g => g.withContext do
        let pf ← mkAppOptM l #[x, y]
        let (_, g') ← (← g.assert `hdivmod (← inferType pf) pf).intro1P
        return [g']
