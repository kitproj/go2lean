/-
The default proof tactic.
-/
import Go2Lean.Slice

/-- `go_verify` is the default proof of a generated specification.
It makes the verification conditions with `vcgen`, and then tries `go_int`
(integers, with `omega`), `grind`, and last `bv_decide` (bit vectors, with a
SAT solver) on each one.

`omega` and `grind` make proofs that the Lean kernel checks. A `bv_decide`
proof also trusts the compiled SAT proof checker: it adds a native axiom, and
`go2lean check` rejects it unless you permit it. Its use is to find
counterexamples. -/
macro "go_verify" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  vcgen [$defs,*]
  all_goals first
    | (go_int; done)
    | grind
    | bv_decide))
