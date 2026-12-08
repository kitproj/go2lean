/-
The default proof tactic.
-/
import Go2Lean.Slice
import Go2Lean.DivMod
import Go2Lean.Ptr
import Go2Lean.GoSpec
import Go2Lean.Funcs

/-- After `go_nowrap`, a Go `/` or `%` (truncating) on a value that is not
negative is the Lean `/` or `%`, which `go_divmod` knows. -/
macro "go_tmod" : tactic => `(tactic| (try simp (disch := omega) only
  [Int.tmod_eq_emod_of_nonneg, Int.tdiv_eq_ediv_of_nonneg] at *))

/-- Remove `True` parts that the other steps leave, because `omega` does not
read them. -/
macro "go_clean" : tactic => `(tactic| (try simp only [and_true, true_and, iff_true, true_iff,
  not_false_eq_true, iff_self] at *))

/-- `go_auto` tries the automatic steps of `go_verify` on the main goal. If
they do not prove it, the goal stays as it was, for a proof by hand. -/
macro "go_auto" : tactic => `(tactic| (
  first
    | (go_norm <;> go_divmod <;> go_square <;> go_nowrap <;> go_divmod <;> go_square <;> omega)
    | (go_norm <;> go_heap <;> go_fieldbounds <;> go_divmod <;> go_square <;> go_nowrap <;>
        go_tmod <;> go_divmod <;> go_clean <;> omega)
    | (go_norm <;> go_heap <;> go_fieldbounds <;> go_nowrap <;> go_tmod <;> go_divmod <;>
        go_inst <;> go_nowrap <;> go_clean <;> omega)
    | (go_norm <;> simp_all <;> go_fieldbounds <;> go_divmod <;> go_nowrap <;> omega)
    | (go_norm <;> go_heap <;> go_fieldbounds <;> go_divmod <;> go_nowrap <;>
        ((repeat' apply And.intro) <;> first | assumption | omega))
    | (go_norm <;> simp_all <;> done)
    | (go_norm <;> go_subst_toInt <;> grind)
    | grind
    | skip))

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
  all_goals (try go_fn_inst)
  all_goals first
    | (go_norm <;> go_divmod <;> go_square <;> go_nowrap <;> go_divmod <;> go_square <;> omega)
    | (go_norm <;> go_heap <;> go_fieldbounds <;> go_divmod <;> go_square <;> go_nowrap <;>
        go_tmod <;> go_divmod <;> go_clean <;> omega)
    | (go_norm <;> go_heap <;> go_fieldbounds <;> go_nowrap <;> go_tmod <;> go_divmod <;>
        go_inst <;> go_nowrap <;> go_clean <;> omega)
    | (go_norm <;> simp_all <;> go_fieldbounds <;> go_divmod <;> go_nowrap <;> omega)
    | (go_norm <;> go_heap <;> go_fieldbounds <;> go_divmod <;> go_nowrap <;>
        ((repeat' apply And.intro) <;> first | assumption | omega))
    | (go_norm <;> simp_all <;> done)
    | (go_norm <;> go_subst_toInt <;> grind)
    | grind
    | bv_decide
    | (go_norm <;> fail "go_verify could not prove this condition. \
        Write its proof by hand in the proof file, or correct the contract or the code.")))
