/-
The `go_simp` lemma set. `go_norm` uses it, and library files add lemmas to it,
for example `Slice.toInt_len`. Lean requires a simp set to be registered in its
own module.
-/
import Lean

register_simp_attr go_simp
