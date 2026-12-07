/-
Proofs of the contracts in Fraction.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import Examples.Gen.Fraction
import Examples.Proofs.Numbers

open Go2Lean Std.WP

namespace Examples.Fraction

theorem Reduce.correct : Reduce.spec := by
  intro n d
  go_verify [Reduce]
go_spec Reduce.correct

end Examples.Fraction
