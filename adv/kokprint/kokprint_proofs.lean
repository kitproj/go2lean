/-
Proofs of the contracts of package kokprint.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import adv.kokprint.kokprint_gen

open Go2Lean Std.WP

namespace adv.kokprint

theorem E.Error.correct : E.Error.spec := by
  intro e
  go_verify [E.Error]
go_spec E.Error.correct

end adv.kokprint
