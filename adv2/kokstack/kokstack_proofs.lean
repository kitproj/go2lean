/-
Proofs of the contracts of package kokstack.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import adv2.kokstack.kokstack_gen

open Go2Lean Std.WP

namespace adv2.kokstack

theorem E.Error.correct : E.Error.spec := by
  intro e
  go_verify [E.Error]
go_spec E.Error.correct

end adv2.kokstack
