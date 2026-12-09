/-
Proofs of the contracts in Floats.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import Examples.Gen.Floats

open Go2Lean Std.WP

namespace Examples.Floats

theorem Celsius.Fahrenheit.correct : Celsius.Fahrenheit.spec := by
  intro c
  go_verify [Celsius.Fahrenheit]
go_spec Celsius.Fahrenheit.correct

theorem Dist.correct : Dist.spec := by
  intro a b
  go_verify [Dist]
go_spec Dist.correct

theorem Mean.correct : Mean.spec := by
  intro xs
  go_verify [Mean]
go_spec Mean.correct

theorem Percent.correct : Percent.spec := by
  intro part total
  go_verify [Percent]
go_spec Percent.correct

theorem Classify.correct : Classify.spec := by
  intro x
  go_verify [Classify]
go_spec Classify.correct

theorem Round.correct : Round.spec := by
  intro x
  go_verify [Round]
go_spec Round.correct

theorem Clamp.correct : Clamp.spec := by
  intro x lo hi
  go_verify [Clamp]
go_spec Clamp.correct

theorem NaNToZero.correct : NaNToZero.spec := by
  intro x
  go_verify [NaNToZero]
go_spec NaNToZero.correct

theorem Halve.correct : Halve.spec := by
  intro x
  go_verify [Halve]
go_spec Halve.correct

theorem Widen.correct : Widen.spec := by
  intro x
  go_verify [Widen]
go_spec Widen.correct

theorem Narrow.correct : Narrow.spec := by
  intro x
  go_verify [Narrow]
go_spec Narrow.correct

theorem Scale.correct : Scale.spec := by
  intro x n
  go_verify [Scale]
go_spec Scale.correct

theorem Format.correct : Format.spec := by
  intro x
  go_verify [Format]
go_spec Format.correct

theorem Limits.correct : Limits.spec := by
  intro sign
  go_verify [Limits]
go_spec Limits.correct

theorem Total.correct : Total.spec := by
  intro xs n
  go_verify [Total]
go_spec Total.correct

end Examples.Floats
