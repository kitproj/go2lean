import Examples.Gen.Numbers

open Go2Lean Std.WP

namespace Examples.Numbers

theorem Gcd.correct : Gcd.spec := by
  intro a b
  go_verify [Gcd]
go_spec Gcd.correct

theorem IsPrime.correct : IsPrime.spec := by
  intro n
  go_verify [IsPrime]
go_spec IsPrime.correct

theorem Isqrt.correct : Isqrt.spec := by
  intro n
  go_verify [Isqrt]
go_spec Isqrt.correct

end Examples.Numbers
