/-
Proofs of the contracts in Errs.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import Examples.Gen.Errs

open Go2Lean Std.WP

namespace Examples.Errs

theorem KeyError.Error.correct : KeyError.Error.spec := by
  intro e
  go_verify [KeyError.Error]
go_spec KeyError.Error.correct

theorem KeyError.Unwrap.correct : KeyError.Unwrap.spec := by
  intro e
  go_verify [KeyError.Unwrap]
go_spec KeyError.Unwrap.correct

theorem Find.correct : Find.spec := by
  intro key
  vcgen [Find]
  all_goals go_norm
  all_goals simp_all
  all_goals decide
go_spec Find.correct

theorem Lookup.correct : Lookup.spec := by
  intro key code
  vcgen [Lookup]
  all_goals go_norm
  -- The KeyError wraps the error of Find: errors.Is looks through it.
  all_goals simp_all [KeyError.Unwrap]
  all_goals (try decide)
  all_goals grind
go_spec Lookup.correct

theorem IsNotFound.correct : IsNotFound.spec := by
  intro err
  go_verify [IsNotFound]
go_spec IsNotFound.correct

theorem IsNil.correct : IsNil.spec := by
  intro err
  go_verify [IsNil]
go_spec IsNil.correct

theorem CodeOf.correct : CodeOf.spec := by
  intro err
  go_verify [CodeOf]
go_spec CodeOf.correct

theorem LookupCode.correct : LookupCode.spec := by
  intro key code
  go_verify [LookupCode]
go_spec LookupCode.correct

theorem HasKeyError.correct : HasKeyError.spec := by
  intro key code
  go_verify [HasKeyError]
go_spec HasKeyError.correct

theorem AsInReturn.correct : AsInReturn.spec := by
  intro code
  go_verify [AsInReturn]
go_spec AsInReturn.correct

theorem Both.correct : Both.spec := by
  intro a b
  go_verify [Both]
go_spec Both.correct

theorem Joined.correct : Joined.spec := by
  intro a b
  go_verify [Joined]
go_spec Joined.correct

theorem UnwrapOnce.correct : UnwrapOnce.spec := by
  intro key
  go_verify [UnwrapOnce]
go_spec UnwrapOnce.correct

theorem UnwrapJoin.correct : UnwrapJoin.spec := by
  go_verify [UnwrapJoin]
go_spec UnwrapJoin.correct

theorem NewIsNotSentinel.correct : NewIsNotSentinel.spec := by
  go_verify [NewIsNotSentinel]
go_spec NewIsNotSentinel.correct

theorem PlainErrorf.correct : PlainErrorf.spec := by
  go_verify [PlainErrorf]
go_spec PlainErrorf.correct

theorem IsSyntax.correct : IsSyntax.spec := by
  intro s
  go_verify [IsSyntax]
go_spec IsSyntax.correct

theorem IsRange.correct : IsRange.spec := by
  intro s
  go_verify [IsRange]
go_spec IsRange.correct

theorem Text.correct : Text.spec := by
  intro err
  go_verify [Text]
go_spec Text.correct

theorem KeyText.correct : KeyText.spec := by
  intro key code
  go_verify [KeyText]
go_spec KeyText.correct

theorem CodeError.Error.correct : CodeError.Error.spec := by
  intro e
  go_verify [CodeError.Error]
go_spec CodeError.Error.correct

theorem FirstCode.correct : FirstCode.spec := by
  intro a b
  go_verify [FirstCode]
go_spec FirstCode.correct

theorem SecondCode.correct : SecondCode.spec := by
  intro a
  go_verify [SecondCode]
go_spec SecondCode.correct

theorem JoinText.correct : JoinText.spec := by
  intro a b
  go_verify [JoinText]
go_spec JoinText.correct

theorem MakeCodeError.correct : MakeCodeError.spec := by
  intro code msg
  go_verify [MakeCodeError]
go_spec MakeCodeError.correct

theorem NestedCode.correct : NestedCode.spec := by
  intro code
  vcgen [NestedCode]
  all_goals go_norm
  -- errors.As looks through the Unwrap method of the KeyError.
  all_goals simp_all [KeyError.Unwrap]
go_spec NestedCode.correct

end Examples.Errs
