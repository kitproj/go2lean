import examples.numbers.numbers_gen

open Go2Lean Std.WP

namespace examples.numbers

theorem Gcd.correct : Gcd.spec := by
  intro a b
  go_verify [Gcd]
go_spec Gcd.correct

theorem IsPrime.correct : IsPrime.spec := by
  intro n
  vcgen [IsPrime]
  all_goals (try go_auto)
  -- The loop is done, with n / i < i: a divisor d with d ≤ n / d is less
  -- than i, and the invariant says that no such d divides n.
  case vc9 =>
    go_norm
    rename_i d _ _ _ _ hd _ hinv
    obtain ⟨⟨⟨hi2, _⟩, hall⟩, hlt⟩ := hinv
    apply hall d ⟨hd.1, ?_⟩
    have hdd : d * d ≤ n.toInt := (Int.le_ediv_iff_mul_le (by omega)).mp hd.2
    have hii : n.toInt < i.toInt * i.toInt := (Int.ediv_lt_iff_lt_mul (by omega)).mp hlt
    false_or_by_contra
    have h1 : i.toInt * i.toInt ≤ d * d := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  -- The return: i divides n, and i ≤ n / i.
  case vc14 =>
    go_norm
    rename_i q r _ hq hr hinv hle _ _ _ _ _ _ _ hn h
    obtain ⟨hmb, hall, hret, hpost⟩ := hinv
    obtain ⟨⟨hi2, hin⟩, hall⟩ := hall hret
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hq
    have hq0 : 0 ≤ n.toInt / i.toInt := Int.ediv_nonneg (by omega) (by omega)
    have hqn : n.toInt / i.toInt ≤ n.toInt := Int.ediv_le_self _ (by omega)
    rw [Int.bmod_eq_of_le (by omega) (by omega)] at hq
    exact fun _ => ⟨i.toInt, ⟨hi2, by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega⟩, by omega⟩
  -- A step: i does not divide n, so no d < i + 1 does.
  case vc15 =>
    go_norm
    rename_i q r _ hq hr hinv hle _ _ _ _ _ _ _ hn h
    obtain ⟨hmb, hall, hret, hpost⟩ := hinv
    obtain ⟨⟨hi2, hin⟩, hall⟩ := hall hret
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hq
    have hq0 : 0 ≤ n.toInt / i.toInt := Int.ediv_nonneg (by omega) (by omega)
    have hqn : n.toInt / i.toInt ≤ n.toInt := Int.ediv_le_self _ (by omega)
    rw [Int.bmod_eq_of_le (by omega) (by omega)] at hq
    have : i.toInt * i.toInt ≤ n.toInt := (Int.le_ediv_iff_mul_le (by omega)).mp (by omega)
    have : i.toInt * 2 ≤ i.toInt * i.toInt := Int.mul_le_mul_of_nonneg_left hi2 (by omega)
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
    refine ⟨by omega, fun _ => ⟨⟨by omega, by omega⟩, ?_⟩, hret, hpost⟩
    intro d hd
    by_cases hdi : d < i.toInt
    · exact hall d ⟨hd.1, hdi⟩
    · have : d = i.toInt := by omega
      subst this
      omega
go_spec IsPrime.correct

theorem Isqrt.correct : Isqrt.spec := by
  intro n
  go_verify [Isqrt]
go_spec Isqrt.correct

theorem SumMax.correct : SumMax.spec := by
  intro xs
  go_verify [SumMax]
go_spec SumMax.correct

theorem Lookup.correct : Lookup.spec := by
  intro xs idx x
  go_verify [Lookup]
go_spec Lookup.correct

end examples.numbers
