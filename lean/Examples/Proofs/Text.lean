/-
Proofs of the contracts in Text.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import Examples.Gen.Text

open Go2Lean Std.WP

namespace Examples.Text

theorem Join3.correct : Join3.spec := by
  intro a sep b
  go_verify [Join3]
go_spec Join3.correct

theorem Split.correct : Split.spec := by
  intro s sep
  go_verify [Split]
go_spec Split.correct

theorem Port.correct : Port.spec := by
  intro s
  vcgen [Port]
  rename_i v e h
  have hd := Strconv.parseUint_decimal s 16 (by decide)
  have h16 : (16 : Int64).toInt.toNat = 16 := by decide
  rw [← h, h16] at hd
  simp only [Nat.reducePow] at hd
  obtain ⟨h1, h2, h3⟩ := hd
  refine ⟨by rw [h1]; omega, fun he => ?_⟩
  rw [conv_uint64_uint16, Nat.mod_eq_of_lt h3]
  exact h2 he
go_spec Port.correct

theorem Hex64.correct : Hex64.spec := by
  intro s
  go_verify [Hex64]
go_spec Hex64.correct

theorem Bin.correct : Bin.spec := by
  intro s
  go_verify [Bin]
go_spec Bin.correct

theorem Base36.correct : Base36.spec := by
  intro s
  go_verify [Base36]
go_spec Base36.correct

theorem BadBitSize.correct : BadBitSize.spec := by
  intro s
  vcgen [BadBitSize]
  rename_i v e h
  have := Strconv.parseUint_bitSize_err s 10 65 (by decide)
  rw [← h] at this
  exact this
go_spec BadBitSize.correct

theorem Errorf.correct : Errorf.spec := by
  intro s n
  go_verify [Errorf]
go_spec Errorf.correct

theorem HasPrefix.correct : HasPrefix.spec := by
  intro s «prefix»
  vcgen [HasPrefix]
  rename_i r h
  rw [r.1] at h
  have := Strings.hasPrefix_size s «prefix» h
  simp only [GoString.size, Go2Lean.natCast_eq_cast] at *
  omega
go_spec HasPrefix.correct

theorem Index.correct : Index.spec := by
  intro s sub
  vcgen [Index]
  all_goals
    subst_vars
    have := Strings.indexGo_spec s sub
    simp only [GoString.size, Go2Lean.natCast_eq_cast] at *
    omega
go_spec Index.correct

theorem Cut.correct : Cut.spec := by
  intro s sep
  vcgen [Cut]
  rename_i b a f h
  have := Strings.cut_spec s sep
  rw [← h] at this
  simp only at this
  simp only [GoString.size, GoString.eq_default_iff, Go2Lean.natCast_eq_cast] at *
  refine ⟨fun hf => by have := this.1 hf; omega, fun hf => ?_⟩
  have ⟨h1, h2⟩ := this.2 (by simpa using hf)
  exact ⟨h1, by rw [h2]⟩
go_spec Cut.correct

end Examples.Text
