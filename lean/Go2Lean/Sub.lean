/-
Slice expressions `a[lo:hi]` and `s[lo:hi]`, and the conversions between
`string` and `[]byte`.

In the model each of them is a copy. For a string this is the same as Go,
because a string cannot change. For a slice it is the same as Go when no
write can be seen through the copy: the translator permits a slice
expression only in a function that writes no slice and does not return it
(see `docs/subset.md`).

`hi` must not be more than `len(a)`. Go permits `hi` up to `cap(a)`; the
model has no capacity, so it panics there. Thus a proof that the model does
not panic is also true for Go.
-/
import Go2Lean.Slice
import Go2Lean.Str

open Std.WP

set_option linter.unusedSectionVars false

namespace Go2Lean

theorem getElem!_extract' {α : Type} [Inhabited α] (a : Array α) (lo hi k : Nat)
    (hk : k < min hi a.size - lo) : (a.extract lo hi)[k]! = a[lo + k]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split <;> simp_all <;> omega

namespace Slice

variable {α : Type}

/-- Go `a[lo:hi]`, as a copy. It panics if `0 ≤ lo ≤ hi ≤ len(a)` is false. -/
def slice (a : Slice α) (lo hi : GoInt) : GoM (Slice α) :=
  if 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size then
    pure ⟨a.data.extract lo.toInt.toNat hi.toInt.toNat, by
      have := a.size_lt
      simp only [Array.size_extract]; omega⟩
  else throw (.panic "slice bounds out of range")

@[spec] theorem slice_spec [Inhabited α] (a : Slice α) (lo hi : GoInt) :
    ⦃ 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ⦄ a.slice lo hi
    ⦃ fun r => (r.size : Int) = hi.toInt - lo.toInt ∧
        ∀ k : Nat, k < r.size → r.at! k = a.at! (lo.toInt.toNat + k) ⦄ := by
  vcgen [slice]
  case vc1 h =>
    simp only [Array.size_extract, Nat.min_def, Go2Lean.natCast_eq_cast] at *
    split <;> omega
  case vc2 h k hk =>
    simp only [Array.size_extract] at hk
    exact getElem!_extract' _ _ _ _ hk
  case vc3 => contradiction

/-- Go `a[lo:hi:max]`. The model has no capacity (it is the length), so it
panics if `max ≤ len(a)` is false; Go panics only if `max ≤ cap(a)` is false.
The value is `a[lo:hi]`. -/
def slice3 (a : Slice α) (lo hi max : GoInt) : GoM (Slice α) :=
  if hi.toInt ≤ max.toInt ∧ max.toInt ≤ a.size then a.slice lo hi
  else throw (.panic "slice bounds out of range")

@[spec] theorem slice3_spec [Inhabited α] (a : Slice α) (lo hi max : GoInt) :
    ⦃ 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ max.toInt ∧ max.toInt ≤ a.size ⦄ a.slice3 lo hi max
    ⦃ fun r => (r.size : Int) = hi.toInt - lo.toInt ∧
        ∀ k : Nat, k < r.size → r.at! k = a.at! (lo.toInt.toNat + k) ⦄ := by
  vcgen [slice3]
  case vc1 h =>
    simp only [Array.size_extract, Nat.min_def, Go2Lean.natCast_eq_cast] at *
    split <;> omega
  case vc2 h k hk =>
    simp only [Array.size_extract] at hk
    exact getElem!_extract' _ _ _ _ hk
  all_goals simp_all <;> omega

end Slice

namespace GoString

/-- Go `s[lo:hi]`. It panics if `0 ≤ lo ≤ hi ≤ len(s)` is false. -/
def slice (s : GoString) (lo hi : GoInt) : GoM GoString :=
  if 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ s.size then
    pure ⟨s.data.extract lo.toInt.toNat hi.toInt.toNat, by
      have := s.size_lt
      simp only [Array.size_extract]; omega⟩
  else throw (.panic "slice bounds out of range")

@[spec] theorem slice_spec (s : GoString) (lo hi : GoInt) :
    ⦃ 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ s.size ⦄ s.slice lo hi
    ⦃ fun r => (r.size : Int) = hi.toInt - lo.toInt ∧
        ∀ k : Nat, k < r.size → r.at! k = s.at! (lo.toInt.toNat + k) ⦄ := by
  vcgen [slice]
  case vc1 h =>
    simp only [Array.size_extract, Nat.min_def, Go2Lean.natCast_eq_cast] at *
    split <;> omega
  case vc2 h k hk =>
    simp only [Array.size_extract] at hk
    exact getElem!_extract' _ _ _ _ hk
  case vc3 => contradiction

/-- Go `string(p)` for `p []byte`: a copy of the bytes. -/
def ofSlice (p : Slice UInt8) : GoString := ⟨p.data, p.size_lt⟩

/-- Go `[]byte(s)`: a copy of the bytes. -/
def toSlice (s : GoString) : Slice UInt8 := ⟨s.data, s.size_lt⟩

@[simp, go_simp] theorem data_ofSlice (p : Slice UInt8) : (ofSlice p).data = p.data := rfl
@[simp, go_simp] theorem data_toSlice (s : GoString) : (toSlice s).data = s.data := rfl

end GoString

end Go2Lean
