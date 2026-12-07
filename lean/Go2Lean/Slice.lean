/-
Go slices, with value semantics.

In M0 to M2 a slice is a value: an array. The translator rejects Go code where
two slices share memory and the sharing is visible (issue #3). Stage C
(issue #5) adds shared backing arrays.

A Go length is an `int`, so it is less than 2^63. `Slice` keeps that fact.
-/
import Go2Lean.Monad
import Go2Lean.Int

open Std.WP

namespace Go2Lean

/-- A Go slice `[]α`. -/
structure Slice (α : Type) where
  data : Array α
  size_lt : data.size < 2 ^ 63

namespace Slice

variable {α : Type}

/-- The Go zero value of a slice type is an empty (nil) slice. -/
instance : Inhabited (Slice α) := ⟨⟨#[], by simp⟩⟩

/-- Make a slice from a list. For tests and examples. -/
def ofList (l : List α) (h : l.length < 2 ^ 63 := by decide) : Slice α :=
  ⟨l.toArray, by simpa using h⟩

/-- The number of elements, as a `Nat`. Specifications use this. -/
abbrev size (a : Slice α) : Nat := a.data.size

/-- Element `i` of the slice, for specifications. `Inhabited α` is the Go zero value. -/
abbrev at! [Inhabited α] (a : Slice α) (i : Nat) : α := a.data[i]!

/-- Go `len(a)`. -/
def len (a : Slice α) : GoInt := Int64.ofNat a.data.size

@[simp, go_simp] theorem toInt_len (a : Slice α) : a.len.toInt = a.size := by
  have := a.size_lt
  simp only [len, Int64.toInt_ofNat', Int64.size]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Go `a[i]`. It panics if `i` is not in range. -/
def get [Inhabited α] (a : Slice α) (i : GoInt) : GoM α :=
  if 0 ≤ i.toInt ∧ i.toInt < a.size then pure (a.at! i.toInt.toNat)
  else throw (.panic "index out of range")

@[spec] theorem get_spec [Inhabited α] (a : Slice α) (i : GoInt) :
    ⦃ 0 ≤ i.toInt ∧ i.toInt < a.size ⦄ a.get i ⦃ fun r => r = a.at! i.toInt.toNat ⦄ := by
  vcgen [get]
  contradiction

end Slice

end Go2Lean
