/-
Go strings and `error` values (issue #12).

A Go string is a sequence of bytes that cannot change. `len(s)` is the number
of bytes, and `s[i]` is a byte. A string literal is its UTF-8 bytes. `range`
over a string decodes UTF-8 runes, as Go does: a byte that does not start a
valid encoding gives the rune U+FFFD and a width of one byte.

An `error` value is `none` (nil) or `some e`, where `e.msg` is the text that
`err.Error()` gives. Only `errors.New` makes one. Two errors that are not nil
are not compared: in Go, each `errors.New` makes a new pointer.
-/
import Go2Lean.Monad
import Go2Lean.Int
import Go2Lean.Slice
import Go2Lean.Ops

open Std.WP

namespace Go2Lean

/-- A Go `string`: its bytes. -/
structure GoString where
  data : Array UInt8
  size_lt : data.size < 2 ^ 63

namespace GoString

instance : DecidableEq GoString := fun a b =>
  if h : a.data = b.data then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro e; subst e; exact h rfl)

/-- The Go zero value of a string is "". -/
instance : Inhabited GoString := ⟨⟨#[], by simp⟩⟩

instance : Repr GoString := ⟨fun s _ => repr (String.fromUTF8! (ByteArray.mk s.data))⟩

/-- A string from its bytes. The translator writes a literal with this. -/
def ofList (l : List UInt8) (h : l.length < 2 ^ 63 := by decide) : GoString :=
  ⟨l.toArray, by simpa using h⟩

/-- The number of bytes, as a `Nat`. Specifications use this. -/
abbrev size (s : GoString) : Nat := s.data.size

@[go_simp] theorem size_eq (s : GoString) : s.size = s.data.size := rfl

/-- `s == ""`: the string has no bytes. -/
@[go_simp] theorem eq_default_iff (s : GoString) : s = default ↔ s.data.size = 0 := by
  constructor
  · intro h; subst h; rfl
  · intro h
    cases s with
    | mk data hlt =>
      have : data = #[] := Array.eq_empty_of_size_eq_zero h
      subst this; rfl

/-- Byte `i`, for specifications. -/
abbrev at! (s : GoString) (i : Nat) : UInt8 := s.data[i]!

/-- Go `len(s)`. -/
def len (s : GoString) : GoInt := Int64.ofNat s.data.size

@[simp, go_simp] theorem toInt_len (s : GoString) : s.len.toInt = s.size := by
  have := s.size_lt
  simp only [len, Int64.toInt_ofNat', Int64.size]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Go `s[i]`. It panics if `i` is not in range. -/
def get (s : GoString) (i : GoInt) : GoM UInt8 :=
  if 0 ≤ i.toInt ∧ i.toInt < s.size then pure (s.at! i.toInt.toNat)
  else throw (.panic "index out of range")

@[spec] theorem get_spec (s : GoString) (i : GoInt) :
    ⦃ 0 ≤ i.toInt ∧ i.toInt < s.size ⦄ s.get i ⦃ fun r => r = s.at! i.toInt.toNat ⦄ := by
  vcgen [get]
  contradiction

/-- Go `a < b` on strings: the order of the bytes, as `bytes.Compare`. -/
def lt (a b : GoString) : Prop := List.Lex (· < ·) a.data.toList b.data.toList

instance : LT GoString := ⟨lt⟩

instance (a b : GoString) : Decidable (a < b) :=
  inferInstanceAs (Decidable (List.Lex (· < ·) a.data.toList b.data.toList))

instance : LE GoString := ⟨fun a b => ¬ b < a⟩

instance (a b : GoString) : Decidable (a ≤ b) := inferInstanceAs (Decidable (¬ b < a))

/-! ## Runes -/

/-- Decode one rune at byte `i`, as Go's `utf8.DecodeRune`: the rune and its
width in bytes. An encoding that is not valid gives U+FFFD and a width of 1. -/
def decodeAt (b : Array UInt8) (i : Nat) : Int32 × Nat :=
  let byte (k : Nat) : Nat := (b.getD (i + k) 0).toNat
  let cont (k : Nat) : Bool := i + k < b.size && byte k / 64 == 2
  let c0 := byte 0
  let bad : Int32 × Nat := (0xFFFD, 1)
  if c0 < 0x80 then (Int32.ofNat c0, 1)
  else if c0 < 0xC2 then bad
  else if c0 < 0xE0 then
    if cont 1 then (Int32.ofNat ((c0 % 32) * 64 + byte 1 % 64), 2) else bad
  else if c0 < 0xF0 then
    let lo := if c0 == 0xE0 then 0xA0 else 0x80
    let hi := if c0 == 0xED then 0x9F else 0xBF
    if i + 1 < b.size && lo ≤ byte 1 && byte 1 ≤ hi && cont 2 then
      (Int32.ofNat ((c0 % 16) * 4096 + (byte 1 % 64) * 64 + byte 2 % 64), 3)
    else bad
  else if c0 < 0xF5 then
    let lo := if c0 == 0xF0 then 0x90 else 0x80
    let hi := if c0 == 0xF4 then 0x8F else 0xBF
    if i + 1 < b.size && lo ≤ byte 1 && byte 1 ≤ hi && cont 2 && cont 3 then
      (Int32.ofNat ((c0 % 8) * 262144 + (byte 1 % 64) * 4096 + (byte 2 % 64) * 64 + byte 3 % 64), 4)
    else bad
  else bad

/-- The runes of `b` from byte `i`, with the index of the first byte of each. -/
def runesFrom (b : Array UInt8) (i : Nat) : List (Nat × Int32) :=
  if h : i < b.size then
    (i, (decodeAt b i).1) :: runesFrom b (i + max (decodeAt b i).2 1)
  else []
termination_by b.size - i
decreasing_by have : 1 ≤ max (decodeAt b i).2 1 := Nat.le_max_right _ _; omega

theorem length_runesFrom (b : Array UInt8) (i : Nat) : (runesFrom b i).length ≤ b.size - i := by
  rw [runesFrom]
  split
  · have := length_runesFrom b (i + max (decodeAt b i).2 1)
    have : 1 ≤ max (decodeAt b i).2 1 := Nat.le_max_right _ _
    simp only [List.length_cons]
    omega
  · simp
termination_by b.size - i
decreasing_by have : 1 ≤ max (decodeAt b i).2 1 := Nat.le_max_right _ _; omega

/-- What `for i, r := range s` gives: the byte index and the rune, in order. -/
def runes (s : GoString) : List (GoInt × Int32) :=
  (runesFrom s.data 0).map fun (i, r) => (Int64.ofNat i, r)

/-- A string has no more runes than bytes. `go_bounds` adds this fact. -/
theorem size_runeSlice_le' (s : GoString) : s.runes.length ≤ s.data.size := by
  have := length_runesFrom s.data 0
  simp only [runes, List.length_map]; omega

/-- The runes of a `range` loop, as a slice. -/
def runeSlice (s : GoString) : Slice (GoInt × Int32) :=
  ⟨s.runes.toArray, by
    have := length_runesFrom s.data 0
    have := s.size_lt
    simp only [runes, List.size_toArray, List.length_map]; omega⟩

end GoString

/-! ## Bytes

A byte of a string is a `UInt8`. These lemmas move byte facts to `Nat`, for
`omega`. -/

attribute [go_simp] UInt8.lt_iff_toNat_lt UInt8.le_iff_toNat_le

@[go_simp] theorem uint8_toNat_sub (a b : UInt8) : (a - b).toNat = (256 - b.toNat + a.toNat) % 256 :=
  UInt8.toNat_sub a b

@[go_simp] theorem uint8_toNat_ofNat (n : Nat) : (OfNat.ofNat n : UInt8).toNat = n % 256 :=
  UInt8.toNat_ofNat

/-- `int(c)` for a byte `c`: no change of the value. -/
@[go_simp] theorem conv_uint8_int64 (x : UInt8) : (conv x : Int64).toInt = x.toNat := by
  have := UInt8.toNat_lt x
  show (Int64.ofInt (x.toNat : Int)).toInt = x.toNat
  rw [Int64.toInt_ofInt]
  exact Int.bmod_eq_of_le (by simp) (by simp; omega)

/-- `x >> k` on a byte. -/
@[go_simp] theorem uint8_toNat_shiftRight (a b : UInt8) : (a >>> b).toNat = a.toNat / 2 ^ (b.toNat % 8) := by
  rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

/-! `x & m` on a byte, for a mask `m = 2^k - 1`: `x % 2^k`. -/
@[go_simp] theorem uint8_and_1 (a : UInt8) : (a &&& 1).toNat = a.toNat % 2 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 1
@[go_simp] theorem uint8_and_3 (a : UInt8) : (a &&& 3).toNat = a.toNat % 4 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 2
@[go_simp] theorem uint8_and_7 (a : UInt8) : (a &&& 7).toNat = a.toNat % 8 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 3
@[go_simp] theorem uint8_and_15 (a : UInt8) : (a &&& 15).toNat = a.toNat % 16 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 4
@[go_simp] theorem uint8_and_31 (a : UInt8) : (a &&& 31).toNat = a.toNat % 32 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 5
@[go_simp] theorem uint8_and_63 (a : UInt8) : (a &&& 63).toNat = a.toNat % 64 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 6
@[go_simp] theorem uint8_and_127 (a : UInt8) : (a &&& 127).toNat = a.toNat % 128 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 7

attribute [go_simp] UInt32.lt_iff_toNat_lt UInt32.le_iff_toNat_le

/-- `uint32(r)` for a rune `r`: the value modulo 2^32. -/
@[go_simp] theorem conv_int32_uint32 (x : Int32) : (conv x : UInt32).toNat = (x.toInt % 4294967296).toNat := by
  show (UInt32.ofInt x.toInt).toNat = _
  simp only [UInt32.ofInt, UInt32.toNat_ofNat']
  have h1 : 0 ≤ x.toInt % 4294967296 := Int.emod_nonneg _ (by decide)
  have h2 : x.toInt % 4294967296 < 4294967296 := Int.emod_lt_of_pos _ (by decide)
  omega

/-- `byte(r)` for a rune `r`: the value modulo 256. -/
@[go_simp] theorem conv_int32_uint8 (x : Int32) : (conv x : UInt8).toNat = (x.toInt % 256).toNat := by
  show (UInt8.ofInt x.toInt).toNat = _
  simp only [UInt8.ofInt, UInt8.toNat_ofNat']
  have h1 : 0 ≤ x.toInt % 256 := Int.emod_nonneg _ (by decide)
  have h2 : x.toInt % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  omega

/-- Go `max(a, b)` on `int`. -/
@[go_simp] theorem int64_toInt_max (a b : Int64) : (max a b).toInt = max a.toInt b.toInt := by
  show (if a ≤ b then b else a).toInt = _
  split <;> rename_i h <;> rw [Int64.le_iff_toInt_le] at h <;> omega

/-- A Go `error` value that is not nil. -/
structure Err where
  msg : GoString
  deriving DecidableEq, Inhabited, Repr

/-- Go `errors.New(msg)`. -/
def errorsNew (msg : GoString) : Option Err := some ⟨msg⟩

@[simp, go_simp] theorem errorsNew_ne_none (msg : GoString) : (errorsNew msg = none) ↔ False := by
  simp [errorsNew]

@[simp, go_simp] theorem errorsNew_isSome (msg : GoString) : (errorsNew msg).isSome = true := rfl

/-- Go `err.Error()`. It panics if `err` is nil. -/
def Err.error (e : Option Err) : GoM GoString :=
  match e with
  | some e => pure e.msg
  | none => throw (.panic "invalid memory address or nil pointer dereference")

@[spec] theorem Err.error_spec (e : Option Err) :
    ⦃ e.isSome = true ⦄ Err.error e ⦃ fun r => some (Err.mk r) = e ⦄ := by
  cases e <;> vcgen [Err.error] <;> simp_all

theorem GoString.size_runeSlice_le (s : GoString) : s.runeSlice.data.size ≤ s.data.size := by
  simp only [GoString.runeSlice, List.size_toArray]
  exact GoString.size_runeSlice_le' s

end Go2Lean
