/-
Models of Go string functions: string `+`, the `strings` and `strconv`
functions in the table, and `fmt.Errorf`.

Each model is a Lean function that computes what the Go function computes.
Its spec is proved here. The differential test (`go2lean run-diff`) compares
each model with Go.

| Go | Model |
|---|---|
| `a + b` on strings | `GoString.concat` |
| `strings.Split(s, sep)` | `Std.stringsSplit` (`Strings.split`) |
| `strings.HasPrefix(s, prefix)` | `Std.stringsHasPrefix` |
| `strings.Index(s, substr)` | `Std.stringsIndex` (`Strings.index`) |
| `strings.Cut(s, sep)` | `Std.stringsCut` |
| `strconv.ParseUint(s, base, bitSize)` | `Std.strconvParseUint` (`Strconv.parseUint`) |
| `fmt.Errorf(format, args...)` | `errorf` |

The text of an error from `strconv` and `fmt.Errorf` is only partly known.
`fmt.Errorf` gives `sprintfText format args`, and `strconv` puts
`quoteText s` in place of `strconv.Quote(s)`. Both are `opaque`: a proof
cannot know their bytes, only that the same arguments give the same text.
The compiled model gives a marker that the differential test reads as "any
text".
-/
import Go2Lean.Str
import Go2Lean.Show

open Std.WP

namespace Go2Lean

namespace GoString

/-- A string from its bytes. A list of 2^63 bytes or more cannot be a Go
string; it gives "" (no model makes one). -/
def ofBytes (l : List UInt8) : GoString :=
  if h : l.length < 2 ^ 63 then ⟨l.toArray, by simpa using h⟩ else default

theorem ofBytes_data {l : List UInt8} (h : l.length < 2 ^ 63) : (ofBytes l).data.toList = l := by
  simp [ofBytes, h]

/-- A Lean string as a Go string: its UTF-8 bytes. -/
def ofString (s : String) : GoString := ofBytes s.toUTF8.toList

/-- The bytes of `a` and then the bytes of `b`, for the text of errors. -/
def append (a b : GoString) : GoString := ofBytes (a.data.toList ++ b.data.toList)

/-- Go `a + b`. A real program runs out of memory before the length gets to
2^63; the model panics there. -/
def concat (a b : GoString) : GoM GoString :=
  if h : a.data.size + b.data.size < 2 ^ 63 then pure ⟨a.data ++ b.data, by simpa using h⟩
  else throw (.panic "string concatenation too long")

@[spec] theorem concat_spec (a b : GoString) :
    ⦃ a.size + b.size < 2 ^ 63 ⦄ concat a b
    ⦃ fun r => r.data = a.data ++ b.data ∧ r.size = a.size + b.size ⦄ := by
  vcgen [concat]
  all_goals first
    | contradiction
    | (simp; done)

end GoString

/-! ## Text that the model does not know -/

/-- Bytes that the differential test reads as "any text". -/
def unknownText : GoString := GoString.ofList [0, 63, 0]

/-- The text of `strconv.Quote(s)`. The model does not know it. -/
opaque quoteText : GoString → GoString := fun _ => unknownText

/-- The text of `fmt.Sprintf(format, args...)`, where `args` are the values
of the arguments as `fmt.Sprint` prints them. The model does not know it. -/
opaque sprintfText : GoString → List String → GoString := fun _ _ => unknownText

/-- Go `fmt.Errorf(format, args...)`: an error that is not nil. -/
def errorf (format : GoString) (args : List String) : Option Err :=
  some ⟨sprintfText format args⟩

@[simp, go_simp] theorem errorf_ne_none (format : GoString) (args : List String) :
    (errorf format args = none) ↔ False := by
  simp [errorf]

@[simp, go_simp] theorem errorf_isSome (format : GoString) (args : List String) :
    (errorf format args).isSome = true := rfl

/-! ## strings -/

namespace Strings

/-- The parts of `l` between the instances of `sep` (not empty), from the
left, as Go's `genSplit` finds them. `skip` is the number of bytes of a
separator that are still to skip; `cur` is the current part, reversed.
The recursion is on `l`, so the kernel can compute it. -/
def splitAux (sep : List UInt8) : List UInt8 → Nat → List UInt8 → List (List UInt8)
  | [], _, cur => [cur.reverse]
  | _ :: rest, skip + 1, cur => splitAux sep rest skip cur
  | c :: rest, 0, cur =>
    if sep.isPrefixOf (c :: rest) then cur.reverse :: splitAux sep rest (sep.length - 1) []
    else splitAux sep rest 0 (c :: cur)

theorem length_splitAux (sep l : List UInt8) (k : Nat) (cur : List UInt8) :
    1 ≤ (splitAux sep l k cur).length ∧ (splitAux sep l k cur).length ≤ l.length + 1 := by
  induction l generalizing k cur with
  | nil => simp [splitAux]
  | cons c rest ih =>
    cases k with
    | succ k => have := ih k cur; simp only [splitAux, List.length_cons]; omega
    | zero =>
      simp only [splitAux]
      split
      · have := ih (sep.length - 1) []; simp only [List.length_cons]; omega
      · have := ih 0 (c :: cur); simp only [List.length_cons]; omega

/-- The runes of `b` from byte `i`, each as its bytes, as Go's `explode`
gives them: a byte that does not start a valid encoding is one part. -/
def explodeFrom (b : Array UInt8) (i : Nat) : List (List UInt8) :=
  if h : i < b.size then
    (b.extract i (i + max (GoString.decodeAt b i).2 1)).toList ::
      explodeFrom b (i + max (GoString.decodeAt b i).2 1)
  else []
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

theorem length_explodeFrom (b : Array UInt8) (i : Nat) : (explodeFrom b i).length ≤ b.size - i := by
  rw [explodeFrom]
  split
  · have := length_explodeFrom b (i + max (GoString.decodeAt b i).2 1)
    have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _
    simp only [List.length_cons]
    omega
  · simp
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

/-- Go `strings.Split(s, sep)`, as lists of bytes. -/
def splitBytes (s sep : GoString) : List (List UInt8) :=
  if sep.data.size = 0 then explodeFrom s.data 0
  else splitAux sep.data.toList s.data.toList 0 []

/-- Go `strings.Split(s, sep)`. -/
def split (s sep : GoString) : List GoString := (splitBytes s sep).map GoString.ofBytes

theorem length_split (s sep : GoString) : (split s sep).length ≤ s.size + 1 := by
  simp only [split, splitBytes, List.length_map]
  split
  · have := length_explodeFrom s.data 0; simp only [GoString.size]; omega
  · have := (length_splitAux sep.data.toList s.data.toList 0 []).2; simpa using this

theorem one_le_length_split (s sep : GoString) (h : sep.size ≠ 0) : 1 ≤ (split s sep).length := by
  simp only [split, splitBytes, List.length_map]
  rw [if_neg (by simpa using h)]
  exact (length_splitAux _ _ 0 []).1

/-- `strings.Split(s, sep)` as a slice, for contracts. It is the result of
the call when the call does not panic. -/
def splitSlice (s sep : GoString) : Slice GoString :=
  if h : (split s sep).length < 2 ^ 63 then ⟨(split s sep).toArray, by simpa using h⟩ else default

/-- Go `strings.HasPrefix(s, prefix)`. -/
def hasPrefix (s pre : GoString) : Bool := pre.data.toList.isPrefixOf s.data.toList

theorem hasPrefix_iff (s pre : GoString) :
    hasPrefix s pre = true ↔ ∃ t, s.data.toList = pre.data.toList ++ t := by
  simp only [hasPrefix, List.isPrefixOf_iff_prefix, List.IsPrefix]
  exact ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩

/-- The first index from `i` where `sub` starts in `l`. -/
def indexFrom (sub : List UInt8) : List UInt8 → Nat → Option Nat
  | [], i => if sub = [] then some i else none
  | c :: rest, i => if sub.isPrefixOf (c :: rest) then some i else indexFrom sub rest (i + 1)

/-- Go `strings.Index(s, sub)`, with `none` for -1. -/
def index (s sub : GoString) : Option Nat := indexFrom sub.data.toList s.data.toList 0

theorem drop_step (c : UInt8) (rest : List UInt8) (i j : Nat) (hj : i + 1 ≤ j) :
    (c :: rest).drop (j - i) = rest.drop (j - (i + 1)) := by
  have : j - i = (j - (i + 1)) + 1 := by omega
  rw [this, List.drop_succ_cons]

theorem indexFrom_none (sub : List UInt8) (l : List UInt8) (i : Nat) (h : indexFrom sub l i = none) :
    ∀ j, i ≤ j → ¬ sub <+: l.drop (j - i) := by
  induction l generalizing i with
  | nil =>
    by_cases hs : sub = []
    · simp [indexFrom, hs] at h
    · intro j _ hp
      simp only [List.drop_nil, List.prefix_nil] at hp
      exact hs hp
  | cons c rest ih =>
    by_cases hc : sub.isPrefixOf (c :: rest) = true
    · simp [indexFrom, hc] at h
    · simp only [indexFrom, hc, Bool.false_eq_true, if_false] at h
      have h0 : ¬ sub <+: c :: rest := by simpa [List.isPrefixOf_iff_prefix] using hc
      intro j hj
      by_cases hji : j = i
      · subst hji; simpa using h0
      · rw [drop_step c rest i j (by omega)]; exact ih (i + 1) h j (by omega)

theorem indexFrom_some (sub : List UInt8) (l : List UInt8) (i k : Nat) (h : indexFrom sub l i = some k) :
    i ≤ k ∧ k ≤ i + l.length ∧ sub <+: l.drop (k - i) ∧
      ∀ j, i ≤ j → j < k → ¬ sub <+: l.drop (j - i) := by
  induction l generalizing i with
  | nil =>
    by_cases hs : sub = []
    · simp only [indexFrom, hs, if_true, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by simp, by simp [hs], fun j h1 h2 => by omega⟩
    · simp [indexFrom, hs] at h
  | cons c rest ih =>
    by_cases hc : sub.isPrefixOf (c :: rest) = true
    · simp only [indexFrom, hc, if_true, Option.some.injEq] at h
      subst h
      refine ⟨Nat.le_refl _, by simp, ?_, fun j h1 h2 => by omega⟩
      simpa [List.isPrefixOf_iff_prefix] using hc
    · simp only [indexFrom, hc, Bool.false_eq_true, if_false] at h
      have h0 : ¬ sub <+: c :: rest := by simpa [List.isPrefixOf_iff_prefix] using hc
      obtain ⟨h1, hl, h2, h3⟩ := ih (i + 1) h
      refine ⟨by omega, by simp only [List.length_cons]; omega, by rw [drop_step c rest i k (by omega)]; exact h2, fun j hj1 hj2 => ?_⟩
      by_cases hj : j = i
      · subst hj; simpa using h0
      · rw [drop_step c rest i j (by omega)]; exact h3 j (by omega) hj2

theorem index_le (s sub : GoString) (k : Nat) (h : index s sub = some k) : k + sub.size ≤ s.size := by
  obtain ⟨_, hk, ⟨t, ht⟩, _⟩ := indexFrom_some sub.data.toList s.data.toList 0 k h
  have := congrArg List.length ht
  simp only [List.length_append, List.length_drop, Array.length_toList, Nat.sub_zero] at this hk
  simp only [GoString.size]
  omega

/-- Go `strings.Index(s, sub)`: the first index of `sub` in `s`, or -1. -/
def indexGo (s sub : GoString) : Int64 :=
  match index s sub with
  | some k => Int64.ofNat k
  | none => -1

/-- Go `strings.Cut(s, sep)`: the bytes before and after the first `sep`. -/
def cut (s sep : GoString) : GoString × GoString × Bool :=
  match index s sep with
  | some k => (GoString.ofBytes (s.data.toList.take k),
               GoString.ofBytes (s.data.toList.drop (k + sep.size)), true)
  | none => (s, default, false)

theorem hasPrefix_size (s pre : GoString) (h : hasPrefix s pre = true) : pre.size ≤ s.size := by
  obtain ⟨t, ht⟩ := (hasPrefix_iff s pre).1 h
  have := congrArg List.length ht
  simp only [List.length_append, Array.length_toList] at this
  simp only [GoString.size]
  omega

/-- The result of `strings.Index` is -1, or an index where `sub` fits in `s`. -/
theorem indexGo_spec (s sub : GoString) :
    -1 ≤ (indexGo s sub).toInt ∧
      (0 ≤ (indexGo s sub).toInt → (indexGo s sub).toInt + sub.size ≤ s.size) := by
  have hs := s.size_lt
  simp only [indexGo]
  split
  · rename_i k hk
    have := index_le s sub k hk
    have hk' : (Int64.ofNat k).toInt = k := by
      rw [Int64.toInt_ofNat']
      simp only [Int64.size]
      exact Int.bmod_eq_of_le (by simp only [GoString.size] at *; omega) (by simp only [GoString.size] at *; omega)
    rw [hk']
    omega
  · have : (-1 : Int64).toInt = -1 := by decide
    rw [this]
    omega

/-- `strings.Cut`: when `found`, the parts and `sep` have the length of `s`;
else `before` is `s` and `after` is "". -/
theorem cut_spec (s sep : GoString) :
    ((cut s sep).2.2 = true →
      (cut s sep).1.size + sep.size + (cut s sep).2.1.size = s.size) ∧
    ((cut s sep).2.2 = false → (cut s sep).1 = s ∧ (cut s sep).2.1 = default) := by
  have hs := s.size_lt
  simp only [cut]
  split
  · rename_i k hk
    have := index_le s sep k hk
    simp only [true_implies, Bool.true_eq_false, false_implies, and_true]
    rw [GoString.size, GoString.size, GoString.size, ← Array.length_toList,
      ← Array.length_toList (xs := (GoString.ofBytes _).data),
      GoString.ofBytes_data (by simp; omega), GoString.ofBytes_data (by simp; omega)]
    simp only [List.length_take, List.length_drop, Array.length_toList]
    simp only [GoString.size] at *
    omega
  · simp

end Strings

/-! ## strconv -/

namespace Strconv

/-- The value of a byte as a digit, as `strconv` reads it: '0' to '9' are 0
to 9, and 'a' to 'z' and 'A' to 'Z' are 10 to 35. Another byte gives 36,
which is not a digit in a base from 2 to 36. -/
def digitVal (c : UInt8) : Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then c.toNat - 48
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c.toNat - 87
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat - 55
  else 36

/-- The value of the digits `l` in base `base`, after the value `n`. -/
def digitsValue (base n : Nat) (l : List UInt8) : Nat := l.foldl (fun n c => n * base + digitVal c) n

/-- `l` is a numeral in base `base`: it is not empty, and each byte is a
digit less than `base`. -/
def isNumeral (base : Nat) (l : List UInt8) : Bool := !l.isEmpty && l.all (fun c => digitVal c < base)

/-- For contracts: the value of `s` as a decimal numeral (bytes '0' to '9'
only, at least one), or -1 if `s` is not one. -/
def decimal (s : GoString) : Int :=
  if isNumeral 10 s.data.toList then digitsValue 10 0 s.data.toList else -1

/-- The kinds of error of `strconv.ParseUint`. -/
inductive NumErr where
  | syntax
  | range

/-- The loop of `strconv.ParseUint`: `n` is the value so far. A byte that is
not a digit gives a syntax error; a value more than `maxVal` gives a range
error, at the first digit where it occurs, as in Go. -/
def parseDigits (base maxVal : Nat) : List UInt8 → Nat → Except NumErr Nat
  | [], n => .ok n
  | c :: cs, n =>
    if base ≤ digitVal c then .error .syntax
    else if maxVal < n * base + digitVal c then .error .range
    else parseDigits base maxVal cs (n * base + digitVal c)

theorem le_digitsValue (base n : Nat) (l : List UInt8) (hb : 1 ≤ base) : n ≤ digitsValue base n l := by
  induction l generalizing n with
  | nil => simp [digitsValue]
  | cons c cs ih =>
    simp only [digitsValue, List.foldl_cons] at *
    have := ih (n * base + digitVal c)
    have : n ≤ n * base := Nat.le_mul_of_pos_right n hb
    omega

/-- What the loop of `strconv.ParseUint` gives, from a value `n` that is not
more than `maxVal`: the value of the digits if each byte is a digit and the
value is not more than `maxVal`, else an error. -/
theorem parseDigits_cases (base maxVal : Nat) (l : List UInt8) (n : Nat) (hb : 1 ≤ base)
    (hn : n ≤ maxVal) :
    match parseDigits base maxVal l n with
    | .ok m => (∀ c ∈ l, digitVal c < base) ∧ m = digitsValue base n l ∧ m ≤ maxVal
    | .error _ => ¬ ((∀ c ∈ l, digitVal c < base) ∧ digitsValue base n l ≤ maxVal) := by
  induction l generalizing n with
  | nil => simp [parseDigits, digitsValue, hn]
  | cons c cs ih =>
    have hv : digitsValue base n (c :: cs) = digitsValue base (n * base + digitVal c) cs := rfl
    by_cases h1 : base ≤ digitVal c
    · simp only [parseDigits, if_pos h1]
      intro ⟨h, _⟩
      have := h c (by simp)
      omega
    · by_cases h2 : maxVal < n * base + digitVal c
      · simp only [parseDigits, if_neg h1, if_pos h2]
        intro ⟨_, h⟩
        have := le_digitsValue base (n * base + digitVal c) cs hb
        omega
      · simp only [parseDigits, if_neg h1, if_neg h2]
        have hi := ih (n * base + digitVal c) (by omega)
        rw [hv]
        split at hi
        · rename_i m hm
          refine ⟨?_, hi.2⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with hx | hx
          · subst hx; omega
          · exact hi.1 x hx
        · rename_i e hm
          intro ⟨h, hle⟩
          exact hi ⟨fun x hx => h x (by simp [hx]), hle⟩

/-- The bit size of `strconv`: 0 is the size of `int`, 64. -/
def bitsOf (bitSize : Int64) : Int := if bitSize.toInt = 0 then 64 else bitSize.toInt

/-- The largest value of a bit size. -/
def maxOf (bitSize : Int64) : Nat := 2 ^ (bitsOf bitSize).toNat - 1

/-- The kinds of error of `strconv`: `ErrSyntax`, `ErrRange`, `ErrBase` and
`ErrBitSize`. -/
inductive UErr where
  | syntax
  | range
  | base
  | bitSize
  deriving DecidableEq

/-- `strconv.ParseUint` on the bytes `l`, before the error gets its text. -/
def parseUintCore (l : List UInt8) (base bitSize : Int64) : Except UErr Nat :=
  if l = [] then .error .syntax
  else if ¬ (2 ≤ base.toInt ∧ base.toInt ≤ 36) then .error .base
  else if bitsOf bitSize < 0 ∨ 64 < bitsOf bitSize then .error .bitSize
  else
    match parseDigits base.toInt.toNat (maxOf bitSize) l 0 with
    | .ok n => .ok n
    | .error .syntax => .error .syntax
    | .error .range => .error .range

/-- A `*strconv.NumError`: "strconv." + fn + ": parsing " + Quote(s) + ": " + msg. -/
def numError (fn : String) (s : GoString) (e : UErr) (base bitSize : Int64) : Option Err :=
  let msg := match e with
    | .syntax => "invalid syntax"
    | .range => "value out of range"
    | .base => "invalid base " ++ toString base.toInt
    | .bitSize => "invalid bit size " ++ toString bitSize.toInt
  some ⟨(GoString.ofString ("strconv." ++ fn ++ ": parsing ")).append
    ((quoteText s).append (GoString.ofString (": " ++ msg)))⟩

/-- Go `strconv.ParseUint(s, base, bitSize)`, for a base from 2 to 36 (the
translator rejects base 0, which reads a prefix such as `0x`). On a value
that is too large, it gives the largest value of `bitSize` and an error, as
Go does. -/
def parseUint (s : GoString) (base bitSize : Int64) : UInt64 × Option Err :=
  match parseUintCore s.data.toList base bitSize with
  | .ok n => (UInt64.ofNat n, none)
  | .error .range => (UInt64.ofNat (maxOf bitSize), numError "ParseUint" s .range base bitSize)
  | .error e => (0, numError "ParseUint" s e base bitSize)

theorem maxOf_lt (bitSize : Int64) (h : 0 ≤ bitsOf bitSize ∧ bitsOf bitSize ≤ 64) :
    maxOf bitSize < 2 ^ (bitsOf bitSize).toNat ∧ 2 ^ (bitsOf bitSize).toNat ≤ 2 ^ 64 := by
  have h1 : 0 < 2 ^ (bitsOf bitSize).toNat := Nat.pow_pos (by decide)
  have h2 : 2 ^ (bitsOf bitSize).toNat ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [maxOf]
  omega

/-- The spec of `strconv.ParseUint`, for a base from 2 to 36 and a bit size
from 0 to 64. Let B be the bit size (64 for 0). The error is nil if and only
if `s` is a numeral in the base with a value less than 2^B, and then the
result is that value. The result is always less than 2^B. -/
theorem parseUint_spec (s : GoString) (base bitSize : Int64)
    (hb : 2 ≤ base.toInt ∧ base.toInt ≤ 36) (hs : 0 ≤ bitSize.toInt ∧ bitSize.toInt ≤ 64) :
    ((parseUint s base bitSize).2 = none ↔
      isNumeral base.toInt.toNat s.data.toList = true ∧
        digitsValue base.toInt.toNat 0 s.data.toList < 2 ^ (bitsOf bitSize).toNat) ∧
    ((parseUint s base bitSize).2 = none →
      (parseUint s base bitSize).1.toNat = digitsValue base.toInt.toNat 0 s.data.toList) ∧
    (parseUint s base bitSize).1.toNat < 2 ^ (bitsOf bitSize).toNat := by
  have hbits : 0 ≤ bitsOf bitSize ∧ bitsOf bitSize ≤ 64 := by
    simp only [bitsOf]; split <;> omega
  have ⟨hmax, h64⟩ := maxOf_lt bitSize hbits
  have hpos : 0 < 2 ^ (bitsOf bitSize).toNat := Nat.pow_pos (by decide)
  simp only [parseUint, parseUintCore]
  by_cases hl : s.data.toList = []
  · simp only [hl, if_true, isNumeral, List.isEmpty_nil, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, false_and, iff_false, reduceCtorEq, not_false_eq_true,
      UInt64.toNat_zero, false_implies, true_and, numError]
    omega
  · rw [if_neg hl, if_neg (by omega), if_neg (by omega)]
    have hc := parseDigits_cases base.toInt.toNat (maxOf bitSize) s.data.toList 0 (by omega)
      (Nat.zero_le _)
    have hnum : isNumeral base.toInt.toNat s.data.toList = true ↔
        ∀ c ∈ s.data.toList, digitVal c < base.toInt.toNat := by
      unfold isNumeral
      cases h : s.data.toList with
      | nil => exact absurd h hl
      | cons a t => simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_eq_true,
          decide_eq_true_eq]
    split at hc
    · rename_i m hm
      rw [hm]
      obtain ⟨h1, h2, h3⟩ := hc
      simp only [true_iff, forall_const]
      have : m < 2 ^ 64 := by omega
      refine ⟨⟨hnum.2 h1, by omega⟩, ?_, ?_⟩
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt this, h2]
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]; omega
    · rename_i e hm
      rw [hm]
      have hne : ¬ (isNumeral base.toInt.toNat s.data.toList = true ∧
          digitsValue base.toInt.toNat 0 s.data.toList < 2 ^ (bitsOf bitSize).toNat) := by
        intro ⟨h1, h2⟩
        exact hc ⟨hnum.1 h1, by simp only [maxOf]; omega⟩
      cases e <;> simp only [numError, reduceCtorEq, false_iff, hne, not_false_eq_true,
        false_implies, true_and, UInt64.toNat_zero, hpos]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hmax

/-- `decimal(s)` and `strconv.ParseUint(s, 10, bitSize)` for a bit size from 1 to
64: the error is nil if and only if `decimal(s)` is from 0 to 2^bitSize − 1,
and then the result is `decimal(s)`. -/
theorem parseUint_decimal (s : GoString) (bitSize : Int64) (hs : 1 ≤ bitSize.toInt ∧ bitSize.toInt ≤ 64) :
    ((parseUint s 10 bitSize).2 = none ↔ 0 ≤ decimal s ∧ decimal s < ((2 ^ bitSize.toInt.toNat : Nat) : Int)) ∧
    ((parseUint s 10 bitSize).2 = none → ((parseUint s 10 bitSize).1.toNat : Int) = decimal s) ∧
    (parseUint s 10 bitSize).1.toNat < 2 ^ bitSize.toInt.toNat := by
  have h := parseUint_spec s 10 bitSize (by decide) (by omega)
  have hb : bitsOf bitSize = bitSize.toInt := by simp only [bitsOf]; split <;> omega
  have h10 : (10 : Int64).toInt.toNat = 10 := by decide
  rw [hb, h10] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hp : 0 < 2 ^ bitSize.toInt.toNat := Nat.pow_pos (by decide)
  refine ⟨?_, ?_, h3⟩
  · rw [h1]
    simp only [decimal]
    split
    · rename_i hn; simp only [hn, true_and]; omega
    · rename_i hn
      exact ⟨fun h => absurd h.1 hn, fun h => by omega⟩
  · intro he
    rw [h2 he]
    have := (h1.1 he).1
    simp [decimal, this]

/-- `strconv.ParseUint` with a bit size that is not from 0 to 64 always gives
an error. -/
theorem parseUint_bitSize_err (s : GoString) (base bitSize : Int64)
    (h : bitSize.toInt < 0 ∨ 64 < bitSize.toInt) : (parseUint s base bitSize).2 ≠ none := by
  have hb : bitsOf bitSize < 0 ∨ 64 < bitsOf bitSize := by simp only [bitsOf]; split <;> omega
  simp only [parseUint, parseUintCore]
  split <;> rename_i heq
  · exfalso
    revert heq
    split
    · simp
    · split
      · simp
      · simp
  · simp [numError]
  · simp [numError]

end Strconv

/-- `uint16(x)` for a `uint64` value `x`: the value modulo 2^16. -/
@[go_simp] theorem conv_uint64_uint16 (x : UInt64) : (conv x : UInt16).toNat = x.toNat % 65536 := by
  show (UInt16.ofInt (x.toNat : Int)).toNat = _
  simp only [UInt16.ofInt, UInt16.toNat_ofNat']
  omega

/-! ## The models that the translator calls -/

namespace Std

/-- Go `strings.Split(s, sep)`. It panics when it gets 2^63 parts, as Go does
(`make` of a length that is not an `int`). -/
def stringsSplit (s sep : GoString) : GoM (Slice GoString) :=
  if h : (Strings.split s sep).length < 2 ^ 63 then pure ⟨(Strings.split s sep).toArray, by simpa using h⟩
  else throw (.panic "makeslice: len out of range")

@[spec] theorem stringsSplit_spec (s sep : GoString) :
    ⦃ s.size + 1 < 2 ^ 63 ⦄ stringsSplit s sep
    ⦃ fun r => r = Strings.splitSlice s sep ∧ (sep.size ≠ 0 → 1 ≤ r.size) ⦄ := by
  have hl := Strings.length_split s sep
  have h1 := Strings.one_le_length_split s sep
  vcgen [stringsSplit]
  case vc1 h => simp only [Strings.splitSlice, h, dite_true]
  case vc2 h => simpa using h1 h
  case vc3 h => exact absurd (by omega) h

/-- Go `strings.HasPrefix(s, prefix)`. -/
def stringsHasPrefix (s pre : GoString) : GoM Bool := pure (Strings.hasPrefix s pre)

@[spec] theorem stringsHasPrefix_spec (s pre : GoString) :
    ⦃ True ⦄ stringsHasPrefix s pre
    ⦃ fun r => r = Strings.hasPrefix s pre ∧ (r = true ↔ ∃ t, s.data.toList = pre.data.toList ++ t) ⦄ := by
  vcgen [stringsHasPrefix]
  exact Strings.hasPrefix_iff s pre

/-- Go `strings.Index(s, sub)`. -/
def stringsIndex (s sub : GoString) : GoM Int64 := pure (Strings.indexGo s sub)

@[spec] theorem stringsIndex_spec (s sub : GoString) :
    ⦃ True ⦄ stringsIndex s sub ⦃ fun r => r = Strings.indexGo s sub ⦄ := by
  vcgen [stringsIndex]

/-- Go `strings.Cut(s, sep)`. -/
def stringsCut (s sep : GoString) : GoM (GoString × GoString × Bool) := pure (Strings.cut s sep)

@[spec] theorem stringsCut_spec (s sep : GoString) :
    ⦃ True ⦄ stringsCut s sep ⦃ fun r => r = Strings.cut s sep ⦄ := by
  vcgen [stringsCut]

/-- Go `strconv.ParseUint(s, base, bitSize)`. -/
def strconvParseUint (s : GoString) (base bitSize : GoInt) : GoM (UInt64 × Option Err) :=
  pure (Strconv.parseUint s base bitSize)

@[spec] theorem strconvParseUint_spec (s : GoString) (base bitSize : GoInt) :
    ⦃ True ⦄ strconvParseUint s base bitSize ⦃ fun r => r = Strconv.parseUint s base bitSize ⦄ := by
  vcgen [strconvParseUint]

end Std

end Go2Lean
