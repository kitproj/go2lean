/-
Models of the types with state: `strings.Builder` and `bytes.Buffer` (issue #60).

A `Builder` and a `Buffer` hold the bytes written so far (`data`). A method
that writes gives the new value after its results, as a function that writes
a slice parameter does: `b.WriteString(s)` is `(n, err, b') ← Std.builderWriteString b s`
and the caller takes `b'` back. For a `*strings.Builder` or a `*bytes.Buffer`
(`Option Builder`, a pointer with one owner, see `Ptr.lean`) the `P` models do
the same through the pointer, and panic if it is nil.

| Go | Model |
|---|---|
| `b.WriteString(s)`, `b.WriteByte(c)`, `b.WriteRune(r)`, `b.Write(p)` of a `strings.Builder` | `Std.builderWriteString`, `builderWriteByte`, `builderWriteRune`, `builderWrite` |
| `b.Reset()`, `b.Grow(n)`, `b.String()`, `b.Len()` of a `strings.Builder` | `Std.builderReset`, `builderGrow`, `builderString`, `builderLen` |
| `b.WriteString(s)`, `b.WriteByte(c)`, `b.WriteRune(r)`, `b.Write(p)` of a `bytes.Buffer` | `Std.bufferWriteString`, `bufferWriteByte`, `bufferWriteRune`, `bufferWrite` |
| `b.Reset()`, `b.String()`, `b.Len()`, `b.Bytes()` of a `bytes.Buffer` | `Std.bufferReset`, `bufferString`, `bufferLen`, `bufferBytes` |
| `fmt.Fprint(&b, args...)`, `fmt.Fprintln`, `fmt.Fprintf` with a `*strings.Builder` or a `*bytes.Buffer` | `Std.builderFprintf`, `bufferFprintf` and the others: the text is `sprintfText format args` |

The error of each write method is always nil in Go (for `bytes.Buffer`, the
method panics with `ErrTooLarge` if the buffer is too large, and the model
panics when the length gets to 2^63, as `append` does).

`Bytes()` shares memory with the buffer in Go; the model gives a copy, so the
translator permits it only where no write can be seen through the copy (the
rules of a slice expression, see `docs/subset.md`).

The model has no read offset: the methods that read from a buffer (`Read`,
`Next`, `ReadByte`) are not modelled, so a `Buffer` is all unread.
-/
import Go2Lean.Sys
import Go2Lean.Ptr
import Go2Lean.Bytes

open Std.WP

namespace Go2Lean

/-- A `strings.Builder`: the bytes written so far. -/
structure Builder where
  data : Slice UInt8 := default
  deriving DecidableEq, Repr, Inhabited

/-- A `bytes.Buffer`: the unread bytes. -/
structure Buffer where
  data : Slice UInt8 := default
  deriving DecidableEq, Repr, Inhabited

instance : GoShow Builder := ⟨fun _ => "{}"⟩
instance : GoShow Buffer := ⟨fun _ => "{}"⟩

namespace Slice

/-- The bytes of `a` and then the bytes of `b`. The model panics at 2^63, as
`append` does. -/
def concat (a b : Slice UInt8) : GoM (Slice UInt8) :=
  if h : a.size + b.size < 2 ^ 63 then pure ⟨a.data ++ b.data, by simpa using h⟩
  else throw (.panic "out of memory")

@[spec] theorem concat_spec (a b : Slice UInt8) :
    ⦃ a.size + b.size < 2 ^ 63 ⦄ concat a b
    ⦃ fun r => r.data = a.data ++ b.data ∧ r.size = a.size + b.size ⦄ := by
  vcgen [concat]
  all_goals first
    | contradiction
    | (simp; done)

end Slice

namespace Std

/-! ## strings.Builder -/

/-- Go `b.WriteString(s)`. -/
def builderWriteString (b : Builder) (s : GoString) : GoM (Int64 × Option Err × Builder) := do
  let d ← Slice.concat b.data (GoString.toSlice s)
  return (s.len, none, { data := d })

@[spec] theorem builderWriteString_spec (b : Builder) (s : GoString) :
    ⦃ b.data.size + s.size < 2 ^ 63 ⦄ builderWriteString b s
    ⦃ fun (n, e, b') => n.toInt = s.size ∧ e = none ∧ b'.data.data = b.data.data ++ s.data ∧
        b'.data.size = b.data.size + s.size ⦄ := by
  vcgen [builderWriteString]
  all_goals first
    | contradiction
    | (simp_all [GoString.toSlice]; done)

/-- Go `b.WriteByte(c)`. -/
def builderWriteByte (b : Builder) (c : UInt8) : GoM (Option Err × Builder) := do
  let d ← b.data.push c
  return (none, { data := d })

@[spec] theorem builderWriteByte_spec (b : Builder) (c : UInt8) :
    ⦃ b.data.size + 1 < 2 ^ 63 ⦄ builderWriteByte b c
    ⦃ fun (e, b') => e = none ∧ b'.data.data = b.data.data.push c ∧
        b'.data.size = b.data.size + 1 ⦄ := by
  vcgen [builderWriteByte, Slice.push]
  all_goals first
    | contradiction
    | (simp_all; done)

/-- Go `b.WriteRune(r)`: the UTF-8 encoding of `r`. -/
def builderWriteRune (b : Builder) (r : Int32) : GoM (Int64 × Option Err × Builder) := do
  let s := GoString.ofRune r
  let d ← Slice.concat b.data (GoString.toSlice s)
  return (s.len, none, { data := d })

@[spec] theorem builderWriteRune_spec (b : Builder) (r : Int32) :
    ⦃ b.data.size + 4 < 2 ^ 63 ⦄ builderWriteRune b r
    ⦃ fun (n, e, b') => n.toInt = (GoString.ofRune r).size ∧ e = none ∧
        b'.data.data = b.data.data ++ (GoString.ofRune r).data ∧
        b'.data.size = b.data.size + (GoString.ofRune r).size ∧
        1 ≤ n.toInt ∧ n.toInt ≤ 4 ∧ b.data.size + 1 ≤ b'.data.size ∧ b'.data.size ≤ b.data.size + 4 ⦄ := by
  have := GoString.ofRune_size r
  simp only [GoString.size] at this
  vcgen [builderWriteRune]
  all_goals first
    | contradiction
    | (simp only [GoString.data_toSlice]; omega; done)
    | (simp_all [GoString.toSlice]; simp only [GoString.size]; omega)

/-- Go `b.Write(p)`. -/
def builderWrite (b : Builder) (p : Slice UInt8) : GoM (Int64 × Option Err × Builder) := do
  let d ← Slice.concat b.data p
  return (p.len, none, { data := d })

@[spec] theorem builderWrite_spec (b : Builder) (p : Slice UInt8) :
    ⦃ b.data.size + p.size < 2 ^ 63 ⦄ builderWrite b p
    ⦃ fun (n, e, b') => n.toInt = p.size ∧ e = none ∧ b'.data.data = b.data.data ++ p.data ∧
        b'.data.size = b.data.size + p.size ⦄ := by
  vcgen [builderWrite]
  all_goals first
    | contradiction
    | (simp_all; done)

/-- Go `b.Reset()`. -/
def builderReset (_b : Builder) : GoM Builder := pure {}

@[spec] theorem builderReset_spec (b : Builder) :
    ⦃ True ⦄ builderReset b ⦃ fun b' => b'.data.size = 0 ⦄ := by
  vcgen [builderReset]
  rfl

/-- The most that `Grow` can reserve: Go panics, or runs out of memory, for a
request of 1 TiB or more. -/
def growLimit : Int64 := 1099511627776

@[simp, go_simp] theorem growLimit_toInt : growLimit.toInt = 1099511627776 := by decide

/-- Go `b.Grow(n)`: it panics if `n` is negative, or too large to allocate. It does
not change the bytes. -/
def builderGrow (b : Builder) (n : Int64) : GoM Builder :=
  if n < 0 then throw (.panic "strings.Builder.Grow: negative count")
  else if growLimit ≤ n then throw (.panic "out of memory")
  else pure b

@[spec] theorem builderGrow_spec (b : Builder) (n : Int64) :
    ⦃ 0 ≤ n.toInt ∧ n.toInt < 1099511627776 ⦄ builderGrow b n ⦃ fun b' => b' = b ⦄ := by
  vcgen [builderGrow, growLimit]
  all_goals first
    | rfl
    | (simp_all [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]; omega)

/-- Go `b.String()`. -/
def builderString (b : Builder) : GoString := GoString.ofSlice b.data

@[simp, go_simp] theorem builderString_data (b : Builder) : (builderString b).data = b.data.data := rfl
@[simp, go_simp] theorem builderString_size (b : Builder) : (builderString b).size = b.data.size := rfl

/-- Go `b.Len()`. -/
def builderLen (b : Builder) : Int64 := b.data.len

@[simp, go_simp] theorem builderLen_toInt (b : Builder) : (builderLen b).toInt = b.data.size :=
  Slice.toInt_len b.data

/-! ## bytes.Buffer -/

/-- Go `b.WriteString(s)`. -/
def bufferWriteString (b : Buffer) (s : GoString) : GoM (Int64 × Option Err × Buffer) := do
  let d ← Slice.concat b.data (GoString.toSlice s)
  return (s.len, none, { data := d })

@[spec] theorem bufferWriteString_spec (b : Buffer) (s : GoString) :
    ⦃ b.data.size + s.size < 2 ^ 63 ⦄ bufferWriteString b s
    ⦃ fun (n, e, b') => n.toInt = s.size ∧ e = none ∧ b'.data.data = b.data.data ++ s.data ∧
        b'.data.size = b.data.size + s.size ⦄ := by
  vcgen [bufferWriteString]
  all_goals first
    | contradiction
    | (simp_all [GoString.toSlice]; done)

/-- Go `b.WriteByte(c)`. -/
def bufferWriteByte (b : Buffer) (c : UInt8) : GoM (Option Err × Buffer) := do
  let d ← b.data.push c
  return (none, { data := d })

@[spec] theorem bufferWriteByte_spec (b : Buffer) (c : UInt8) :
    ⦃ b.data.size + 1 < 2 ^ 63 ⦄ bufferWriteByte b c
    ⦃ fun (e, b') => e = none ∧ b'.data.data = b.data.data.push c ∧
        b'.data.size = b.data.size + 1 ⦄ := by
  vcgen [bufferWriteByte, Slice.push]
  all_goals first
    | contradiction
    | (simp_all; done)

/-- Go `b.WriteRune(r)`. -/
def bufferWriteRune (b : Buffer) (r : Int32) : GoM (Int64 × Option Err × Buffer) := do
  let s := GoString.ofRune r
  let d ← Slice.concat b.data (GoString.toSlice s)
  return (s.len, none, { data := d })

@[spec] theorem bufferWriteRune_spec (b : Buffer) (r : Int32) :
    ⦃ b.data.size + 4 < 2 ^ 63 ⦄ bufferWriteRune b r
    ⦃ fun (n, e, b') => n.toInt = (GoString.ofRune r).size ∧ e = none ∧
        b'.data.data = b.data.data ++ (GoString.ofRune r).data ∧
        b'.data.size = b.data.size + (GoString.ofRune r).size ∧
        1 ≤ n.toInt ∧ n.toInt ≤ 4 ∧ b.data.size + 1 ≤ b'.data.size ∧ b'.data.size ≤ b.data.size + 4 ⦄ := by
  have := GoString.ofRune_size r
  simp only [GoString.size] at this
  vcgen [bufferWriteRune]
  all_goals first
    | contradiction
    | (simp only [GoString.data_toSlice]; omega; done)
    | (simp_all [GoString.toSlice]; simp only [GoString.size]; omega)

/-- Go `b.Write(p)`. -/
def bufferWrite (b : Buffer) (p : Slice UInt8) : GoM (Int64 × Option Err × Buffer) := do
  let d ← Slice.concat b.data p
  return (p.len, none, { data := d })

@[spec] theorem bufferWrite_spec (b : Buffer) (p : Slice UInt8) :
    ⦃ b.data.size + p.size < 2 ^ 63 ⦄ bufferWrite b p
    ⦃ fun (n, e, b') => n.toInt = p.size ∧ e = none ∧ b'.data.data = b.data.data ++ p.data ∧
        b'.data.size = b.data.size + p.size ⦄ := by
  vcgen [bufferWrite]
  all_goals first
    | contradiction
    | (simp_all; done)

/-- Go `b.Reset()`. -/
def bufferReset (_b : Buffer) : GoM Buffer := pure {}

@[spec] theorem bufferReset_spec (b : Buffer) :
    ⦃ True ⦄ bufferReset b ⦃ fun b' => b'.data.size = 0 ⦄ := by
  vcgen [bufferReset]
  rfl

/-- Go `b.Grow(n)`: it panics if `n` is negative, or too large to allocate. -/
def bufferGrow (b : Buffer) (n : Int64) : GoM Buffer :=
  if n < 0 then throw (.panic "bytes.Buffer.Grow: negative count")
  else if growLimit ≤ n then throw (.panic "out of memory")
  else pure b

@[spec] theorem bufferGrow_spec (b : Buffer) (n : Int64) :
    ⦃ 0 ≤ n.toInt ∧ n.toInt < 1099511627776 ⦄ bufferGrow b n ⦃ fun b' => b' = b ⦄ := by
  vcgen [bufferGrow, growLimit]
  all_goals first
    | rfl
    | (simp_all [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]; omega)

/-- Go `b.String()`. -/
def bufferString (b : Buffer) : GoString := GoString.ofSlice b.data

@[simp, go_simp] theorem bufferString_data (b : Buffer) : (bufferString b).data = b.data.data := rfl
@[simp, go_simp] theorem bufferString_size (b : Buffer) : (bufferString b).size = b.data.size := rfl

/-- Go `b.String()` on a `*bytes.Buffer`: a nil pointer gives `"<nil>"`. -/
def bufferStringP (p : Option Buffer) : GoString :=
  match p with
  | some b => bufferString b
  | none => GoString.ofString "<nil>"

@[simp, go_simp] theorem bufferStringP_some (b : Buffer) : bufferStringP (some b) = bufferString b := rfl

/-- Go `b.Len()`. -/
def bufferLen (b : Buffer) : Int64 := b.data.len

@[simp, go_simp] theorem bufferLen_toInt (b : Buffer) : (bufferLen b).toInt = b.data.size :=
  Slice.toInt_len b.data

/-- Go `b.Bytes()`. In Go the result shares memory with the buffer; the model
gives a copy (see above). -/
def bufferBytes (b : Buffer) : Slice UInt8 := b.data

@[simp, go_simp] theorem bufferBytes_data (b : Buffer) : (bufferBytes b).data = b.data.data := rfl
@[simp, go_simp] theorem bufferBytes_size (b : Buffer) : (bufferBytes b).size = b.data.size := rfl

/-! ## Through a pointer

Each model takes an `Option` and panics if it is nil, as Ptr.modify does. -/

@[spec] def builderWriteStringP (p : Option Builder) (s : GoString) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderWriteString b s
  return (r.1, r.2.1, some r.2.2)

@[spec] def builderWriteByteP (p : Option Builder) (c : UInt8) : GoM (Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderWriteByte b c
  return (r.1, some r.2)

@[spec] def builderWriteRuneP (p : Option Builder) (c : Int32) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderWriteRune b c
  return (r.1, r.2.1, some r.2.2)

@[spec] def builderWriteP (p : Option Builder) (s : Slice UInt8) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderWrite b s
  return (r.1, r.2.1, some r.2.2)

@[spec] def builderResetP (p : Option Builder) : GoM (Option Builder) := do
  let b ← Ptr.get p
  return some (← builderReset b)

@[spec] def builderGrowP (p : Option Builder) (n : Int64) : GoM (Option Builder) := do
  let b ← Ptr.get p
  return some (← builderGrow b n)

@[spec] def bufferWriteStringP (p : Option Buffer) (s : GoString) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferWriteString b s
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferWriteByteP (p : Option Buffer) (c : UInt8) : GoM (Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferWriteByte b c
  return (r.1, some r.2)

@[spec] def bufferWriteRuneP (p : Option Buffer) (c : Int32) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferWriteRune b c
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferWriteP (p : Option Buffer) (s : Slice UInt8) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferWrite b s
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferGrowP (p : Option Buffer) (n : Int64) : GoM (Option Buffer) := do
  let b ← Ptr.get p
  return some (← bufferGrow b n)

@[spec] def bufferResetP (p : Option Buffer) : GoM (Option Buffer) := do
  let b ← Ptr.get p
  return some (← bufferReset b)

/-! ## Output to a builder or a buffer

The text of the call is `sprintfText` of the format and the arguments, as for
`fmt.Sprintf`, so a proof knows only that the bytes of `fmt.Sprintf` are
written. The results are the count and a nil error, as Go gives for these
writers. -/

/-- The text of `fmt.Fprintln(w, args...)`: an `opaque` function of the
arguments, as `sprintText` is. -/
opaque sprintlnText : List FmtArg → GoString := fun _ => default

/-- The bytes of `s` written to a builder: the same as `builderWriteString`, but
it does not panic when the length gets to 2^63. The text of a print function
is not known (`opaque`), so a proof cannot show that it is short; no machine
has the 2^63 bytes that a longer text needs, so in that case the model keeps
the builder as it is. -/
def builderPrintText (b : Builder) (s : GoString) : GoM (Int64 × Option Err × Builder) :=
  if h : b.data.size + s.size < 2 ^ 63 then
    pure (s.len, none, { data := ⟨b.data.data ++ s.data, by simpa using h⟩ })
  else pure (s.len, none, b)

/-- As `builderPrintText`, for a buffer. -/
def bufferPrintText (b : Buffer) (s : GoString) : GoM (Int64 × Option Err × Buffer) :=
  if h : b.data.size + s.size < 2 ^ 63 then
    pure (s.len, none, { data := ⟨b.data.data ++ s.data, by simpa using h⟩ })
  else pure (s.len, none, b)

@[spec] theorem builderPrintText_spec (b : Builder) (s : GoString) :
    ⦃ True ⦄ builderPrintText b s
    ⦃ fun (n, e, b') => n.toInt = s.size ∧ e = none ∧
        (b.data.size + s.size < 2 ^ 63 → b'.data.data = b.data.data ++ s.data) ⦄ := by
  vcgen [builderPrintText]
  all_goals first
    | (simp_all; done)
    | (exact ⟨by simp [GoString.size], fun h' => absurd h' ‹_›⟩)

@[spec] theorem bufferPrintText_spec (b : Buffer) (s : GoString) :
    ⦃ True ⦄ bufferPrintText b s
    ⦃ fun (n, e, b') => n.toInt = s.size ∧ e = none ∧
        (b.data.size + s.size < 2 ^ 63 → b'.data.data = b.data.data ++ s.data) ⦄ := by
  vcgen [bufferPrintText]
  all_goals first
    | (simp_all; done)
    | (exact ⟨by simp [GoString.size], fun h' => absurd h' ‹_›⟩)

/-- Go `fmt.Fprintf(&b, format, args...)`. -/
def builderFprintf (b : Builder) (format : GoString) (args : List FmtArg) :
    GoM (Int64 × Option Err × Builder) := builderPrintText b (sprintfText format args)

/-- Go `fmt.Fprint(&b, args...)`. -/
def builderFprint (b : Builder) (args : List FmtArg) : GoM (Int64 × Option Err × Builder) :=
  builderPrintText b (sprintText args)

/-- Go `fmt.Fprintln(&b, args...)`. -/
def builderFprintln (b : Builder) (args : List FmtArg) : GoM (Int64 × Option Err × Builder) :=
  builderPrintText b (sprintlnText args)

/-- Go `fmt.Fprintf(&b, format, args...)`. -/
def bufferFprintf (b : Buffer) (format : GoString) (args : List FmtArg) :
    GoM (Int64 × Option Err × Buffer) := bufferPrintText b (sprintfText format args)

/-- Go `fmt.Fprint(&b, args...)`. -/
def bufferFprint (b : Buffer) (args : List FmtArg) : GoM (Int64 × Option Err × Buffer) :=
  bufferPrintText b (sprintText args)

/-- Go `fmt.Fprintln(&b, args...)`. -/
def bufferFprintln (b : Buffer) (args : List FmtArg) : GoM (Int64 × Option Err × Buffer) :=
  bufferPrintText b (sprintlnText args)

@[spec] theorem builderFprintf_spec (b : Builder) (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ builderFprintf b format args
    ⦃ fun (n, e, b') => n.toInt = (sprintfText format args).size ∧ e = none ∧
        (b.data.size + (sprintfText format args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintfText format args).data) ⦄ := by
  vcgen [builderFprintf, builderPrintText]
  all_goals first
    | (simp_all; done)
    | (exact ⟨by simp [GoString.size], fun h' => absurd h' ‹_›⟩)

@[spec] theorem builderFprint_spec (b : Builder) (args : List FmtArg) :
    ⦃ True ⦄ builderFprint b args
    ⦃ fun (n, e, b') => n.toInt = (sprintText args).size ∧ e = none ∧
        (b.data.size + (sprintText args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintText args).data) ⦄ := by
  vcgen [builderFprint, builderPrintText]
  all_goals first
    | (simp_all; done)
    | (exact ⟨by simp [GoString.size], fun h' => absurd h' ‹_›⟩)

@[spec] theorem builderFprintln_spec (b : Builder) (args : List FmtArg) :
    ⦃ True ⦄ builderFprintln b args
    ⦃ fun (n, e, b') => n.toInt = (sprintlnText args).size ∧ e = none ∧
        (b.data.size + (sprintlnText args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintlnText args).data) ⦄ := by
  vcgen [builderFprintln, builderPrintText]
  all_goals first
    | (simp_all; done)
    | (exact ⟨by simp [GoString.size], fun h' => absurd h' ‹_›⟩)

@[spec] theorem bufferFprintf_spec (b : Buffer) (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ bufferFprintf b format args
    ⦃ fun (n, e, b') => n.toInt = (sprintfText format args).size ∧ e = none ∧
        (b.data.size + (sprintfText format args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintfText format args).data) ⦄ := by
  vcgen [bufferFprintf, bufferPrintText]
  all_goals first
    | (simp_all; done)
    | (exact ⟨by simp [GoString.size], fun h' => absurd h' ‹_›⟩)

@[spec] theorem bufferFprint_spec (b : Buffer) (args : List FmtArg) :
    ⦃ True ⦄ bufferFprint b args
    ⦃ fun (n, e, b') => n.toInt = (sprintText args).size ∧ e = none ∧
        (b.data.size + (sprintText args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintText args).data) ⦄ := by
  vcgen [bufferFprint, bufferPrintText]
  all_goals first
    | (simp_all; done)
    | (exact ⟨by simp [GoString.size], fun h' => absurd h' ‹_›⟩)

@[spec] theorem bufferFprintln_spec (b : Buffer) (args : List FmtArg) :
    ⦃ True ⦄ bufferFprintln b args
    ⦃ fun (n, e, b') => n.toInt = (sprintlnText args).size ∧ e = none ∧
        (b.data.size + (sprintlnText args).size < 2 ^ 63 → b'.data.data = b.data.data ++ (sprintlnText args).data) ⦄ := by
  vcgen [bufferFprintln, bufferPrintText]
  all_goals first
    | (simp_all; done)
    | (exact ⟨by simp [GoString.size], fun h' => absurd h' ‹_›⟩)

@[spec] def builderFprintfP (p : Option Builder) (format : GoString) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderFprintf b format args
  return (r.1, r.2.1, some r.2.2)

@[spec] def builderFprintP (p : Option Builder) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderFprint b args
  return (r.1, r.2.1, some r.2.2)

@[spec] def builderFprintlnP (p : Option Builder) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Builder) := do
  let b ← Ptr.get p
  let r ← builderFprintln b args
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferFprintfP (p : Option Buffer) (format : GoString) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferFprintf b format args
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferFprintP (p : Option Buffer) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferFprint b args
  return (r.1, r.2.1, some r.2.2)

@[spec] def bufferFprintlnP (p : Option Buffer) (args : List FmtArg) :
    GoM (Int64 × Option Err × Option Buffer) := do
  let b ← Ptr.get p
  let r ← bufferFprintln b args
  return (r.1, r.2.1, some r.2.2)

/-- Go `bytes.NewBufferString(s)`. -/
def bytesNewBufferString (s : GoString) : GoM (Option Buffer) := pure (some { data := GoString.toSlice s })

@[spec] theorem bytesNewBufferString_spec (s : GoString) :
    ⦃ True ⦄ bytesNewBufferString s ⦃ fun r => ∃ b, r = some b ∧ b.data.data = s.data ⦄ := by
  vcgen [bytesNewBufferString]
  exact ⟨_, rfl, rfl⟩

end Std

end Go2Lean
