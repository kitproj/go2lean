/-
Models of floating-point numbers (issue #60): `float64` is the Lean `Float`
and `float32` is `Float32`, and the models of `math` and `strconv` functions
on them.

Lean's `Float` operations are `opaque` to the kernel: a proof cannot unfold
`a + b` or `a < b`, so it knows no value and no order of a float. What a proof
about a function with floats shows is:

* the function does not panic (a float operation never panics: division by
  zero gives an infinity or NaN, as in Go),
* its integer and boolean results, and its other results, in the terms that
  do not need a float value, and
* each equation of this file, such as `mathAbs x = Float.abs x`.

The compiled model (`go2lean run-diff`) computes with the machine's IEEE 754
doubles, as Go does, so the differential test compares the float values bit
for bit (all NaNs are "NaN"). The functions that give text or a value that the
model does not know (`formatFloatText`, `parseFloatValue`, `parseFloatError`)
are `opaque` functions of their arguments, as `sprintfText` is.

| Go | Model |
|---|---|
| `float64(x)` for an integer `x`, `float32(x)` | `Int64.toFloat`, `UInt64.toFloat`, `Int64.toFloat32`, `UInt64.toFloat32` |
| `int(f)` and the other integer types | `floatToInt` (for a value out of range, or NaN, Go gives a value that depends on the machine: the model gives `Int64.minValue`, as `amd64` does) |
| `float64(f32)`, `float32(f64)` | `Float32.toFloat`, `Float.toFloat32` |
| `math.IsNaN(f)`, `math.IsInf(f, sign)`, `math.Inf(sign)`, `math.NaN()` | `Std.mathIsNaN`, `Std.mathIsInf`, `Std.mathInf`, `Std.mathNaN` |
| `math.Abs(f)`, `math.Floor(f)`, `math.Ceil(f)`, `math.Sqrt(f)` | `Std.mathAbs`, `Std.mathFloor`, `Std.mathCeil`, `Std.mathSqrt` |
| `strconv.FormatFloat(f, fmt, prec, bitSize)` | `Std.strconvFormatFloat` |
| `strconv.ParseFloat(s, bitSize)` | `Std.strconvParseFloat` |
-/
import Go2Lean.Strings
import Go2Lean.Slice

open Std.WP

namespace Go2Lean

/-- A float as text for the differential test and for the arguments of `fmt`
functions: its bits (every NaN is "NaN"), so two different floats have
different text. -/
instance : GoShow Float := ⟨fun f => if f.isNaN then "NaN" else toString f.toBits⟩

instance : GoShow Float32 := ⟨fun f => if f.isNaN then "NaN" else toString f.toBits⟩

/-- Go `int(f)` and `int64(f)`: the value truncated toward zero. For NaN and
for a value that does not fit, Go gives a value that depends on the machine;
the model gives `Int64.minValue`, as `amd64` does. -/
def floatToInt (f : Float) : Int64 :=
  if f.isNaN || decide (f ≥ 9223372036854775808.0) || decide (f < -9223372036854775808.0) then
    Int64.minValue
  else f.toInt64

/-- Go `x == y` on floats: false if one is NaN, and `0 == -0`. -/
abbrev floatEq (a b : Float) : Bool := a == b

/-- The text of `strconv.FormatFloat(f, fmt, prec, bitSize)`. -/
opaque formatFloatText : Float → UInt8 → Int64 → Int64 → GoString := fun _ _ _ _ => unknownText

/-- The value that `strconv.ParseFloat(s, bitSize)` gives. -/
opaque parseFloatValue : GoString → Int64 → Float := fun _ _ => 0.0

/-- The error that `strconv.ParseFloat(s, bitSize)` gives. -/
opaque parseFloatError : GoString → Int64 → Option Err := fun _ _ => none

namespace Std

/-- Go `math.Abs(x)`. -/
def mathAbs (x : Float) : GoM Float := pure x.abs

@[spec] theorem mathAbs_spec (x : Float) : ⦃ True ⦄ mathAbs x ⦃ fun r => r = x.abs ⦄ := by
  vcgen [mathAbs]

/-- Go `math.Floor(x)`. -/
def mathFloor (x : Float) : GoM Float := pure x.floor

@[spec] theorem mathFloor_spec (x : Float) : ⦃ True ⦄ mathFloor x ⦃ fun r => r = x.floor ⦄ := by
  vcgen [mathFloor]

/-- Go `math.Ceil(x)`. -/
def mathCeil (x : Float) : GoM Float := pure x.ceil

@[spec] theorem mathCeil_spec (x : Float) : ⦃ True ⦄ mathCeil x ⦃ fun r => r = x.ceil ⦄ := by
  vcgen [mathCeil]

/-- Go `math.Sqrt(x)`. -/
def mathSqrt (x : Float) : GoM Float := pure x.sqrt

@[spec] theorem mathSqrt_spec (x : Float) : ⦃ True ⦄ mathSqrt x ⦃ fun r => r = x.sqrt ⦄ := by
  vcgen [mathSqrt]

/-- Go `math.IsNaN(x)`. -/
def mathIsNaN (x : Float) : GoM Bool := pure x.isNaN

@[spec] theorem mathIsNaN_spec (x : Float) : ⦃ True ⦄ mathIsNaN x ⦃ fun r => r = x.isNaN ⦄ := by
  vcgen [mathIsNaN]

/-- Go `math.IsInf(x, sign)`: `+Inf` if `sign > 0`, `-Inf` if `sign < 0`, either if `sign = 0`. -/
def mathIsInf (x : Float) (sign : Int64) : GoM Bool :=
  pure (if sign > 0 then x == (1.0 / 0.0) else if sign < 0 then x == (-1.0 / 0.0) else x.isInf)

@[spec] theorem mathIsInf_spec (x : Float) (sign : Int64) :
    ⦃ True ⦄ mathIsInf x sign
    ⦃ fun r => r = (if sign > 0 then x == (1.0 / 0.0) else if sign < 0 then x == (-1.0 / 0.0) else x.isInf) ⦄ := by
  vcgen [mathIsInf]

/-- Go `math.Inf(sign)`: `+Inf` if `sign >= 0`, else `-Inf`. -/
def mathInf (sign : Int64) : GoM Float := pure (if sign >= 0 then 1.0 / 0.0 else -1.0 / 0.0)

@[spec] theorem mathInf_spec (sign : Int64) :
    ⦃ True ⦄ mathInf sign ⦃ fun r => r = (if sign >= 0 then 1.0 / 0.0 else -1.0 / 0.0) ⦄ := by
  vcgen [mathInf]

/-- Go `math.NaN()`. -/
def mathNaN : GoM Float := pure (0.0 / 0.0)

@[spec] theorem mathNaN_spec : ⦃ True ⦄ mathNaN ⦃ fun r => r = 0.0 / 0.0 ⦄ := by
  vcgen [mathNaN]

/-- Go `strconv.FormatFloat(f, fmt, prec, bitSize)`. It panics if `bitSize` is not 32 or 64. -/
def strconvFormatFloat (f : Float) (fmt : UInt8) (prec : Int64) (bitSize : Int64) : GoM GoString :=
  if bitSize == 32 || bitSize == 64 then pure (formatFloatText f fmt prec bitSize)
  else throw (.panic "strconv: illegal AppendFloat/FormatFloat bitSize")

@[spec] theorem strconvFormatFloat_spec (f : Float) (fmt : UInt8) (prec : Int64) (bitSize : Int64) :
    ⦃ bitSize.toInt = 32 ∨ bitSize.toInt = 64 ⦄ strconvFormatFloat f fmt prec bitSize
    ⦃ fun r => r = formatFloatText f fmt prec bitSize ⦄ := by
  vcgen [strconvFormatFloat]
  all_goals first
    | rfl
    | (rename_i h h2
       rcases h with h | h
       · exact (h2 (by simp [Int64.toInt_inj.mp (by simpa using h : bitSize.toInt = (32 : Int64).toInt)])).elim
       · exact (h2 (by simp [Int64.toInt_inj.mp (by simpa using h : bitSize.toInt = (64 : Int64).toInt)])).elim)

/-- Go `strconv.ParseFloat(s, bitSize)`. -/
def strconvParseFloat (s : GoString) (bitSize : Int64) : GoM (Float × Option Err) :=
  pure (parseFloatValue s bitSize, parseFloatError s bitSize)

@[spec] theorem strconvParseFloat_spec (s : GoString) (bitSize : Int64) :
    ⦃ True ⦄ strconvParseFloat s bitSize
    ⦃ fun (v, e) => v = parseFloatValue s bitSize ∧ e = parseFloatError s bitSize ⦄ := by
  vcgen [strconvParseFloat]

end Std

end Go2Lean
