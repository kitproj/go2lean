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
| `math.Trunc(f)`, `math.Round(f)`, `math.Mod(x, y)`, `math.Max(x, y)`, `math.Min(x, y)` | `Std.mathTrunc`, `Std.mathRound`, `Std.mathMod`, `Std.mathMax`, `Std.mathMin` (exact: the same value as Go) |
| `math.Pow(x, y)`, `math.Exp(x)`, `math.Log(x)`, `math.Log2(x)`, `math.Log10(x)` | `Std.mathPow`, `Std.mathExp`, `Std.mathLog`, `Std.mathLog2`, `Std.mathLog10` (`opaque` values: see below) |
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

/-- The value of `math.Pow(x, y)`. Go computes `Pow`, `Exp` and `Log` in its own code
(`Exp` in assembly on `amd64`), and its result can differ from the C library in
the last bit, so the model does not claim a value: the value is `opaque` (the
compiled model uses the C library, which is not always the Go result in the last bit).
So `examples/mathfuncs` has these functions in a file that `run-diff` does not run. -/
opaque powValue : Float → Float → Float := fun x y => x.pow y

/-- The value of `math.Exp(x)`: `opaque`, see `powValue`. -/
opaque expValue : Float → Float := fun x => x.exp

/-- The value of `math.Log(x)`: `opaque`, see `powValue`. -/
opaque logValue : Float → Float := fun x => x.log

/-- The value of `math.Log2(x)`: `opaque`, see `powValue`. -/
opaque log2Value : Float → Float := fun x => x.log2

/-- The value of `math.Log10(x)`: `opaque`, see `powValue`. -/
opaque log10Value : Float → Float := fun x => x.log10

/-- Whether the sign bit of `x` is set (`math.Signbit`). -/
def floatSignbit (x : Float) : Bool := (x.toBits >>> 63) != 0

/-- `math.Trunc(x)`: `x` without its fraction (toward zero). -/
def floatTrunc (x : Float) : Float :=
  if x.isNaN || x.isInf then x else if x < 0.0 then x.ceil else x.floor

/-- `math.Mod(x, y)`: the remainder of `x / y` with the sign of `x`, computed exactly with
integers on the mantissas (the result of `fmod` is exact, and Go gives the same). -/
def floatMod (x y : Float) : Float :=
  if x.isNaN || y.isNaN || x.isInf || y == 0.0 then 0.0 / 0.0
  else if y.isInf || x == 0.0 then x
  else
    let (mx, ex) := x.abs.frExp
    let (my, ey) := y.abs.frExp
    let nx := (mx * 9007199254740992.0).toUInt64.toNat
    let ny := (my * 9007199254740992.0).toUInt64.toNat
    let ex := ex - 53
    let ey := ey - 53
    let m := min ex ey
    let r : Nat := (nx * 2 ^ (ex - m).toNat) % (ny * 2 ^ (ey - m).toNat)
    let rf := Float.scaleB (Float.ofNat r) m
    if x < 0.0 then -rf else rf

/-- `math.Max(x, y)`: `+Inf` if one is `+Inf`, else NaN if one is NaN, and `+0` for `+0` and `-0`. -/
def floatMax (x y : Float) : Float :=
  if x == 1.0 / 0.0 || y == 1.0 / 0.0 then 1.0 / 0.0
  else if x.isNaN || y.isNaN then 0.0 / 0.0
  else if x == 0.0 && x == y then (if floatSignbit x then y else x)
  else if x > y then x else y

/-- `math.Min(x, y)`: `-Inf` if one is `-Inf`, else NaN if one is NaN, and `-0` for `+0` and `-0`. -/
def floatMin (x y : Float) : Float :=
  if x == -1.0 / 0.0 || y == -1.0 / 0.0 then -1.0 / 0.0
  else if x.isNaN || y.isNaN then 0.0 / 0.0
  else if x == 0.0 && x == y then (if floatSignbit x then x else y)
  else if x < y then x else y

namespace Std

/-- Go `math.Trunc(x)`. -/
def mathTrunc (x : Float) : GoM Float := pure (floatTrunc x)

@[spec] theorem mathTrunc_spec (x : Float) : ⦃ True ⦄ mathTrunc x ⦃ fun r => r = floatTrunc x ⦄ := by
  vcgen [mathTrunc]

/-- Go `math.Round(x)`: half away from zero. -/
def mathRound (x : Float) : GoM Float := pure (x.round)

@[spec] theorem mathRound_spec (x : Float) : ⦃ True ⦄ mathRound x ⦃ fun r => r = x.round ⦄ := by
  vcgen [mathRound]

/-- Go `math.Mod(x, y)`. -/
def mathMod (x y : Float) : GoM Float := pure (floatMod x y)

@[spec] theorem mathMod_spec (x y : Float) : ⦃ True ⦄ mathMod x y ⦃ fun r => r = floatMod x y ⦄ := by
  vcgen [mathMod]

/-- Go `math.Max(x, y)`. -/
def mathMax (x y : Float) : GoM Float := pure (floatMax x y)

@[spec] theorem mathMax_spec (x y : Float) : ⦃ True ⦄ mathMax x y ⦃ fun r => r = floatMax x y ⦄ := by
  vcgen [mathMax]

/-- Go `math.Min(x, y)`. -/
def mathMin (x y : Float) : GoM Float := pure (floatMin x y)

@[spec] theorem mathMin_spec (x y : Float) : ⦃ True ⦄ mathMin x y ⦃ fun r => r = floatMin x y ⦄ := by
  vcgen [mathMin]

/-- Go `math.Pow(x, y)`. -/
def mathPow (x y : Float) : GoM Float := pure (powValue x y)

@[spec] theorem mathPow_spec (x y : Float) : ⦃ True ⦄ mathPow x y ⦃ fun r => r = powValue x y ⦄ := by
  vcgen [mathPow]

/-- Go `math.Exp(x)`. -/
def mathExp (x : Float) : GoM Float := pure (expValue x)

@[spec] theorem mathExp_spec (x : Float) : ⦃ True ⦄ mathExp x ⦃ fun r => r = expValue x ⦄ := by
  vcgen [mathExp]

/-- Go `math.Log(x)`. -/
def mathLog (x : Float) : GoM Float := pure (logValue x)

@[spec] theorem mathLog_spec (x : Float) : ⦃ True ⦄ mathLog x ⦃ fun r => r = logValue x ⦄ := by
  vcgen [mathLog]

/-- Go `math.Log2(x)`. -/
def mathLog2 (x : Float) : GoM Float := pure (log2Value x)

@[spec] theorem mathLog2_spec (x : Float) : ⦃ True ⦄ mathLog2 x ⦃ fun r => r = log2Value x ⦄ := by
  vcgen [mathLog2]

/-- Go `math.Log10(x)`. -/
def mathLog10 (x : Float) : GoM Float := pure (log10Value x)

@[spec] theorem mathLog10_spec (x : Float) : ⦃ True ⦄ mathLog10 x ⦃ fun r => r = log10Value x ⦄ := by
  vcgen [mathLog10]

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
