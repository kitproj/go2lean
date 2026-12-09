/-
Models of `time.Duration` and the methods of `time.Time` (issue #60).

A `time.Duration` is an `int64` of nanoseconds: `Duration` is `Int64`, so the
constants (`time.Second` and the others) and the arithmetic are those of
`int64`, with wrap-around as in Go. A `time.Time` is an instant in
nanoseconds since the Unix epoch (`Time`, see `Sys.lean`). Go keeps the
location and a monotonic clock reading too; the model has neither (there are
no time zones in the model, and `==` on a `Time` is an error: use `Equal`).

`time.Now()` gives a value that is not known (the spec of `Std.timeNow`
says nothing), so a proof knows no relation between two calls. The functions
that read the clock or wait (`Std.timeSince`, `Std.timeUntil`,
`Std.timeSleep`) are the same: a proof about a function that measures time is
about what it does with the value, not about the value.

| Go | Model |
|---|---|
| `d.Nanoseconds()`, `d.Microseconds()`, `d.Milliseconds()` | `Std.durationNanoseconds`, `durationMicroseconds`, `durationMilliseconds` |
| `d.Seconds()`, `d.Minutes()`, `d.Hours()` | `Std.durationSeconds`, `durationMinutes`, `durationHours` (the same float operations as Go) |
| `d.Abs()`, `d.Truncate(m)`, `d.String()` | `Std.durationAbs`, `durationTruncate`, `durationString` (the text is `opaque`) |
| `t.Sub(u)`, `t.Add(d)` | `Std.timeSub` (saturates at the limits of `Duration`, as Go does), `Std.timeAdd` |
| `t.Before(u)`, `t.After(u)`, `t.Equal(u)`, `t.IsZero()` | `Std.timeBefore`, `timeAfter`, `timeEqual`, `timeIsZero` |
| `t.Unix()`, `t.UnixMilli()`, `t.UnixNano()` | `Std.timeUnix`, `timeUnixMilli`, `timeUnixNano` |
| `time.Unix(sec, nsec)` | `Std.timeFromUnix` |
| `time.Since(t)`, `time.Until(t)`, `time.Sleep(d)` | `Std.timeSince`, `Std.timeUntil`, `Std.timeSleep` |
-/
import Go2Lean.Float
import Go2Lean.Sys

open Std.WP

namespace Go2Lean

/-- The model of an instant holds the instants that are less than 2^62 seconds from the
epoch (146 billion years). Go holds 2^63 seconds, and wraps or saturates beyond them in
`time.Unix`, `Add` and `Sub`. `time.Unix` panics there in the model, so that a proof never
depends on a result that Go computes differently; `Add` stays at the limit. -/
def timeLimit : Int := 4611686018427387904 * 1000000000

@[simp, go_simp] theorem timeLimit_eq : timeLimit = 4611686018427387904000000000 := by decide

/-- A `time.Duration`: nanoseconds. -/
abbrev Duration := Int64

/-- The text of `d.String()`, such as "1m30s". -/
opaque durationText : Int64 → GoString := fun _ => unknownText

/-- `x` as a `Duration`, at the limits if it is out of range. -/
def clampDuration (n : Int) : Int64 :=
  if n ≤ -9223372036854775808 then Int64.minValue
  else if 9223372036854775807 ≤ n then Int64.maxValue
  else Int64.ofInt n

@[simp, go_simp] theorem clampDuration_toInt (n : Int) :
    (clampDuration n).toInt = max (-9223372036854775808) (min n 9223372036854775807) := by
  unfold clampDuration
  split
  · have : Int64.minValue.toInt = -9223372036854775808 := by decide
    rw [this]; omega
  · split
    · have : Int64.maxValue.toInt = 9223372036854775807 := by decide
      rw [this]; omega
    · have h : Int64.size = 18446744073709551616 := by decide
      rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      omega

namespace Std

/-- Go `d.Nanoseconds()`. -/
def durationNanoseconds (d : Int64) : GoM Int64 := pure d

@[spec] theorem durationNanoseconds_spec (d : Int64) :
    ⦃ True ⦄ durationNanoseconds d ⦃ fun r => r = d ⦄ := by
  vcgen [durationNanoseconds]

/-- Go `d.Microseconds()`. -/
def durationMicroseconds (d : Int64) : GoM Int64 := pure (d / 1000)

@[spec] theorem durationMicroseconds_spec (d : Int64) :
    ⦃ True ⦄ durationMicroseconds d ⦃ fun r => r = d / 1000 ⦄ := by
  vcgen [durationMicroseconds]

/-- Go `d.Milliseconds()`. -/
def durationMilliseconds (d : Int64) : GoM Int64 := pure (d / 1000000)

@[spec] theorem durationMilliseconds_spec (d : Int64) :
    ⦃ True ⦄ durationMilliseconds d ⦃ fun r => r = d / 1000000 ⦄ := by
  vcgen [durationMilliseconds]

/-- Go `d.Seconds()`: `float64(sec) + float64(nsec)/1e9`, as the Go source has it. -/
def durationSeconds (d : Int64) : GoM Float :=
  pure (Int64.toFloat (d / 1000000000) + Int64.toFloat (d % 1000000000) / Float.ofInt 1000000000)

@[spec] theorem durationSeconds_spec (d : Int64) :
    ⦃ True ⦄ durationSeconds d
    ⦃ fun r => r = Int64.toFloat (d / 1000000000) + Int64.toFloat (d % 1000000000) / Float.ofInt 1000000000 ⦄ := by
  vcgen [durationSeconds]

/-- Go `d.Minutes()`. -/
def durationMinutes (d : Int64) : GoM Float :=
  pure (Int64.toFloat (d / 60000000000) + Int64.toFloat (d % 60000000000) / Float.ofInt 60000000000)

@[spec] theorem durationMinutes_spec (d : Int64) :
    ⦃ True ⦄ durationMinutes d
    ⦃ fun r => r = Int64.toFloat (d / 60000000000) + Int64.toFloat (d % 60000000000) / Float.ofInt 60000000000 ⦄ := by
  vcgen [durationMinutes]

/-- Go `d.Hours()`. -/
def durationHours (d : Int64) : GoM Float :=
  pure (Int64.toFloat (d / 3600000000000) + Int64.toFloat (d % 3600000000000) / Float.ofInt 3600000000000)

@[spec] theorem durationHours_spec (d : Int64) :
    ⦃ True ⦄ durationHours d
    ⦃ fun r => r = Int64.toFloat (d / 3600000000000) + Int64.toFloat (d % 3600000000000) / Float.ofInt 3600000000000 ⦄ := by
  vcgen [durationHours]

/-- Go `d.Abs()`: the minimum value gives the maximum. -/
def durationAbs (d : Int64) : GoM Int64 :=
  pure (if d ≥ 0 then d else if d == Int64.minValue then Int64.maxValue else -d)

@[spec] theorem durationAbs_spec (d : Int64) :
    ⦃ True ⦄ durationAbs d
    ⦃ fun r => r = (if d ≥ 0 then d else if d == Int64.minValue then Int64.maxValue else -d) ⦄ := by
  vcgen [durationAbs]

/-- Go `d.Truncate(m)`: `d` if `m <= 0`, else `d` rounded toward zero to a multiple of `m`. -/
def durationTruncate (d m : Int64) : GoM Int64 := pure (if m ≤ 0 then d else d - d % m)

@[spec] theorem durationTruncate_spec (d m : Int64) :
    ⦃ True ⦄ durationTruncate d m ⦃ fun r => r = (if m ≤ 0 then d else d - d % m) ⦄ := by
  vcgen [durationTruncate]

/-- Go `d.String()`. -/
def durationString (d : Int64) : GoM GoString := pure (durationText d)

@[spec] theorem durationString_spec (d : Int64) :
    ⦃ True ⦄ durationString d ⦃ fun r => r = durationText d ⦄ := by
  vcgen [durationString]

/-- Go `t.Sub(u)`: the difference, at the limits of `Duration` if it is out of range. -/
def timeSub (t u : Time) : GoM Int64 := pure (clampDuration (t.ns - u.ns))

@[spec] theorem timeSub_spec (t u : Time) :
    ⦃ True ⦄ timeSub t u
    ⦃ fun r => r = clampDuration (t.ns - u.ns) ∧ (u.ns ≤ t.ns → 0 ≤ r.toInt) ∧ (t.ns ≤ u.ns → r.toInt ≤ 0) ∧
        (-9223372036854775808 ≤ t.ns - u.ns → t.ns - u.ns ≤ 9223372036854775807 → r.toInt = t.ns - u.ns) ⦄ := by
  vcgen [timeSub]
  all_goals (simp only [clampDuration_toInt]; omega)

/-- Go `t.Add(d)`. An instant that would be further than `timeLimit` from the epoch
stays at the limit (Go goes on to 2^63 seconds): a contract cannot name the instant
of a `time.Time`, so a panic here would make each use of `Add` on a parameter
unprovable. -/
def timeAdd (t : Time) (d : Int64) : GoM Time :=
  pure { ns := max (-timeLimit) (min (t.ns + d.toInt) timeLimit) }

@[spec] theorem timeAdd_spec (t : Time) (d : Int64) :
    ⦃ True ⦄ timeAdd t d
    ⦃ fun r => r.ns = max (-timeLimit) (min (t.ns + d.toInt) timeLimit) ∧
        (-timeLimit ≤ t.ns + d.toInt → t.ns + d.toInt ≤ timeLimit → r.ns = t.ns + d.toInt) ⦄ := by
  vcgen [timeAdd]
  omega

/-- Go `t.Before(u)`. -/
def timeBefore (t u : Time) : GoM Bool := pure (decide (t.ns < u.ns))

@[spec] theorem timeBefore_spec (t u : Time) :
    ⦃ True ⦄ timeBefore t u ⦃ fun r => r = decide (t.ns < u.ns) ⦄ := by
  vcgen [timeBefore]

/-- Go `t.After(u)`. -/
def timeAfter (t u : Time) : GoM Bool := pure (decide (t.ns > u.ns))

@[spec] theorem timeAfter_spec (t u : Time) :
    ⦃ True ⦄ timeAfter t u ⦃ fun r => r = decide (t.ns > u.ns) ⦄ := by
  vcgen [timeAfter]

/-- Go `t.Equal(u)`: the same instant. -/
def timeEqual (t u : Time) : GoM Bool := pure (decide (t.ns = u.ns))

@[spec] theorem timeEqual_spec (t u : Time) :
    ⦃ True ⦄ timeEqual t u ⦃ fun r => r = decide (t.ns = u.ns) ⦄ := by
  vcgen [timeEqual]

/-- Go `t.IsZero()`. -/
def timeIsZero (t : Time) : GoM Bool := pure (decide (t.ns = zeroTimeNs))

@[spec] theorem timeIsZero_spec (t : Time) :
    ⦃ True ⦄ timeIsZero t ⦃ fun r => r = decide (t.ns = zeroTimeNs) ⦄ := by
  vcgen [timeIsZero]

/-- Go `t.Unix()`: whole seconds since the epoch, rounded down (`/` on `Int` rounds down for a positive divisor). -/
def timeUnix (t : Time) : GoM Int64 := pure (Int64.ofInt (t.ns / 1000000000))

@[spec] theorem timeUnix_spec (t : Time) :
    ⦃ True ⦄ timeUnix t ⦃ fun r => r = Int64.ofInt (t.ns / 1000000000) ⦄ := by
  vcgen [timeUnix]

/-- Go `t.UnixMilli()`. -/
def timeUnixMilli (t : Time) : GoM Int64 := pure (Int64.ofInt (t.ns / 1000000))

@[spec] theorem timeUnixMilli_spec (t : Time) :
    ⦃ True ⦄ timeUnixMilli t ⦃ fun r => r = Int64.ofInt (t.ns / 1000000) ⦄ := by
  vcgen [timeUnixMilli]

/-- Go `t.UnixNano()`: wraps around for an instant that `int64` nanoseconds cannot hold, as Go does. -/
def timeUnixNano (t : Time) : GoM Int64 := pure (Int64.ofInt t.ns)

@[spec] theorem timeUnixNano_spec (t : Time) :
    ⦃ True ⦄ timeUnixNano t ⦃ fun r => r = Int64.ofInt t.ns ⦄ := by
  vcgen [timeUnixNano]

/-- Go `time.Unix(sec, nsec)`. It panics if the instant is out of the range of the model. -/
def timeFromUnix (sec nsec : Int64) : GoM Time :=
  if -timeLimit < sec.toInt * 1000000000 + nsec.toInt ∧ sec.toInt * 1000000000 + nsec.toInt < timeLimit
  then pure { ns := sec.toInt * 1000000000 + nsec.toInt }
  else throw (.panic "time out of the range of the model")

@[spec] theorem timeFromUnix_spec (sec nsec : Int64) :
    ⦃ -timeLimit < sec.toInt * 1000000000 + nsec.toInt ∧ sec.toInt * 1000000000 + nsec.toInt < timeLimit ⦄
    timeFromUnix sec nsec ⦃ fun r => r.ns = sec.toInt * 1000000000 + nsec.toInt ⦄ := by
  vcgen [timeFromUnix]
  all_goals first
    | contradiction
    | (simp_all; done)

/-- Go `time.Since(t)`. The clock is not known. -/
def timeSince (_t : Time) : GoM Int64 := pure 0

@[spec] theorem timeSince_spec (t : Time) : ⦃ True ⦄ timeSince t ⦃ fun _ => True ⦄ := by
  vcgen [timeSince]

/-- Go `time.Until(t)`. -/
def timeUntil (_t : Time) : GoM Int64 := pure 0

@[spec] theorem timeUntil_spec (t : Time) : ⦃ True ⦄ timeUntil t ⦃ fun _ => True ⦄ := by
  vcgen [timeUntil]

/-- Go `time.Sleep(d)`. -/
def timeSleep (_d : Int64) : GoM Unit := pure ()

@[spec] theorem timeSleep_spec (d : Int64) : ⦃ True ⦄ timeSleep d ⦃ fun _ => True ⦄ := by
  vcgen [timeSleep]

end Std

end Go2Lean
