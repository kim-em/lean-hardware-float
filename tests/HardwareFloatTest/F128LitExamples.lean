/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import AArch64Float.F128

/-!
# binary128 `long double` literal examples

Known answers for the binary128 literal entry points,
checked on the compiled code (`lake -d tests test` block `f128-literals`).  Each
expected value is derived from IEEE 754-2019 and binary128 (15-bit exponent
with bias 16383, 112 fraction bits, smallest normal 2^-16382, smallest
subnormal 2^-16494, largest finite (2 - 2^-112)·2^16383; tininess before
rounding, the binary128 policy `f128Policy`).  Encodings are written as 32
hex digits.

* `1.0L`: exponent 0x3FFF, fraction 0; exact in every mode.
* `0.1L`: in [2^-4, 2^-3), exponent 0x3FFB; 0.1·2^116 has fraction digits
  0x999…9 (28 nines) followed by 0.6 of a digit, so nearest-even and upward
  give `…999A`, downward and toward zero `…9999`; inexact.
* `0x1p-16494L`: the smallest subnormal, exact.  `0x1p-16495L` is half of
  it: nearest-even ties to +0, upward gives the smallest subnormal, both
  with UE and PE.
* `0x1.ffffffffffffffffffffffffffff8p-16383L` is 2^-16382 - 2^-16496: at
  the format it is a quarter of a subnormal step below 2^-16382, so
  nearest-even gives 2^-16382, inexact.  Before rounding it is tiny: UE PE.
  (With an unbounded exponent it is the midpoint between 2^-16382 -
  2^-16495 and 2^-16382 and rounds to 2^-16382, so tininess after rounding,
  as glibc's `strtof128` on x86-64 detects it, gives PE only.)
  `0x1.ffffffffffffffffffffffffffffp-16383L` is 2^-16382 - 2^-16495, a
  subnormal midpoint: nearest-even gives 2^-16382 (the largest subnormal is
  odd), tiny under both rules: UE PE.
* `1.189731495357231765085759326628007e4932L` is just below the largest
  finite 1.18973149535723176508575932662800701…e4932: nearest-even gives
  it, PE.  The nearest-even overflow threshold is (2 - 2^-113)·2^16383 =
  1.18973149535723176508575932662800707…e4932, so
  `1.18973149535723176508575932662800708e4932L` overflows in nearest-even
  (+∞, OE PE) and gives the largest finite toward zero with PE only (below
  2^16384, the threshold there).  `0x1p16384L` overflows in both: +∞, and
  toward zero the largest finite, OE PE.
* `1e99999999999999L`, `1e-99999999999999L`: +∞ with OE PE, +0 with UE PE.
* `-0.0L` through `F128.ofSignedLiteral?`: the sign bit alone, no flags.
* `1.0` and `1.0f` through `F128.ofCLiteral?`: `wrongType .longDouble
  .double` and `.float`; `1.0L` through `parseCFloat`: a decimal
  `long double` constant `10 · 10^-1`.
-/
namespace HardwareFloatTest
namespace F128LitExamples

open IEEEFloat AArch64Float

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The flags as a string. -/
def flStr (fl : Flags) : String :=
  let b (n : String) (v : Bool) := if v then n ++ " " else ""
  (b "IE" fl.invalid ++ b "DE" fl.denormal ++ b "ZE" fl.divByZero ++ b "OE" fl.overflow ++
    b "UE" fl.underflow ++ b "PE" fl.precision).trimAscii.toString

def showRes {w : Nat} (r : Except ParseError (BitVec w × Flags)) : String :=
  match r with
  | .ok (b, fl) => s!"{hex b.toNat} {flStr fl}".trimAscii.toString
  | .error e => reprStr e

structure Ex where
  name : String
  got : String
  want : String

/-- A parse result as its bit pattern. -/
def bitsOf (r : Except ParseError (IEEEFloat.F128 × Flags)) : Except ParseError (BitVec 128 × Flags) :=
  r.map fun (x, fl) => (x.toBits, fl)

def ex (name : String) (r : Except ParseError (IEEEFloat.F128 × Flags)) (bits : Nat) (st : String) : Ex :=
  ⟨name, showRes (bitsOf r), s!"{hex bits} {st}".trimAscii.toString⟩

def exErr (name : String) (r : Except ParseError (IEEEFloat.F128 × Flags)) (e : ParseError) : Ex :=
  ⟨name, showRes (bitsOf r), reprStr e⟩

def one : Nat := 0x3FFF0000000000000000000000000000
def tenthUp : Nat := 0x3FFB999999999999999999999999999A
def tenthDn : Nat := 0x3FFB9999999999999999999999999999
def minNormal : Nat := 0x00010000000000000000000000000000
def maxFinite : Nat := 0x7FFEFFFFFFFFFFFFFFFFFFFFFFFFFFFF
def inf : Nat := 0x7FFF0000000000000000000000000000

def examples : List Ex := [
  ex "1.0L rn" (F128.ofCLiteral? "1.0L") one "",
  ex "1.0L up" (F128.ofCLiteralWith? .up "1.0L") one "",
  ex "1.0L dn" (F128.ofCLiteralWith? .down "1.0L") one "",
  ex "1.0L tz" (F128.ofCLiteralWith? .towardZero "1.0L") one "",
  ex "0.1L rn" (F128.ofCLiteral? "0.1L") tenthUp "PE",
  ex "0.1L up" (F128.ofCLiteralWith? .up "0.1L") tenthUp "PE",
  ex "0.1L dn" (F128.ofCLiteralWith? .down "0.1L") tenthDn "PE",
  ex "0.1L tz" (F128.ofCLiteralWith? .towardZero "0.1L") tenthDn "PE",
  ex "0.1l rn (lower-case suffix)" (F128.ofCLiteral? "0.1l") tenthUp "PE",
  ex "smallest subnormal 0x1p-16494L" (F128.ofCLiteral? "0x1p-16494L") 1 "",
  ex "half the smallest subnormal rn: +0" (F128.ofCLiteral? "0x1p-16495L") 0 "UE PE",
  ex "half the smallest subnormal up" (F128.ofCLiteralWith? .up "0x1p-16495L") 1 "UE PE",
  ex "2^-16382 - 2^-16496 rn: tiny before rounding, rounds to 2^-16382"
    (F128.ofCLiteral? "0x1.ffffffffffffffffffffffffffff8p-16383L") minNormal "UE PE",
  ex "2^-16382 - 2^-16496 up: tiny before rounding"
    (F128.ofCLiteralWith? .up "0x1.ffffffffffffffffffffffffffff8p-16383L") minNormal "UE PE",
  ex "2^-16382 - 2^-16496 tz: the largest subnormal"
    (F128.ofCLiteralWith? .towardZero "0x1.ffffffffffffffffffffffffffff8p-16383L")
    0x0000FFFFFFFFFFFFFFFFFFFFFFFFFFFF "UE PE",
  ex "2^-16382 - 2^-16495 rn: subnormal midpoint, to 2^-16382"
    (F128.ofCLiteral? "0x1.ffffffffffffffffffffffffffffp-16383L") minNormal "UE PE",
  ex "decimal just below 2^-16382 rn: tiny before rounding"
    (F128.ofCLiteral? "3.3621031431120935062626778173217526e-4932L") minNormal "UE PE",
  ex "2^-16382 exactly" (F128.ofCLiteral? "0x1p-16382L") minNormal "",
  ex "2^-16382 + 2^-16498 rn: above the boundary, rounds down to it, no UE"
    (F128.ofCLiteral? "0x1.00000000000000000000000000001p-16382L") minNormal "PE",
  ex "2^-16382 + 2^-16498 tz: no UE"
    (F128.ofCLiteralWith? .towardZero "0x1.00000000000000000000000000001p-16382L") minNormal "PE",
  ex "decimal just above 2^-16382 rn: no UE"
    (F128.ofCLiteral? "3.3621031431120935062626778173217527e-4932L") minNormal "PE",
  ex "long decimal just below 2^-16382 rn: tiny before rounding"
    (F128.ofCLiteral? ("3.36210314311209350626267781732175260259807934484647124010882722980874269939071" ++
      String.ofList (List.replicate 2000 '9') ++ "e-4932L")) minNormal "UE PE",
  ex "long decimal just above 2^-16382 rn: no UE"
    (F128.ofCLiteral? ("3.36210314311209350626267781732175260259807934484647124010882722980874269939073" ++
      String.ofList (List.replicate 2000 '0') ++ "1e-4932L")) minNormal "PE",
  ex "largest finite, decimal" (F128.ofCLiteral? "1.189731495357231765085759326628007e4932L")
    maxFinite "PE",
  ex "largest finite, hex" (F128.ofCLiteral? "0x1.ffffffffffffffffffffffffffffp16383L") maxFinite "",
  ex "above the overflow threshold rn: +inf"
    (F128.ofCLiteral? "1.18973149535723176508575932662800708e4932L") inf "OE PE",
  ex "below the overflow threshold rn: largest finite"
    (F128.ofCLiteral? "1.18973149535723176508575932662800707e4932L") maxFinite "PE",
  ex "above the nearest-even overflow threshold tz: largest finite, no overflow"
    (F128.ofCLiteralWith? .towardZero "1.18973149535723176508575932662800708e4932L") maxFinite "PE",
  ex "0x1p16384L rn: +inf" (F128.ofCLiteral? "0x1p16384L") inf "OE PE",
  ex "0x1p16384L tz: largest finite" (F128.ofCLiteralWith? .towardZero "0x1p16384L") maxFinite "OE PE",
  ex "1e99999999999999L rn: +inf" (F128.ofCLiteral? "1e99999999999999L") inf "OE PE",
  ex "1e-99999999999999L rn: +0" (F128.ofCLiteral? "1e-99999999999999L") 0 "UE PE",
  ex "-0.0L signed" (F128.ofSignedLiteral? "-0.0L") 0x80000000000000000000000000000000 "",
  ex "-0.1L signed" (F128.ofSignedLiteral? "-0.1L") (tenthUp + 2 ^ 127) "PE",
  exErr "1.0 to F128.ofCLiteral?" (F128.ofCLiteral? "1.0") (.wrongType .longDouble .double),
  exErr "1.0f to F128.ofCLiteral?" (F128.ofCLiteral? "1.0f") (.wrongType .longDouble .float),
  exErr "-1.0 to F128.ofSignedLiteral?" (F128.ofSignedLiteral? "-1.0") (.wrongType .longDouble .double),
  exErr "1.0LL to F128.ofCLiteral?" (F128.ofCLiteral? "1.0LL") (.syntax ""),
  ⟨"1.0L to parseCFloat", reprStr (parseCFloat "1.0L" |>.toOption),
    reprStr (some (⟨.decimal, 10, -1, .longDouble⟩ : CLiteral))⟩]

/-- Syntax errors are compared by class only (the message is free). -/
def agrees (e : Ex) : Bool :=
  e.got == e.want || (e.want.startsWith "IEEEFloat.ParseError.syntax" && e.got.startsWith "IEEEFloat.ParseError.syntax")

/-- Block `f128-literals`: (checked, failures). -/
def check (quiet : Bool := false) : IO (Nat × Nat) := do
  let mut fails := 0
  for e in examples do
    if !agrees e then
      fails := fails + 1
      IO.println s!"FAIL f128 literal example {e.name}: got {e.got} want {e.want}"
    else if !quiet then
      IO.println s!"ok   f128 literal example {e.name}"
  return (examples.length, fails)

end F128LitExamples
end HardwareFloatTest
