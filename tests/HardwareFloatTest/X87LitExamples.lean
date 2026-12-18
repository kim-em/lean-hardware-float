/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# x87 `long double` literal examples

Known answers for the x87 literal entry points on `X86Float.X87.Ext`,
checked on the compiled code (`lake -d tests test` block `x87-literals`).  Each expected value
is derived from IEEE 754-2019 and the x87 format (15-bit exponent with bias
16383, 64-bit significand with an explicit integer bit, smallest normal
2^-16382, smallest subnormal 2^-16445, largest finite (2 - 2^-63)·2^16383;
tininess after rounding), and agrees with glibc's `strtold` on an AMD EPYC
9R14.  Encodings are written as the 16-bit sign and exponent and the 64-bit
significand.

* `1.0L`: 2^0, exponent 0x3FFF, significand 2^63; exact in every mode.
* `0.1L`: in [2^-4, 2^-3), so exponent 0x3FFB; 0.1·2^67 = 14757395258967641292.8,
  that is 0xCCCCCCCCCCCCCCCC and 0.8, so nearest-even and upward give
  0xCCCCCCCCCCCCCCCD, downward and toward zero 0xCCCCCCCCCCCCCCCC; inexact.
* `0x1p-16445L`: the smallest subnormal, exact (an exact tiny result raises
  no underflow).  `0x1p-16446L` is half of it: nearest-even ties to +0,
  upward gives the smallest subnormal, both with UE and PE.
* `0x1.fffffffffffffffep-16383L` is 2^-16382 - 2^-16446: with an unbounded
  exponent it is exact (64 significant bits) and below 2^-16382, so it is
  tiny; at the format it is the midpoint between the largest subnormal
  (odd significand) and 2^-16382, and nearest-even gives 2^-16382: UE PE.
* `1.18973149535723176502e4932L` is just below the largest finite
  1.18973149535723176502126…e4932: nearest-even gives it, PE.  The
  overflow threshold of nearest-even is (2 - 2^-64)·2^16383 =
  1.18973149535723176505351…e4932, so `1.18973149535723176506e4932L`
  overflows in nearest-even: +∞, OE PE.  Toward zero it gives the largest
  finite with PE only: rounded with an unbounded exponent it is still the
  largest finite, so it does not overflow (the threshold there is 2^16384).
  `0x1p16384L` overflows in both: +∞, and toward zero the largest finite,
  OE PE.
* `-0.0L` through `X87.Ext.ofSignedLiteral?`: the sign bit alone, no flags.
* `1.0` and `1.0f` through `X87.Ext.ofCLiteral?`: `wrongType .longDouble
  .double` and `.float`; `1.0L` through `F64.ofCLiteral?` and
  `F32.ofCLiteral?`: `wrongType .double .longDouble` and `.float`; through
  `ofCLiteral`: `ParseError.longDouble`.
* `X87.ofCLiteral?`, on the 80-bit encoding, agrees with
  `X87.Ext.ofCLiteral?` on each literal above, the rejected ones included.
-/
namespace HardwareFloatTest
namespace X87LitExamples

open IEEEFloat X86Float

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The flags as a string. -/
def flStr (fl : Flags) : String :=
  let b (n : String) (v : Bool) := if v then n ++ " " else ""
  (b "IE" fl.invalid ++ b "DE" fl.denormal ++ b "ZE" fl.divByZero ++ b "OE" fl.overflow ++
    b "UE" fl.underflow ++ b "PE" fl.precision).trimAscii.toString

def showRes (r : Except ParseError (X87.Ext × Flags)) : String :=
  match r with
  | .ok (b, fl) => s!"{hex b.toBits.toNat} {flStr fl}".trimAscii.toString
  | .error e => reprStr e

/-- The expected result `se:m` with flags `st`. -/
def want80 (se m : Nat) (st : String) : String := s!"{hex (se * 2 ^ 64 + m)} {st}".trimAscii.toString

structure Ex where
  name : String
  got : String
  want : String

def ex (name : String) (r : Except ParseError (X87.Ext × Flags)) (se m : Nat) (st : String) : Ex :=
  ⟨name, showRes r, want80 se m st⟩

def exErr {α : Type} (name : String) (r : Except ParseError α) (e : ParseError) : Ex :=
  ⟨name, (match r with | .ok _ => "ok" | .error e => reprStr e), reprStr e⟩

def examples : List Ex := [
  ex "1.0L rn" (X87.Ext.ofCLiteral? "1.0L") 0x3FFF 0x8000000000000000 "",
  ex "1.0L up" (X87.Ext.ofCLiteralWith? .up "1.0L") 0x3FFF 0x8000000000000000 "",
  ex "1.0L dn" (X87.Ext.ofCLiteralWith? .down "1.0L") 0x3FFF 0x8000000000000000 "",
  ex "1.0L tz" (X87.Ext.ofCLiteralWith? .towardZero "1.0L") 0x3FFF 0x8000000000000000 "",
  ex "0.1L rn" (X87.Ext.ofCLiteral? "0.1L") 0x3FFB 0xCCCCCCCCCCCCCCCD "PE",
  ex "0.1L up" (X87.Ext.ofCLiteralWith? .up "0.1L") 0x3FFB 0xCCCCCCCCCCCCCCCD "PE",
  ex "0.1L dn" (X87.Ext.ofCLiteralWith? .down "0.1L") 0x3FFB 0xCCCCCCCCCCCCCCCC "PE",
  ex "0.1L tz" (X87.Ext.ofCLiteralWith? .towardZero "0.1L") 0x3FFB 0xCCCCCCCCCCCCCCCC "PE",
  ex "0.1l rn (lower-case suffix)" (X87.Ext.ofCLiteral? "0.1l") 0x3FFB 0xCCCCCCCCCCCCCCCD "PE",
  ex "smallest subnormal 0x1p-16445L" (X87.Ext.ofCLiteral? "0x1p-16445L") 0 1 "",
  ex "half the smallest subnormal rn: +0" (X87.Ext.ofCLiteral? "0x1p-16446L") 0 0 "UE PE",
  ex "half the smallest subnormal up" (X87.Ext.ofCLiteralWith? .up "0x1p-16446L") 0 1 "UE PE",
  ex "2^-16382 - 2^-16446 rn: tiny, rounds to 2^-16382" (X87.Ext.ofCLiteral? "0x1.fffffffffffffffep-16383L")
    0x0001 0x8000000000000000 "UE PE",
  ex "largest finite, decimal" (X87.Ext.ofCLiteral? "1.18973149535723176502e+4932L")
    0x7FFE 0xFFFFFFFFFFFFFFFF "PE",
  ex "largest finite, hex" (X87.Ext.ofCLiteral? "0x1.fffffffffffffffep16383L") 0x7FFE 0xFFFFFFFFFFFFFFFF "",
  ex "above the overflow threshold rn: +inf" (X87.Ext.ofCLiteral? "1.18973149535723176506e4932L")
    0x7FFF 0x8000000000000000 "OE PE",
  ex "above the nearest-even overflow threshold tz: largest finite, no overflow"
    (X87.Ext.ofCLiteralWith? .towardZero "1.18973149535723176506e4932L") 0x7FFE 0xFFFFFFFFFFFFFFFF "PE",
  ex "0x1p16384L rn: +inf" (X87.Ext.ofCLiteral? "0x1p16384L") 0x7FFF 0x8000000000000000 "OE PE",
  ex "0x1p16384L tz: largest finite" (X87.Ext.ofCLiteralWith? .towardZero "0x1p16384L")
    0x7FFE 0xFFFFFFFFFFFFFFFF "OE PE",
  ex "1e99999999999999L rn: +inf" (X87.Ext.ofCLiteral? "1e99999999999999L") 0x7FFF 0x8000000000000000 "OE PE",
  ex "1e-99999999999999L rn: +0" (X87.Ext.ofCLiteral? "1e-99999999999999L") 0 0 "UE PE",
  ex "-0.0L signed" (X87.Ext.ofSignedLiteral? "-0.0L") 0x8000 0 "",
  ex "-0.1L signed" (X87.Ext.ofSignedLiteral? "-0.1L") 0xBFFB 0xCCCCCCCCCCCCCCCD "PE",
  exErr "1.0 to X87.Ext.ofCLiteral?" (X87.Ext.ofCLiteral? "1.0") (.wrongType .longDouble .double),
  exErr "1.0f to X87.Ext.ofCLiteral?" (X87.Ext.ofCLiteral? "1.0f") (.wrongType .longDouble .float),
  exErr "-1.0 to X87.Ext.ofSignedLiteral?" (X87.Ext.ofSignedLiteral? "-1.0") (.wrongType .longDouble .double),
  exErr "1.0L to F64.ofCLiteral?" (F64.ofCLiteral? "1.0L") (.wrongType .double .longDouble),
  exErr "1.0L to F32.ofCLiteral?" (F32.ofCLiteral? "1.0L") (.wrongType .float .longDouble),
  exErr "1.0LL to X87.Ext.ofCLiteral?" (X87.Ext.ofCLiteral? "1.0LL") (.syntax ""),
  ⟨"1.0L to ofCLiteral", reprStr (match ofCLiteral "1.0L" with | .error e => some e | .ok _ => none),
    reprStr (some ParseError.longDouble)⟩]

/-- Syntax errors are compared by class only (the message is free). -/
def agrees (e : Ex) : Bool :=
  e.got == e.want || (e.want.startsWith "IEEEFloat.ParseError.syntax" && e.got.startsWith "IEEEFloat.ParseError.syntax")

/-- Block `x87-literals`: (checked, failures). -/
def check (quiet : Bool := false) : IO (Nat × Nat) := do
  let mut fails := 0
  for e in examples do
    if !agrees e then
      fails := fails + 1
      IO.println s!"FAIL x87 literal example {e.name}: got {e.got} want {e.want}"
    else if !quiet then
      IO.println s!"ok   x87 literal example {e.name}"
  -- the encoding-level entry point against the value-level one
  let lits := ["1.0L", "0.1L", "0.1l", "0x1p-16445L", "0x1p-16446L", "0x1.fffffffffffffffep-16383L",
    "1.18973149535723176502e+4932L", "1.18973149535723176506e4932L", "0x1p16384L",
    "1e99999999999999L", "1e-99999999999999L", "1.0", "1.0f", "1.0LL", "-1.0L", ""]
  for l in lits do
    let a := (X87.ofCLiteral? l).map fun (b, fl) => (b.toNat, fl)
    let b := (X87.Ext.ofCLiteral? l).map fun (x, fl) => (x.toBits.toNat, fl)
    let same := match a, b with
      | .ok p, .ok q => p == q
      | .error e, .error e' => reprStr e == reprStr e'
      | _, _ => false
    if !same then
      fails := fails + 1
      IO.println s!"FAIL x87 literal X87.ofCLiteral? {l.quote}"
    else if !quiet then
      IO.println s!"ok   x87 literal X87.ofCLiteral? {l.quote}"
  return (examples.length + lits.length, fails)

end X87LitExamples
end HardwareFloatTest
