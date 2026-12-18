/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float.F128

/-!
# binary128 printing examples

`F128.toHexString` and `F128.toShortestDecimal` on encodings of each class
(`lake -d tests test` block `f128-print`), with and without the `L`
suffix, and the read-back through `F128.parseHexOutput` and
`F128.ofSignedLiteral?`.  Infinities and NaNs print in the hex printer's
form from both printers, never suffixed, and read back exactly.  The
finite decimal strings and the hex strings were checked against glibc
(`strfromf128` with `%.*e` and `%a` on x86-64) by `lake -d tests exe printtest
--f128`.  Encodings are written as 32 hex digits.
-/
namespace HardwareFloatTest
namespace F128PrintExamples

open IEEEFloat AArch64Float F128

def q (n : Nat) : IEEEFloat.F128 := .ofBits (BitVec.ofNat 128 n)

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- One example: the encoding, its hex and `L`-suffixed hex strings, and
its `L`-suffixed shortest decimal (`none` for infinities and NaNs, which
print as the hex string). -/
structure Ex where
  name : String
  x : IEEEFloat.F128
  hex : String
  hexL : String
  decL : Option String

def examples : List Ex := [
  ⟨"one", q 0x3FFF0000000000000000000000000000, "0x1p+0", "0x1p+0L", some "1e0L"⟩,
  ⟨"-1.5", q 0xBFFF8000000000000000000000000000, "-0x1.8p+0", "-0x1.8p+0L", some "-1.5e0L"⟩,
  ⟨"0.1 rounded", q 0x3FFB999999999999999999999999999A, "0x1.999999999999999999999999999ap-4",
    "0x1.999999999999999999999999999ap-4L", some "1e-1L"⟩,
  ⟨"one half plus one ulp", q 0x3FFE0000000000000000000000000001,
    "0x1.0000000000000000000000000001p-1", "0x1.0000000000000000000000000001p-1L",
    some "5.000000000000000000000000000000001e-1L"⟩,
  ⟨"largest finite", q 0x7FFEFFFFFFFFFFFFFFFFFFFFFFFFFFFF, "0x1.ffffffffffffffffffffffffffffp+16383",
    "0x1.ffffffffffffffffffffffffffffp+16383L", some "1.189731495357231765085759326628007e4932L"⟩,
  ⟨"smallest normal", q 0x00010000000000000000000000000000, "0x1p-16382", "0x1p-16382L",
    some "3.3621031431120935062626778173217526e-4932L"⟩,
  ⟨"smallest subnormal", q 1, "0x0.0000000000000000000000000001p-16382",
    "0x0.0000000000000000000000000001p-16382L", some "6e-4966L"⟩,
  ⟨"largest subnormal, negative", q 0x8000FFFFFFFFFFFFFFFFFFFFFFFFFFFF,
    "-0x0.ffffffffffffffffffffffffffffp-16382", "-0x0.ffffffffffffffffffffffffffffp-16382L",
    some "-3.362103143112093506262677817321752e-4932L"⟩,
  ⟨"zero", q 0, "0x0p+0", "0x0p+0L", some "0e0L"⟩,
  ⟨"negative zero", q 0x80000000000000000000000000000000, "-0x0p+0", "-0x0p+0L", some "-0e0L"⟩,
  ⟨"infinity: no suffix", q 0x7FFF0000000000000000000000000000, "inf", "inf", none⟩,
  ⟨"negative infinity", q 0xFFFF0000000000000000000000000000, "-inf", "-inf", none⟩,
  ⟨"A64 default NaN (sqrtl)", q 0x7FFF8000000000000000000000000000, "qnan:0x0", "qnan:0x0", none⟩,
  ⟨"soft-float default NaN", q 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF, "qnan:0x7fffffffffffffffffffffffffff",
    "qnan:0x7fffffffffffffffffffffffffff", none⟩,
  ⟨"negative quiet NaN payload", q 0xFFFF8000000000000000000000000001, "-qnan:0x1", "-qnan:0x1", none⟩,
  ⟨"signalling NaN", q 0x7FFF0000000000000000000000000005, "snan:0x5", "snan:0x5", none⟩]

/-- Block `f128-print`: (checked, failures). -/
def check (quiet : Bool := false) : IO (Nat × Nat) := do
  let mut fails := 0
  let mut n := 0
  for e in examples do
    let mut errs : List String := []
    let h := toHexString e.x
    let hL := toHexString e.x true
    if h != e.hex then errs := errs ++ [s!"hex {h}, want {e.hex}"]
    if hL != e.hexL then errs := errs ++ [s!"hex L {hL}, want {e.hexL}"]
    if (parseHexOutput h).map (·.toBits.toNat) != some e.x.toBits.toNat then
      errs := errs ++ [s!"parseHexOutput {h}: {(parseHexOutput h).map (hex ·.toBits.toNat)}"]
    match e.decL with
    | some d =>
      let s := toShortestDecimal e.x true
      if s != d then errs := errs ++ [s!"decimal {s}, want {d}"]
      if toShortestDecimal e.x ++ "L" != s then errs := errs ++ ["decimal without suffix"]
      for str in [s, hL] do
        match ofSignedLiteral? str with
        | .ok (b, _) => if b != e.x then errs := errs ++ [s!"ofSignedLiteral? {str}: {hex b.toBits.toNat}"]
        | .error _ => errs := errs ++ [s!"ofSignedLiteral? {str}: rejected"]
    | none =>
      for sfx in [false, true] do
        let s := toShortestDecimal e.x sfx
        if s != e.hex then errs := errs ++ [s!"decimal (suffix {sfx}) {s}, want {e.hex}"]
        if (parseHexOutput s).map (·.toBits.toNat) != some e.x.toBits.toNat then
          errs := errs ++ [s!"parseHexOutput of decimal {s}"]
    n := n + 1
    if errs.isEmpty then
      if !quiet then IO.println s!"ok   f128 print {e.name}"
    else
      fails := fails + 1
      IO.println s!"FAIL f128 print {e.name}: {errs}"
  return (n, fails)

end F128PrintExamples
end HardwareFloatTest
