/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import AArch64Float
import HardwareFloatTest.Rng

open IEEEFloat

/-!
# `printf` conversions: known answers and the arithmetic helpers

Checked on compiled code (`lake -d tests test` block `printf`, and the
`#guard`s at build time):

* known answers of `X86Float.C.formatDouble`, `formatFloat`,
  `formatLongDouble` and the AArch64 forms, derived from C11 7.21.6.1 and
  the stated implementation-defined choices: rounding to a precision in
  each mode (ties in the nearest mode, a negative number in the directed
  modes), the carry out of the leading hexadecimal digit, `%g`'s choice of
  style and removal of zeros, `#`, the flags and field width, infinities and
  NaNs, and the x87 layout of `%La`;
* `Printf.roundQ` (compiled as `roundQImpl`) against `roundToInt` on the
  exact rational, in all six modes;
* `Printf.floorLog10` (compiled as `floorLog10Fast`) against its defining
  inequalities, decided on natural numbers;
* `ConvSpec.parse?` of `ConvSpec.render` on random specifications;
* `Num.ofBits` against `Bits.toRat?` and the classification, on random
  encodings of five formats.
-/

namespace HardwareFloatTest.PrintfUnit

open Printf

/-! ## Known answers -/

def spec (s : String) : ConvSpec := (ConvSpec.parse? s).getD {}

def d (s : String) (x : UInt64) (rm : RoundingMode := .nearestEven) : String :=
  X86Float.C.formatDoubleWith rm (spec s) (F64.ofBits x.toBitVec)

def fl (s : String) (x : UInt32) (rm : RoundingMode := .nearestEven) : String :=
  X86Float.C.formatFloatWith rm (spec s) (F32.ofBits x.toBitVec)

def ld (s : String) (se : UInt16) (sig : UInt64) (rm : RoundingMode := .nearestEven) : String :=
  X86Float.C.formatLongDoubleWith rm (spec s) ⟨sig, se⟩

def q (s : String) (hi lo : UInt64) (rm : RoundingMode := .nearestEven) : String :=
  AArch64Float.C.formatLongDoubleWith rm (spec s) (F128.ofBits (hi.toBitVec ++ lo.toBitVec))

-- the specification parser
#guard ConvSpec.parse? "%-+ #012.5Le" =
  some { minus := true, plus := true, space := true, alt := true, zero := true, width := 12, prec := some 5, conv := .e }
#guard ConvSpec.parse? "%.f" = some { prec := some 0, conv := .f }
#guard ConvSpec.parse? "%d" = none
#guard ConvSpec.parse? "%5.2" = none
#guard ConvSpec.parse? "e" = none
#guard (spec "%+08.3a").render = "%+08.3a"

-- %a of double: exact, trailing zeros removed
#guard d "%a" 0x3ff8000000000000 = "0x1.8p+0"
#guard d "%a" 0x3ff0000000000000 = "0x1p+0"
#guard d "%A" 0x3ff8000000000000 = "0X1.8P+0"
#guard d "%a" 0 = "0x0p+0"
#guard d "%a" 0x8000000000000000 = "-0x0p+0"
#guard d "%a" 1 = "0x0.0000000000001p-1022"
#guard d "%a" 0x0008000000000000 = "0x0.8p-1022"
#guard d "%a" 0x7fefffffffffffff = "0x1.fffffffffffffp+1023"
#guard d "%#a" 0 = "0x0.p+0"
-- %a with a precision: rounded in the mode, the carry kept as a leading 2
#guard d "%.0a" 0x3ff8000000000000 = "0x2p+0"
#guard d "%.0a" 0x3ff8000000000000 .towardZero = "0x1p+0"
#guard d "%.0a" 0xbff8000000000000 .up = "-0x1p+0"
#guard d "%.0a" 0xbff8000000000000 .down = "-0x2p+0"
#guard d "%.1a" 0x3ff0800000000000 = "0x1.0p+0"
#guard d "%.1a" 0x3ff0800000000000 .up = "0x1.1p+0"
#guard d "%.0a" 0x0008000000000000 = "0x0p-1022"
#guard d "%.0a" 0x0008000000000000 .up = "0x1p-1022"
#guard d "%.0a" 0x7fefffffffffffff = "0x2p+1023"
#guard d "%.3A" 0x3ff8000000000000 = "0X1.800P+0"
-- %a of a number with more bits than the layout's digits: nothing is cut
-- before the rounding (1 + 2^-53 in the binary64 layout)
def gen (h : HexForm) (s : String) (m : Nat) (e : Int) (rm : RoundingMode := .nearestEven) : String :=
  Printf.format h (spec s) rm (.fin false m e)
#guard gen (.ieee Format.binary64) "%a" (2 ^ 53 + 1) (-53) = "0x1.00000000000008p+0"
#guard gen (.ieee Format.binary64) "%.13a" (2 ^ 53 + 1) (-53) .up = "0x1.0000000000001p+0"
#guard gen (.ieee Format.binary64) "%.13a" (2 ^ 53 + 1) (-53) = "0x1.0000000000000p+0"
#guard gen (.ieee Format.binary64) "%.13a" (2 ^ 54 + 3) (-54) = "0x1.0000000000001p+0"
#guard gen (.ieee Format.binary64) "%a" 1 (-1080) = "0x0.000000000000004p-1022"
#guard gen (.ieee Format.binary32) "%a" (2 ^ 30 + 1) (-30) = "0x1.00000004p+0"
#guard gen .x87 "%a" (2 ^ 64 + 1) (-64) = "0x8.0000000000000008p-3"
#guard gen .x87 "%.15a" (2 ^ 64 + 1) (-64) .up = "0x8.000000000000001p-3"
-- %a padding: zeros after 0x
#guard d "%010.2a" 0x3ff8000000000000 = "0x01.80p+0"
#guard d "%+015a" 0x3ff0000000000000 = "+0x000000001p+0"
#guard d "%-12a" 0x3ff8000000000000 = "0x1.8p+0    "
#guard d "% a" 0x3ff8000000000000 = " 0x1.8p+0"
-- %e
#guard d "%e" 0 = "0.000000e+00"
#guard d "%e" 0x8000000000000000 = "-0.000000e+00"
#guard d "%.0e" 0x4004000000000000 = "2e+00"
#guard d "%.0e" 0x4004000000000000 .up = "3e+00"
#guard d "%#.0e" 0x4004000000000000 = "2.e+00"
#guard d "%e" 0x7fefffffffffffff = "1.797693e+308"
#guard d "%.3e" 0x7fefffffffffffff = "1.798e+308"
#guard d "%e" 1 = "4.940656e-324"
#guard d "%.20e" 0x3fb999999999999a = "1.00000000000000005551e-01"
#guard d "%E" 0x3fb999999999999a = "1.000000E-01"
#guard d "%.2e" 0x4058fc0000000000 = "9.99e+01"
#guard d "%.1e" 0x4058fc0000000000 = "1.0e+02"
-- %f
#guard d "%f" 0 = "0.000000"
#guard d "%.0f" 0x3fe0000000000000 = "0"
#guard d "%.0f" 0x3fe0000000000000 .up = "1"
#guard d "%.0f" 0x3ff8000000000000 = "2"
#guard d "%.0f" 0x4004000000000000 = "2"
#guard d "%#.0f" 0x4004000000000000 = "2."
#guard d "%.1f" 0x3fd0000000000000 = "0.2"
#guard d "%.1f" 0x3fd0000000000000 .up = "0.3"
#guard d "%.1f" 0xbfd0000000000000 .down = "-0.3"
#guard d "%010.3f" 0x8000000000000000 = "-00000.000"
#guard d "%.0f" 0x4415af1d78b58c40 = "100000000000000000000"
#guard d "%f" 0x0000000000000001 = "0.000000"
#guard d "%.3f" 0x3feffbe76c8b4396 = "1.000"
-- %g
#guard d "%g" 0 = "0"
#guard d "%#g" 0 = "0.00000"
#guard d "%g" 0x8000000000000000 = "-0"
#guard d "%g" 0x40f86a0000000000 = "100000"
#guard d "%g" 0x412e848000000000 = "1e+06"
#guard d "%#g" 0x412e848000000000 = "1.00000e+06"
#guard d "%g" 0x3f1a36e2eb1c432d = "0.0001"
#guard d "%g" 0x3ee4f8b588e368f1 = "1e-05"
#guard d "%g" 0x419d6f3454000000 = "1.23457e+08"
#guard d "%.0g" 0x3ff8000000000000 = "2"
#guard d "%.3g" 0x3ff8000000000000 = "1.5"
#guard d "%#.3g" 0x3ff8000000000000 = "1.50"
#guard d "%.10g" 0x4023ffffef39085f = "9.9999995"
-- `#` keeps the zeros when rounding carries %g into the exponential style
-- (999.5 at precision 3: X = 3 = P, so %.2e)
#guard d "%#.3g" 0x408f3c0000000000 = "1.00e+03"
#guard d "%.3g" 0x408f3c0000000000 = "1e+03"
#guard d "%#.3g" 0x408f3c0000000000 .down = "999."
#guard d "%g" 0x4023ffffef39085f = "10"
#guard d "%#.10g" 0x3f1a36e2eb1c432d = "0.0001000000000"
#guard d "%08g" 0x8000000000000000 = "-0000000"
#guard d "%G" 0x412e848000000000 = "1E+06"
-- infinities and NaNs: no zero padding, sign bit shown, no payload
#guard d "%f" 0x7ff0000000000000 = "inf"
#guard d "%F" 0x7ff0000000000000 = "INF"
#guard d "%e" 0xfff0000000000000 = "-inf"
#guard d "%010.3f" 0x7ff0000000000000 = "       inf"
#guard d "%-10.2e" 0x7ff0000000000000 = "inf       "
#guard d "%+g" 0x7ff8000000000000 = "+nan"
#guard d "%g" 0xfff8000000000000 = "-nan"
#guard d "%08g" 0xfff8000000000000 = "    -nan"
#guard d "%A" 0x7ff0000000000001 = "NAN"
#guard d "% e" 0x7ff8000000000000 = " nan"
-- float: printed as the double it promotes to
#guard fl "%a" 0x3f800000 = "0x1p+0"
#guard fl "%a" 1 = "0x1p-149"
#guard fl "%.10f" 0x3dcccccd = "0.1000000015"
#guard fl "%.10f" 0x3dcccccd .towardZero = "0.1000000014"
#guard fl "%g" 0x7f800000 = "inf"
-- x87 long double: %La on the 64-bit significand
#guard ld "%La" 0x3fff 0x8000000000000000 = "0x8p-3"
#guard ld "%La" 0x3ffb 0xcccccccccccccccd = "0xc.ccccccccccccccdp-7"
#guard ld "%La" 0x4000 0xc000000000000000 = "0xcp-2"
#guard ld "%La" 0 0 = "0x0p+0"
#guard ld "%La" 0x8000 0 = "-0x0p+0"
#guard ld "%La" 0 1 = "0x0.000000000000001p-16385"
#guard ld "%La" 0 0x4000000000000000 = "0x4p-16385"
#guard ld "%.0La" 0x3fff 0xf800000000000000 = "0x1p+1"
#guard ld "%.1La" 0x3fff 0xffffffffffffffff = "0x1.0p+1"
#guard ld "%#.0La" 0x3fff 0xffffffffffffffff = "0x1.p+1"
#guard ld "%.20La" 0x3fff 0xf800000000000000 = "0xf.80000000000000000000p-3"
#guard ld "%Le" 0 1 = "3.645200e-4951"
#guard ld "%Lg" 0 0x4000000000000000 = "1.68105e-4932"
-- a pseudo-denormal prints as its value; unsupported encodings as NaNs
#guard ld "%La" 0 0x8000000000000000 = "0x8p-16385"
#guard ld "%Le" 0 0x8000000000000000 = "3.362103e-4932"
#guard ld "%Le" 0 0x8000000000000001 = "3.362103e-4932" -- glibc: 3.645200e-4951 (tests/ORACLES.md)
#guard ld "%La" 0x0001 0x4000000000000000 = "nan"
#guard ld "%La" 0x8001 0x4000000000000000 = "-nan"
#guard ld "%Lf" 0x7fff 0 = "nan"
#guard ld "%Lf" 0xffff 0x8000000000000000 = "-inf"
#guard ld "%Lf" 0x7fff 0xc000000000000000 = "nan"
-- binary128 long double (AArch64): %La as 0x1.…p
#guard q "%La" 0x3fff000000000000 0 = "0x1p+0"
#guard q "%La" 0x3fff800000000000 0 = "0x1.8p+0"
#guard q "%La" 0 1 = "0x0.0000000000000000000000000001p-16382"
#guard q "%.40Le" 0x3ffb999999999999 0x999999999999999a =
  "1.0000000000000000000000000000000000481482e-01"
#guard q "%.0La" 0x3fff800000000000 0 = "0x2p+0"
-- the C views agree on double and float
#guard AArch64Float.C.formatDouble (spec "%.17g") (F64.ofBits 0x3fb999999999999a#64) =
  X86Float.C.formatDouble (spec "%.17g") (F64.ofBits 0x3fb999999999999a#64)
#guard AArch64Float.C.formatFloat (spec "%a") (F32.ofBits 0x3f800001#32) = "0x1.000002p+0"

/-! ## Checks on compiled code -/

def allModes : List RoundingMode := [.nearestEven, .nearestAway, .towardZero, .up, .down, .odd]

/-- The defining inequalities of `⌊log₁₀ (N / D)⌋`, on natural numbers. -/
def isFloorLog10 (N D : Nat) (X : Int) : Bool :=
  let le (x : Int) := if 0 ≤ x then 10 ^ x.toNat * D ≤ N else D ≤ N * 10 ^ (-x).toNat
  le X && !le (X + 1)

def randSpec (g : Rng) : ConvSpec × Rng := Id.run do
  let mut g := g
  let mut bits : Array Nat := #[]
  for _ in [0:9] do
    let (x, g') := g.below 100
    bits := bits.push x
    g := g'
  let conv := #[Conv.a, .A, .e, .E, .f, .F, .g, .G][bits[0]! % 8]!
  return ({ minus := bits[1]! < 30, plus := bits[2]! < 30, space := bits[3]! < 30,
            alt := bits[4]! < 30, zero := bits[5]! < 30,
            width := if bits[6]! < 50 then 0 else bits[6]!,
            prec := if bits[7]! < 30 then none else some bits[8]!, conv }, g)

def formats : List Format := [Format.binary16, Format.binary32, Format.binary64, Format.x87, Format.binary128]

def check : IO (Nat × Nat) := do
  IO.println "printf: rounding, floorLog10, the specification parser and the decoding"
  let mut checks := 0
  let mut fails := 0
  let mut g := Rng.ofSeed 20261222
  -- roundQ against roundToInt on the exact rational
  for _ in [0:3000] do
    let (a, g1) := g.next
    let (b, g2) := g1.below 1000
    let (sh, g3) := g2.below 80
    g := g3
    let N := a.toNat >>> sh
    let D := b + 1
    for rm in allModes do
      for neg in [false, true] do
        checks := checks + 1
        if roundQ rm neg N D != roundToInt rm neg ((N : Rat) / D) then
          fails := fails + 1
          if fails ≤ 10 then IO.println s!"  FAIL roundQ {repr rm} {neg} {N} {D}"
  -- floorLog10 against its definition, over ratios across 600 decades
  for _ in [0:3000] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (s1, g3) := g2.below 1000
    let (s2, g4) := g3.below 1000
    g := g4
    let N := (a.toNat + 1) * 2 ^ s1
    let D := (b.toNat + 1) * 2 ^ s2
    checks := checks + 1
    if !isFloorLog10 N D (floorLog10 N D) then
      fails := fails + 1
      if fails ≤ 10 then IO.println s!"  FAIL floorLog10 {N} {D}"
  -- powers of ten exactly, and their neighbours
  for k in [0:400] do
    for (N, D) in [(10 ^ k, 1), (10 ^ k - 1, 1), (10 ^ k + 1, 1), (1, 10 ^ k), (1, 10 ^ k + 1),
        (1, 10 ^ k - 1), (3, 3 * 10 ^ k), (7 * 10 ^ k, 7)] do
      if N > 0 && D > 0 then
        checks := checks + 1
        if !isFloorLog10 N D (floorLog10 N D) then
          fails := fails + 1
          if fails ≤ 10 then IO.println s!"  FAIL floorLog10 {N} {D}"
  -- parse? ∘ render
  for _ in [0:5000] do
    let (cs, g1) := randSpec g
    g := g1
    checks := checks + 1
    if ConvSpec.parse? cs.render != some cs then
      fails := fails + 1
      if fails ≤ 10 then IO.println s!"  FAIL parse? (render) {cs.render}"
    checks := checks + 1
    if ConvSpec.parse? (cs.render "L") != some cs then
      fails := fails + 1
      if fails ≤ 10 then IO.println s!"  FAIL parse? (render L) {cs.render "L"}"
  -- Num.ofBits against the library's decoding
  for f in formats do
    for _ in [0:2000] do
      let (x, g1) := g.next
      let (y, g2) := g1.next
      g := g2
      let b : Bits f := BitVec.ofNat f.width (x.toNat * 2 ^ 64 + y.toNat)
      checks := checks + 1
      let n := Num.ofBits b
      let ok := match n with
        | .fin _ _ _ => n.toRat? == Bits.toRat? b
        | .inf s => b.isInf && s == b.sign
        | .nan s => b.isNaN && s == b.sign
      if !ok then
        fails := fails + 1
        if fails ≤ 10 then IO.println s!"  FAIL Num.ofBits ⟨{f.e}, {f.p}⟩ {b.toNat}"
  IO.println s!"  {checks} checked, {fails} failures"
  return (checks, fails)

end HardwareFloatTest.PrintfUnit
