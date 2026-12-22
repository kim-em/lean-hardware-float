/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import AArch64Float
import HardwareFloatTest.Rng

open IEEEFloat

/-!
# `strtod`, `strtof` and `strtold`: known answers and an independent recogniser

Checked on compiled code (`lake -d tests test` block `strtod`, and the
`#guard`s at build time):

* known answers of `X86Float.C.strtod`, `strtof`, `strtold` and the AArch64
  forms, derived from C11 7.22.1.3 and IEEE 754-2019: the end pointer of
  partial subject sequences (`1e+`, `0x.p1`, `infinit`, `nan(1`), white
  space, signs, `-0`, rounding of a negative value in the directed modes,
  overflow and underflow with `ERANGE`, and the NaN payloads of
  `NAN(n-char-sequence)` (the choice of `Strtod.payloadOf`);
* `Strtod.Scan.scan` against an independent recogniser of the expected form
  (`longest`), written as a whole-string membership test tried on every
  prefix, longest first: the same end pointer, sign and subject (the
  number's exact value, read only from text that is a number, or the infinity, or the NaN's n-char-sequence), on
  hand-written strings and random strings over the grammar's alphabet;
* `Strtod.convert` (the specification: the exact value rounded by
  `roundBitsWith`) against `Strtod.convertImpl` (the digit converters) in
  all six rounding modes, both tininess rules and five formats.
-/

namespace HardwareFloatTest.StrtodUnit

open Strtod

/-! ## Known answers -/

def d (s : String) : Nat × Nat × Bool := let r := X86Float.C.strtod s; (r.value.bits.toNat, r.consumed, r.erange)
def dWith (rm : RoundingMode) (s : String) : Nat × Nat × Bool :=
  let r := X86Float.C.strtodWith rm s; (r.value.bits.toNat, r.consumed, r.erange)
def flagsOf (s : String) : Flags := (X86Float.C.strtod s).flags

-- partial subject sequences: the end pointer stops at the longest prefix
#guard d "1e+" == (0x3ff0000000000000, 1, false)
#guard d "1e" == (0x3ff0000000000000, 1, false)
#guard d "0x" == (0, 1, false)
#guard d "0x.p1" == (0, 1, false)
#guard d "0x1p" == (0x3ff0000000000000, 3, false)
#guard d "0x1.8" == (0x3ff8000000000000, 5, false)
#guard d "00x1" == (0, 2, false)
#guard d "1.e5" == (0x40f86a0000000000, 4, false)
#guard d "infinit" == (0x7ff0000000000000, 3, false)
#guard d "INFINITY" == (0x7ff0000000000000, 8, false)
#guard d "-iNf" == (0xfff0000000000000, 4, false)
#guard d "nan(1" == (0x7ff8000000000000, 3, false)
-- no subject sequence: nothing consumed, `+0`
#guard d "+-1" == (0, 0, false)
#guard d ".e1" == (0, 0, false)
#guard d "" == (0, 0, false)
#guard d "  " == (0, 0, false)
#guard d "in" == (0, 0, false)
-- white space (C11 7.4.1.10) and signs
#guard d " \t\n\x0b\x0c\r-0" == (0x8000000000000000, 8, false)
#guard d "-0x0p0" == (0x8000000000000000, 6, false)
#guard d " +.5" == (0x3fe0000000000000, 4, false)
#guard d "\u00a01" == (0, 0, false)
-- a negative value is negated before rounding
#guard dWith .up "-0.1" == (0xbfb9999999999999, 4, false)
#guard dWith .down "-0.1" == (0xbfb999999999999a, 4, false)
-- overflow and underflow
#guard d "1e400" == (0x7ff0000000000000, 5, true)
#guard dWith .towardZero "1e400" == (0x7fefffffffffffff, 5, true)
#guard dWith .up "-1e400" == (0xffefffffffffffff, 6, true)
#guard d "1e-400" == (0, 6, true)
#guard dWith .up "1e-400" == (1, 6, true)
#guard d "2.2250738585072011e-308" == (0xfffffffffffff, 23, true)
#guard d "0x1p-1074" == (1, 9, false)
#guard (flagsOf "1e400") == { overflow := true, precision := true }
#guard (flagsOf "1e-400") == { underflow := true, precision := true }
#guard (flagsOf "0x1p-1074") == {}
#guard (flagsOf "nan") == {} && (flagsOf "inf") == {}
-- tininess after rounding on x86, before on AArch64
#guard (X86Float.C.strtod "2.2250738585072013e-308").flags == { precision := true }
#guard (AArch64Float.C.strtod "2.2250738585072013e-308").flags == { underflow := true, precision := true }
#guard (AArch64Float.C.strtod "2.2250738585072013e-308").erange
#guard (AArch64Float.C.strtod "2.2250738585072013e-308").value == (X86Float.C.strtod "2.2250738585072013e-308").value
-- NaNs and their payloads
#guard d "nan" == (0x7ff8000000000000, 3, false)
#guard d "-NaN" == (0xfff8000000000000, 4, false)
#guard d "nan()" == (0x7ff8000000000000, 5, false)
#guard d "NAN(123)" == (0x7ff800000000007b, 8, false)
#guard d "nan(0x123)" == (0x7ff8000000000123, 10, false)
#guard d "nan(0123)" == (0x7ff8000000000053, 9, false)
#guard d "nan(08)" == (0x7ff8000000000000, 7, false)
#guard d "nan(0x)" == (0x7ff8000000000000, 7, false)
#guard d "nan(abc)" == (0x7ff8000000000000, 8, false)
#guard d "nan(-1)" == (0x7ff8000000000000, 3, false)
#guard d "nan(0x8000000000000)" == (0x7ff8000000000000, 20, false)
#guard d "nan(0xfffffffffffff)" == (0x7fffffffffffffff, 20, false)
#guard d "nan(18446744073709551616)" == (0x7fffffffffffffff, 25, false)
-- long payloads and exponents: the payload saturates as it is read, and a
-- trailing character that is not a digit of its base still gives the default NaN
#guard d ("nan(" ++ String.ofList (List.replicate 20000 '9') ++ ")") == (0x7fffffffffffffff, 20005, false)
#guard d ("nan(0x" ++ String.ofList (List.replicate 20000 'f') ++ "g)") == (0x7ff8000000000000, 20008, false)
#guard d ("1e" ++ String.ofList (List.replicate 100000 '9')) == (0x7ff0000000000000, 100002, true)
#guard d ("1e-" ++ String.ofList (List.replicate 100000 '9') ++ "x") == (0, 100003, true)
#guard d ("0e" ++ String.ofList (List.replicate 100000 '9')) == (0, 100002, false)
#guard (X86Float.C.strtof "nan(0x3fffff)").value.bits == 0x7fffffff
#guard (X86Float.C.strtof "nan(0x400000)").value.bits == 0x7fc00000
#guard (X86Float.C.strtof "-inf").value.bits == 0xff800000
#guard (X86Float.C.strtof "3.4028235677973367e38").value.bits == 0x7f800000
#guard (X86Float.C.strtof "3.4028235677973367e38").erange
-- `long double`: the x87 format on x86-64, binary128 on AArch64
#guard (X86Float.C.strtold "nan(0x4000000000000000)").value == X86Float.X87.Ext.ofBits 0x7fffc000000000000000#80
#guard (X86Float.C.strtold "-nan(0x3fffffffffffffff)").value == X86Float.X87.Ext.ofBits 0xffffffffffffffffffff#80
#guard (X86Float.C.strtold "0.1").value == X86Float.X87.Ext.ofBits 0x3ffbcccccccccccccccd#80
#guard (X86Float.C.strtold "0x1p-16446").flags == { underflow := true, precision := true }
#guard (AArch64Float.C.strtold "1").value == IEEEFloat.F128.ofBits 0x3fff0000000000000000000000000000#128
#guard (AArch64Float.C.strtold "nan(0x123)").value == IEEEFloat.F128.ofBits 0x7fff8000000000000000000000000123#128
#guard (AArch64Float.C.strtold "  -1e5000x").consumed == 9
#guard (AArch64Float.C.strtold "-1e5000").value == IEEEFloat.F128.ofBits 0xffff0000000000000000000000000000#128

/-! ## An independent recogniser of the expected form -/

def isDec (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isHex (c : Char) : Bool := isDec c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
def low (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- `s` is digits of `ok` with at most one `.`, and at least one digit. -/
def isMant (ok : Char → Bool) (s : List Char) : Bool :=
  s.all (fun c => ok c || c == '.') && s.count '.' ≤ 1 && s.any ok

/-- `s` is a letter of `ls`, an optional sign and one or more decimal digits. -/
def isExpPart (ls : List Char) (s : List Char) : Bool :=
  match s with
  | c :: r =>
    ls.contains c &&
      (match r with
       | '+' :: ds | '-' :: ds => ds ≠ [] && ds.all isDec
       | ds => ds ≠ [] && ds.all isDec)
  | [] => false

/-- Mantissa then optional exponent, tried at every split. -/
def isNumForm (ok : Char → Bool) (ls : List Char) (s : List Char) : Bool :=
  (List.range (s.length + 1)).any fun i =>
    isMant ok (s.take i) && (s.drop i == [] || isExpPart ls (s.drop i))

def isNChar (c : Char) : Bool := isDec c || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

/-- The whole of `s` (after the sign) is of an expected form. -/
def isBody (s : List Char) : Bool :=
  isNumForm isDec ['e', 'E'] s ||
  (match s with
   | '0' :: x :: r => (x == 'x' || x == 'X') && isNumForm isHex ['p', 'P'] r
   | _ => false) ||
  s.map low == "inf".toList || s.map low == "infinity".toList || s.map low == "nan".toList ||
  ((s.take 3).map low == "nan".toList && (s.drop 3).head? == some '(' && s.getLast? == some ')' &&
    s.length ≥ 5 && ((s.drop 4).dropLast).all isNChar)

def isSigned (s : List Char) : Bool :=
  match s with
  | '+' :: r | '-' :: r => isBody r
  | r => isBody r

def isWs (c : Char) : Bool := " \t\n\x0b\x0c\r".toList.contains c

/-- The independent answer: the end pointer of the longest prefix (after
the white space) of an expected form, if any. -/
def longest (cs : List Char) : Option Nat :=
  let ws := (cs.takeWhile isWs).length
  let r := cs.drop ws
  ((List.range (r.length + 1)).reverse.find? fun k => k > 0 && isSigned (r.take k)).map (ws + ·)

/-- The whole of `t` (after the sign) is a decimal or hexadecimal number. -/
def isNumText (t : List Char) : Bool :=
  isNumForm isDec ['e', 'E'] t ||
  (match t with
   | '0' :: x :: r => (x == 'x' || x == 'X') && isNumForm isHex ['p', 'P'] r
   | _ => false)

/-- The exact value of a number subject, read independently from its text
(after white space and the sign); `none` when the text is not a number. -/
def numberValue (t : List Char) : Option Rat :=
  if !isNumText t then none else
  let hex := match t with | '0' :: x :: _ => x == 'x' || x == 'X' | _ => false
  let body := if hex then t.drop 2 else t
  let ok := if hex then isHex else isDec
  let mant := body.takeWhile fun c => ok c || c == '.'
  let ex := body.drop mant.length
  let digits := mant.filter ok
  let nf := ((mant.dropWhile (· != '.')).drop 1).length
  let dv (c : Char) : Nat := if isDec c then c.toNat - 48 else (low c).toNat - 87
  let m : Nat := digits.foldl (fun a c => a * (if hex then 16 else 10) + dv c) 0
  let x : Int := match ex with
    | _ :: '-' :: ds => -(ds.foldl (fun a c => a * 10 + dv c) 0 : Nat)
    | _ :: '+' :: ds => (ds.foldl (fun a c => a * 10 + dv c) 0 : Nat)
    | _ :: ds => (ds.foldl (fun a c => a * 10 + dv c) 0 : Nat)
    | [] => 0
  if hex then some ((m : Rat) * (2 : Rat) ^ (x - 4 * (nf : Int)))
  else some ((m : Rat) * (10 : Rat) ^ (x - (nf : Int)))

#guard numberValue "inf".toList == none && numberValue "nan(1)".toList == none
#guard numberValue "0x.8p1".toList == some 1 && numberValue "1e".toList == none

/-- Compare the scanner with the independent recogniser on `cs`. -/
def scanOk (cs : List Char) : Bool :=
  match Scan.scan cs, longest cs with
  | none, none => true
  | some (neg, subj, n), some k =>
    n == k &&
    (let t := (cs.dropWhile isWs).take (n - (cs.takeWhile isWs).length)
     let (neg', t') := match t with
       | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
     neg == neg' &&
     match subj with
     | .num k ds e => numberValue t' == some (numValue k ds e)
     | .inf => !isNumText t' && (t'.map low == "inf".toList || t'.map low == "infinity".toList)
     | .nan none => !isNumText t' && t'.map low == "nan".toList
     | .nan (some q) => !isNumText t' && t' == (t'.take 3) ++ '(' :: q ++ [')'])
  | _, _ => false

def handStrings : List String :=
  ["1", "1.", ".5", ".", "1e", "1e+", "1e-5", "1E+05x", "0x", "0X1", "0x.", "0x.8", "0x.p1", "0x1p",
    "0x1p+", "0x1P-3", "0x1.8p1e", "00x1", "0xx1", "1.2.3", "..1", "1..", "infinit", "INFINITY",
    "infinityx", "iNfInItY", "inf", "in", "nan", "NaN(", "nan()", "nan(_a1)", "nan(a-b)", "nan(1",
    "nan(()", "nanq", "+-1", "-+1", "--1", "- 1", "+", "-", "", "  ", " \t1", "\n\r-0x1p0",
    "1e+-3", "1e++3", "0e", "0p1", "0xp1", "0x1e+3", "1f", "1L", "0x1.ffffp-1022", "9" ++ ".9e9",
    "+inf", "-nan(0x7)", "e5", "x", "\u00a01", "1\u00a0"]

def alphabet : Array Char := "0123456789.eEpPxX+-infatyINFATY()_ \tab".toList.toArray

/-- Random strings over the grammar's alphabet, with grammar fragments. -/
def randomStrings (n : Nat) (seed : UInt64) : Array String := Id.run do
  let frags := #["0x", "inf", "nan(", "infinity", "e+", "p-", "1.5", ".", "nan", ")", "e", "-"]
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  for _ in [0:n] do
    let (len, g1) := g.below 12; g := g1
    let mut s := ""
    for _ in [0:len] do
      let (k, g2) := g.below 3; g := g2
      if k == 0 then
        let (i, g3) := g.below frags.size; g := g3
        s := s ++ frags[i]!
      else
        let (i, g3) := g.below alphabet.size; g := g3
        s := s.push alphabet[i]!
    out := out.push s
  return out

/-! ## The specification against the implementation -/

def allModes : List RoundingMode := [.nearestEven, .nearestAway, .up, .down, .towardZero, .odd]

def formats : List Format := [Format.binary16, Format.binary32, Format.binary64, Format.x87, Format.binary128]

def numStrings : List String :=
  ["0", "-0", "1", "-1", "0.1", "-0.1", "1e400", "-1e-400", "1e-320", "-2.2250738585072011e-308",
    "2.2250738585072013e-308", "0x1.fffffffffffff8p-1023", "-0x1.ffffffp-127", "1.17549429e-38",
    "6.1e-5", "-65520", "65519.99", "3.4028235677973366e38", "-1.18973149535723176506e4932",
    "0x1p-16446", "-0x1p-16494", "0x1.ffffffffffffffffffffffffffff8p-16383", "123456789e-30",
    "-9.999999999999999e22"]

/-- Returns `(checks, failures)`. -/
def check : IO (Nat × Nat) := do
  IO.println "strtod: the scanner against an independent recogniser, the specification against the implementation"
  let mut checks := 0
  let mut fails := 0
  for s in handStrings.toArray ++ randomStrings 20000 20261222 do
    checks := checks + 1
    if !scanOk s.toList then
      fails := fails + 1
      if fails ≤ 10 then
        IO.println s!"  FAIL scan {repr s}: scan {repr (Scan.scan s.toList)}, independent {longest s.toList}"
  for s in numStrings do
    match Scan.scan s.toList with
    | some (neg, subj, _) =>
      for f in formats do
        for rm in allModes do
          for t in [Tininess.afterRounding, .beforeRounding] do
            checks := checks + 1
            if convert t f rm neg subj != convertImpl t f rm neg subj then
              fails := fails + 1
              if fails ≤ 10 then IO.println s!"  FAIL convert {repr s} {repr rm} {repr t} ⟨{f.e}, {f.p}⟩"
    | none =>
      checks := checks + 1; fails := fails + 1
      IO.println s!"  FAIL no subject in {repr s}"
  IO.println s!"  {checks} checked, {fails} failures"
  return (checks, fails)

end HardwareFloatTest.StrtodUnit
