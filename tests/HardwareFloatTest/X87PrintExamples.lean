/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# x87 printing examples

`X87.Ext.toHexString` and `X87.Ext.toShortestDecimal` on one encoding of
each class (`lake -d tests test` block `x87-print`), with and without the `L`
suffix, and the read-back through `X87.Ext.parseHexOutput` and
`X87.Ext.ofSignedLiteral?`.  An unsupported encoding prints in the raw form
from both printers.  The finite decimal strings were checked against
glibc by `lake -d tests exe printtest --x87`.  On the same encodings,
`X87.Ext.toValueString` and `ToString` give the decimal of a finite value
and the hex printer's form otherwise, `X87.toDecChars` gives the
decimal printer's characters, `Repr` prints `X86Float.X87.Ext.ofBits` and
the 20 hex digits, and `Hashable` is the same on equal encodings and
different on these.  Encodings are written as the 16-bit
sign-and-exponent and the 64-bit significand.
-/
namespace HardwareFloatTest
namespace X87PrintExamples

open IEEEFloat X86Float X87

/-- The x87 value with sign-and-exponent word `se` and significand `m`. -/
def x80 (se : Nat) (m : Nat) : Ext := Ext.ofBits (BitVec.ofNat 80 (se * 2 ^ 64 + m))

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- One example: the encoding, its hex and `L`-suffixed hex strings, its
`L`-suffixed shortest decimal for a finite value, and the encoding the
parsers read back (the encoding itself, or for a pseudo-denormal the
canonical normal). -/
structure Ex where
  name : String
  x : Ext
  hex : String
  hexL : String
  decL : Option String
  back : Ext

def ex (name : String) (x : Ext) (h hL : String) (d : Option String) (back : Option Ext := none) :
    Ex :=
  ⟨name, x, h, hL, d, back.getD x⟩

def examples : List Ex := [
  ex "one" (x80 0x3FFF 0x8000000000000000) "0x1p+0" "0x1p+0L" (some "1e0L"),
  ex "-1.5" (x80 0xBFFF 0xC000000000000000) "-0x1.8p+0" "-0x1.8p+0L" (some "-1.5e0L"),
  ex "0.8 rounded" (x80 0x3FFE 0xCCCCCCCCCCCCCCCD) "0x1.999999999999999ap-1" "0x1.999999999999999ap-1L"
    (some "8e-1L"),
  ex "largest finite" (x80 0x7FFE 0xFFFFFFFFFFFFFFFF) "0x1.fffffffffffffffep+16383"
    "0x1.fffffffffffffffep+16383L" (some "1.189731495357231765e4932L"),
  ex "smallest normal" (x80 0x0001 0x8000000000000000) "0x1p-16382" "0x1p-16382L"
    (some "3.3621031431120935063e-4932L"),
  ex "smallest denormal" (x80 0x0000 0x0000000000000001) "0x0.0000000000000002p-16382"
    "0x0.0000000000000002p-16382L" (some "4e-4951L"),
  ex "largest denormal" (x80 0x8000 0x7FFFFFFFFFFFFFFF) "-0x0.fffffffffffffffep-16382"
    "-0x0.fffffffffffffffep-16382L" (some "-3.362103143112093506e-4932L"),
  ex "zero" (x80 0x0000 0) "0x0p+0" "0x0p+0L" (some "0e0L"),
  ex "negative zero" (x80 0x8000 0) "-0x0p+0" "-0x0p+0L" (some "-0e0L"),
  ex "pseudo-denormal: its value" (x80 0x0000 0x8000000000000001) "0x1.0000000000000002p-16382"
    "0x1.0000000000000002p-16382L" (some "3.3621031431120935066e-4932L") (some (x80 0x0001 0x8000000000000001)),
  ex "negative pseudo-denormal, zero fraction" (x80 0x8000 0x8000000000000000) "-0x1p-16382"
    "-0x1p-16382L" (some "-3.3621031431120935063e-4932L") (some (x80 0x8001 0x8000000000000000)),
  ex "infinity: no suffix" (x80 0x7FFF 0x8000000000000000) "inf" "inf" none,
  ex "negative infinity" (x80 0xFFFF 0x8000000000000000) "-inf" "-inf" none,
  ex "indefinite" (x80 0xFFFF 0xC000000000000000) "-qnan:0x0" "-qnan:0x0" none,
  ex "quiet NaN payload" (x80 0x7FFF 0xC000000000000001) "qnan:0x1" "qnan:0x1" none,
  ex "signalling NaN" (x80 0x7FFF 0x8000000000000005) "snan:0x5" "snan:0x5" none,
  ex "unnormal: raw form" (x80 0x3FFF 0x4000000000000000) "x87:0x3fff4000000000000000"
    "x87:0x3fff4000000000000000" none,
  ex "unnormal with the value of one, if J were set" (x80 0x3FFF 0) "x87:0x3fff0000000000000000"
    "x87:0x3fff0000000000000000" none,
  ex "negative unnormal: the sign twice" (x80 0xBFFF 0x4000000000000000) "-x87:0xbfff4000000000000000"
    "-x87:0xbfff4000000000000000" none,
  ex "pseudo-zero (unnormal, zero fraction)" (x80 0x0001 0) "x87:0x00010000000000000000"
    "x87:0x00010000000000000000" none,
  ex "pseudo-infinity" (x80 0x7FFF 0) "x87:0x7fff0000000000000000" "x87:0x7fff0000000000000000" none,
  ex "pseudo-NaN" (x80 0xFFFF 0x4000000000000001) "-x87:0xffff4000000000000001"
    "-x87:0xffff4000000000000001" none]

/-- Block `x87-print`: (checked, failures). -/
def check (quiet : Bool := false) : IO (Nat × Nat) := do
  let mut fails := 0
  let mut n := 0
  for e in examples do
    let mut errs : List String := []
    let h := e.x.toHexString
    let hL := e.x.toHexString true
    if h != e.hex then errs := errs ++ [s!"hex {h}, want {e.hex}"]
    if hL != e.hexL then errs := errs ++ [s!"hex L {hL}, want {e.hexL}"]
    if Ext.parseHexOutput h != some e.back then
      errs := errs ++ [s!"parseHexOutput {h}: {(Ext.parseHexOutput h).map (hex ·.toBits.toNat)}"]
    if e.x.isUnsupported then
      -- the decimal printer gives the raw form too, never a number
      for sfx in [false, true] do
        let s := e.x.toShortestDecimal sfx
        if s != e.hex then errs := errs ++ [s!"decimal (suffix {sfx}) {s}, want {e.hex}"]
        if Ext.parseHexOutput s != some e.x then
          errs := errs ++ [s!"parseHexOutput of decimal {s}"]
    if let some d := e.decL then
      let s := e.x.toShortestDecimal true
      if s != d then errs := errs ++ [s!"decimal {s}, want {d}"]
      if e.x.toShortestDecimal ++ "L" != s then errs := errs ++ ["decimal without suffix"]
      for str in [s, hL] do
        match Ext.ofSignedLiteral? str with
        | .ok (b, _) => if b != e.back then errs := errs ++ [s!"ofSignedLiteral? {str}: {hex b.toBits.toNat}"]
        | .error _ => errs := errs ++ [s!"ofSignedLiteral? {str}: rejected"]
    n := n + 1
    if errs.isEmpty then
      if !quiet then IO.println s!"ok   x87 print {e.name}"
    else
      fails := fails + 1
      IO.println s!"FAIL x87 print {e.name}: {errs}"
  -- `toValueString` (and `ToString`): the decimal of a finite value, the hex
  -- printer's form otherwise; `X87.toDecChars` is the decimal printer's
  -- characters; `Repr` and `Hashable` on the same encodings
  let hashes := examples.map (hash ·.x)
  for e in examples do
    let mut errs : List String := []
    let want := if e.x.toRat?.isSome then e.x.toShortestDecimal else e.x.toHexString
    if e.x.toValueString != want then errs := errs ++ [s!"toValueString {e.x.toValueString}, want {want}"]
    if toString e.x != want then errs := errs ++ [s!"toString {toString e.x}"]
    for sfx in [false, true] do
      if String.ofList (X87.toDecChars e.x.toBits sfx) != X87.toShortestDecimal e.x.toBits sfx then
        errs := errs ++ [s!"toDecChars (suffix {sfx})"]
    let digits := String.ofList (Nat.toDigits 16 e.x.toBits.toNat)
    let r := s!"X86Float.X87.Ext.ofBits 0x{String.ofList (List.replicate (20 - digits.length) '0')}{digits}#80"
    if reprStr e.x != r then errs := errs ++ [s!"repr {reprStr e.x}, want {r}"]
    if hash e.x != hash (Ext.ofBits e.x.toBits) || hashes.count (hash e.x) != 1 then
      errs := errs ++ ["hash"]
    n := n + 1
    if errs.isEmpty then
      if !quiet then IO.println s!"ok   x87 print value string and instances {e.name}"
    else
      fails := fails + 1
      IO.println s!"FAIL x87 print value string and instances {e.name}: {errs}"
  return (n, fails)

end X87PrintExamples
end HardwareFloatTest
