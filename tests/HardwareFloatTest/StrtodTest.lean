/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.LitTest
import HardwareFloatTest.LitTestX87
import HardwareFloatTest.LitTestF128
import HardwareFloatTest.StrtodUnit

open IEEEFloat

/-!
# `strtod`, `strtof` and `strtold` against glibc

Support code for `lake -d tests exe littest strtod` (`HardwareFloatTest.LitTestMain`):
the C library entry points of `X86Float/C/Strtod.lean` and
`AArch64Float/C/Strtod.lean` against glibc's `strtod`, `strtof` and
`strtold`, run as black boxes through the oracles of `tests/literals`
(`strtod_oracle.c` for `d` and `f`, `strtold_oracle.c` for the x87 format,
`strtof128_oracle.c` for binary128), in the four rounding modes.

Each input is the whole C string, white space, sign and trailing
characters included.  Everything the oracle reports is compared: the bit
pattern of the result (NaN payloads and zero signs included), the number
of characters consumed, the exceptions IE, ZE, OE, UE and PE, and whether
`errno` is `ERANGE`.

* On x86-64, `X86Float.C.strtodWith`, `strtofWith` and `strtoldWith`
  against `strtod`, `strtof` and `strtold` (the x87 format).  binary128 is
  checked against `strtof128` as `Strtod.toBits .afterRounding
  Format.binary128`, the binary128 conversion with x86-64's tininess rule,
  since glibc on x86-64 detects tininess after rounding.
* On AArch64, `AArch64Float.C.strtodWith`, `strtofWith` and `strtoldWith`
  (binary128) against `strtod`, `strtof` and `strtold`.
* On either host, in process: the AArch64 entry points against the x86
  ones at the same format (`beforeFromAfter`): the same value and end
  pointer, and the same flags and `ERANGE` except that underflow (and with
  it `ERANGE`) is also raised for an inexact result of the smallest normal
  magnitude whose exact value is below it.

The inputs are white space, a sign, a body and a tail.  A body is a
grammar-valid C constant (`LitTest.genValid`, so with its suffix), a value
near a rounding boundary of binary64 or binary32 (`LitTest.genNearValues`),
a partial or complete `INF`, `INFINITY`, `NAN` or `NAN(…)` in mixed case
with random n-char-sequences, or garbage over the grammar's alphabet; a
tail is empty, a partial exponent (`e`, `e+`, `p-`), `x`, `.`, a suffix or
more garbage.  A new-line cannot be sent through the line protocol; the
unit block `strtod` covers it.

One libc behaviour is accepted: `ERANGE` stored by a NaN result whose
payload is out of the range of `strtoull` (`payloadOutOfRange`), when the
oracle does so on `payloadProbe`.  The bits, flags and end pointer are still
compared there.

Faults (`--fault`): `ulp` (a finite nonzero result one unit higher),
`flag` (inexact flipped), `zerosign`, `nan` (the lowest payload bit of a
NaN result flipped), `end` (the end pointer one further) and `erange`
(the `ERANGE` result flipped), applied to our result before comparison.
-/

open X86Float HardwareFloatTest HardwareFloatTest.LitTest

namespace HardwareFloatTest.StrtodTest

/-! ## Faults -/

inductive SFault where
  | none | ulp | flag | zeroSign | nan | endPtr | erange
deriving DecidableEq, Repr, Inhabited

def SFault.name : SFault → String
  | .none => "none" | .ulp => "ulp" | .flag => "flag" | .zeroSign => "zerosign" | .nan => "nan"
  | .endPtr => "end" | .erange => "erange"

def SFault.all : List SFault := [.ulp, .flag, .zeroSign, .nan, .endPtr, .erange]

def SFault.ofString? (s : String) : Option SFault := (SFault.none :: SFault.all).find? (·.name == s)

/-- A result in the oracle's terms: the bit pattern, characters consumed,
flags in MXCSR bit order, `ERANGE`. -/
structure Out where
  bits : Nat
  consumed : Nat
  flags : Nat
  erange : Bool
deriving DecidableEq, Repr, Inhabited

/-- A bit layout: total width, exponent bits, bits below the exponent
(the trailing significand, with the x87 integer bit). -/
structure Layout where
  name : String
  width : Nat
  ebits : Nat
  low : Nat
  /-- Hex digits the oracle prints. -/
  hexW : Nat

def L64 : Layout := ⟨"d", 64, 11, 52, 16⟩
def L32 : Layout := ⟨"f", 32, 8, 23, 8⟩
def L80 : Layout := ⟨"x87", 80, 15, 64, 20⟩
def L128 : Layout := ⟨"f128", 128, 15, 112, 32⟩

def Layout.expOf (L : Layout) (b : Nat) : Nat := b / 2 ^ L.low % 2 ^ L.ebits
/-- The fraction bits below the exponent (for x87 without the integer bit). -/
def Layout.fracOf (L : Layout) (b : Nat) : Nat :=
  if L.width == 80 then b % 2 ^ 63 else b % 2 ^ L.low

def SFault.apply (k : SFault) (L : Layout) (o : Out) : Out :=
  let e := L.expOf o.bits
  let maxE := 2 ^ L.ebits - 1
  let zero := e == 0 && o.bits % 2 ^ L.low == 0
  match k with
  | .none => o
  | .ulp => if e != maxE && !zero then { o with bits := o.bits + 1 } else o
  | .flag => { o with flags := o.flags ^^^ 0x20 }
  | .zeroSign => if zero then { o with bits := o.bits ^^^ 2 ^ (L.width - 1) } else o
  | .nan => if e == maxE && L.fracOf o.bits != 0 then { o with bits := o.bits ^^^ 1 } else o
  | .endPtr => if o.consumed > 0 then { o with consumed := o.consumed + 1 } else o
  | .erange => { o with erange := !o.erange }

/-! ## Our results -/

def outOf {α : Type} (toNat : α → Nat) (r : Strtod.Result α) : Out :=
  ⟨toNat r.value, r.consumed, flagNat r.flags, r.erange⟩

def x87Nat (x : X87.Ext) : Nat := x.se.toNat * 2 ^ 64 + x.sig.toNat

def x86D (rm : RoundingMode) (s : String) : Out := outOf (·.bits.toNat) (X86Float.C.strtodWith rm s)
def x86F (rm : RoundingMode) (s : String) : Out := outOf (·.bits.toNat) (X86Float.C.strtofWith rm s)
def x86L (rm : RoundingMode) (s : String) : Out := outOf x87Nat (X86Float.C.strtoldWith rm s)
def a64D (rm : RoundingMode) (s : String) : Out := outOf (·.bits.toNat) (AArch64Float.C.strtodWith rm s)
def a64F (rm : RoundingMode) (s : String) : Out := outOf (·.bits.toNat) (AArch64Float.C.strtofWith rm s)
def a64L (rm : RoundingMode) (s : String) : Out := outOf (·.toBits.toNat) (AArch64Float.C.strtoldWith rm s)
/-- binary128 with tininess after rounding (glibc's `strtof128` on x86-64). -/
def afterQ (rm : RoundingMode) (s : String) : Out :=
  outOf (·.toNat) (Strtod.toBits .afterRounding Format.binary128 rm s)

/-- What the AArch64 entry point must return when the x86 one (tininess
after rounding, format `f`) returns `o`: underflow and `ERANGE` are also
raised for an inexact result of the smallest normal magnitude whose exact
value is below `2^emin`. -/
def beforeFromAfter (f : Format) (L : Layout) (s : String) (o : Out) : Out :=
  let pe := o.flags &&& 0x20 != 0
  let oe := o.flags &&& 0x08 != 0
  let minNormal := L.expOf o.bits == 1 && o.bits % 2 ^ L.low == 0
  let extra :=
    if pe && !oe && minNormal then
      match Strtod.Scan.scan s.toList with
      | some (_, .num k ds e, _) => isTinyBefore f (Strtod.numValue k ds e)
      | _ => false
    else false
  if extra then { o with flags := o.flags ||| 0x10, erange := true } else o

/-! ## Inputs -/

def wsChoices : Array String := #["", "", "", "", " ", "  ", "\t", " \t", "\x0b", "\x0c", "\r", " \x0b\x0c\r\t "]
def signChoices : Array String := #["", "", "", "+", "-", "-", "+-", "--", "- ", "+ "]
def tailChoices : Array String :=
  #["", "", "", "", "x", "e", "e+", "E-", "p", "p+", "P-7", ".", "..", "f", "L", " 1", "(", ")", "_",
    "0x", "e5", "p3", "1", "a", "\u00a0"]

/-- Spell `w` with each letter in random case. -/
def randCase (w : String) : Gen String := do
  let mut out := ""
  for c in w.toList do
    out := out.push (if ← coin then c.toUpper else c)
  return out

/-- A random n-char-sequence: digits, letters, `_`, often an integer
constant (decimal, octal, hexadecimal) of any size. -/
def randNChars : Gen String := do
  match ← rand 8 with
  | 0 => return ""
  | 1 => return toString (← randBits (1 + (← rand 70)))
  | 2 => return "0x" ++ toHex (← randBits (1 + (← rand 130)))
  | 3 => return "0X" ++ (toHex (← randBits (1 + (← rand 70)))).toUpper
  | 4 => return "0" ++ String.ofList ((Nat.toDigits 8 (← randBits (1 + (← rand 66)))))
  | 5 => pick #["0x", "08", "0b1", "_", "abc", "1x", "0x7fffffffffffffff", "18446744073709551615",
      "18446744073709551616", "0xfffffffffffff", "0x8000000000000", "0x400000", "0x3fffff",
      "0x4000000000000000", "0x3fffffffffffffff", "0x8000000000000000000000000000", "nan", "inf"]
  | _ =>
    let n ← rand 6
    let mut s := ""
    for _ in [0:n] do s := s.push (← pick "0123456789abcxyzXYZ_".toList.toArray)
    return s

def randSpecial : Gen String := do
  match ← rand 6 with
  | 0 => randCase "inf"
  | 1 => randCase "infinity"
  | 2 => randCase (← pick #["i", "in", "infi", "infin", "infini", "infinit", "infinityy", "nan", "na", "n"])
  | 3 => randCase "nan"
  | 4 => return (← randCase "nan") ++ "(" ++ (← randNChars) ++ ")"
  | _ => return (← randCase "nan") ++ "(" ++ (← randNChars) ++ (← pick #["", "(", " )", "-)", ".)"])

def randBody : Gen String := do
  match ← rand 10 with
  | 0 | 1 | 2 => return (← genValid).1
  | 3 | 4 => randSpecial
  | 5 => genGarbage
  | 6 => pick #["0x", "0x.", "0x.p1", "0x1p", ".", "", "e5", ".e1", "0", "00x1", "0xg", "1e+", "1.e",
      "0X.8P", "1.5e+-3"]
  | _ => return (← genValid).1

/-- One random input. -/
def randInput : Gen String := do
  let ws ← pick wsChoices
  let sg ← pick signChoices
  let body ← randBody
  let tail ← pick tailChoices
  let tail2 ← if ← coin 8 then genGarbage else pure ""
  return ws ++ sg ++ body ++ tail ++ tail2

/-- Inputs from the boundary values of `LitTest.genNearValues`, with random
white space, sign and tail. -/
def nearInputs (f : Fmt) (n : Nat) : Gen (Array String) := do
  let cases ← genNearValues f n
  let mut out := #[]
  for c in cases do
    -- drop a `f` suffix half of the time (it ends the subject either way)
    let drop ← coin
    let s := if (c.s.endsWith "f" || c.s.endsWith "F") && drop then String.ofList c.s.toList.dropLast else c.s
    out := out.push ((← pick wsChoices) ++ (← pick #["", "-", "+"]) ++ s ++ (← pick tailChoices))
  return out

/-- Fixed inputs, run in every mode. -/
def handInputs : Array String :=
  (StrtodUnit.handStrings.filter (!·.contains '\n')).toArray ++
  #["1e400", "-1e400", "1e-400", "-1e-400", "2.4703282292062327e-324", "2.4703282292062328e-324",
    "2.2250738585072011e-308", "2.2250738585072013e-308", "0x1.fffffffffffff8p-1023",
    "0x1.fffffffffffffp-1023", "0x1.ffffffffffffffp-1023", "1e-320", "0x1p-1074", "-0x1p-1075",
    "1.7976931348623158e308", "1.797693134862315808e308", "1.7976931348623159e308",
    "3.4028235677973366e38", "3.4028235677973367e38", "1.1754942e-38", "1.17549435e-38",
    "0x1.fffffep-127", "1e-46", "1.18973149535723176506e4932", "1.18973149535723176502e4932",
    "3.3621031431120935063e-4932", "0x1p-16445", "0x1p-16446", "0x1.fffffffffffffffep-16383",
    "1e-5000", "-1e5000", "0x1p-16494", "0x1p-16495", "6.47517511943802511092443895822764655e-4966",
    "1e999999999999999999999", "1e-999999999999999999999", "0e999999999999999999999",
    "-0", "+0", "-0x0p+99999", "-0.0e-99999", " -nan", "-NAN(0x1)", "nan(0x7ff)",
    "  +INFINITY", "-Infinity!", "inf(", "nan(0x8000000000000000000000000000)"]

/-! ## `ERANGE` from an out-of-range NaN payload -/

/-- The value of an n-char-sequence read as a whole `strtoull` base-0
subject (C11 7.22.1.4), unsaturated, or `none` when it is not one.  Read
independently of `Strtod.payloadOf`. -/
def payloadValue? (q : List Char) : Option Nat :=
  let dv (c : Char) : Nat := if StrtodUnit.isDec c then c.toNat - 48 else (StrtodUnit.low c).toNat - 87
  let val (b : Nat) (ds : List Char) : Nat := ds.foldl (fun a c => a * b + dv c) 0
  match q with
  | '0' :: x :: r =>
    if x == 'x' || x == 'X' then
      if r != [] && r.all StrtodUnit.isHex then some (val 16 r) else none
    else if (x :: r).all (fun c => '0' ≤ c && c ≤ '7') then some (val 8 (x :: r)) else none
  | [] => none
  | q => if q.all StrtodUnit.isDec then some (val 10 q) else none

/-- Whether the subject of `s` is `NAN(q)` with `q` a `strtoull` subject
whose value exceeds `2^64 − 1`.  Some glibc versions (2.39, on Ubuntu
24.04) then return the quiet NaN, raise nothing, and store `ERANGE` in
`errno`.  C11 7.22.1.3p10 stores `ERANGE` only for a result that overflows
or underflows, and `Strtod.toBits` does not store it here. -/
def payloadOutOfRange (s : String) : Bool :=
  match Strtod.Scan.scan s.toList with
  | some (_, .nan (some q), _) => match payloadValue? q with
    | some v => v ≥ 2 ^ 64
    | none => false
  | _ => false

/-- The probe for that behaviour, sent to every oracle in nearest mode. -/
def payloadProbe : String := "nan(0x10000000000000000)"

#guard payloadOutOfRange payloadProbe
#guard payloadOutOfRange " -NaN(18446744073709551616)x"
#guard !payloadOutOfRange "nan(18446744073709551615)"
#guard !payloadOutOfRange "nan(0x10000000000000000g)"
#guard !payloadOutOfRange "1e400"

/-! ## Running -/

def modes : List Char := ['n', 'u', 'd', 'z']

structure Job where
  L : Layout
  ours : RoundingMode → String → Out
  /-- `strtod_oracle`'s type letter, or `none` for the `long double` oracles. -/
  ty : Option Char
  oracle : String

/-- Compare `ours` with the oracle's answers on `(mode, string)` queries.
With `nanErange` (the oracle stored `ERANGE` on `payloadProbe`), an
`ERANGE` from the oracle where ours has none is accepted when
`payloadOutOfRange` holds and everything else agrees; such cases are
counted under the tag `…/nan-payload-erange`. -/
def compare (r0 : Report) (j : Job) (fault : SFault) (nanErange : Bool) (qs : Array (Char × String))
    (ans : Array Answer) : IO Report := do
  let mut r := r0
  for h : i in [0:qs.size] do
    let (m, s) := qs[i]
    let a := ans[i]!
    let o := fault.apply j.L (j.ours (modeOf m) s)
    r := r.check s!"{j.L.name}/{j.oracle}"
    let what := s!"{j.L.name} {repr s} mode {m}"
    if a.len != s.utf8ByteSize then
      r ← r.fail s!"{what}: the oracle saw {a.len} bytes"
    else if o.bits != a.bits then
      r ← r.fail s!"{what}: ours {toHex o.bits j.L.hexW}, {j.oracle} {toHex a.bits j.L.hexW}"
    else if o.consumed != a.consumed then
      r ← r.fail s!"{what}: consumed ours {o.consumed}, {j.oracle} {a.consumed}"
    else if o.flags &&& 0x3d != a.flags &&& 0x3d then
      r ← r.fail s!"{what}: flags ours {toHex o.flags 2}, {j.oracle} {toHex a.flags 2} (bits {toHex o.bits j.L.hexW})"
    else if nanErange && a.erange && !o.erange && payloadOutOfRange s then
      let tag := s!"{j.L.name}/{j.oracle}/nan-payload-erange"
      r := { r with perTag := r.perTag.insert tag (r.perTag.getD tag 0 + 1) }
    else if o.erange != a.erange then
      r ← r.fail s!"{what}: ERANGE ours {o.erange}, {j.oracle} {a.erange} (bits {toHex o.bits j.L.hexW})"
  return r

def runJob (r : Report) (j : Job) (fault : SFault) (qs : Array (Char × String)) : IO Report := do
  let qs' := qs.push ('n', payloadProbe)
  let ans ← match j.ty with
    | some t => runOracle (qs'.map fun (m, s) => ({ ty := t, mode := m, s } : Query))
    | none =>
      if j.L.width == 80 then LitTestX87.runOracle qs' else LitTestF128.runOracle qs'
  let nanErange := ans[qs.size]!.erange
  if nanErange then
    IO.println s!"  {j.oracle}: stores ERANGE for an out-of-range NaN payload; accepted there only"
  compare r j fault nanErange qs' ans

/-- The in-process check of the AArch64 entry points against the x86
ones: returns the report. -/
def a64VsX86 (r0 : Report) (fault : SFault) (qs : Array (Char × String)) : IO Report := do
  let mut r := r0
  let jobs : List (Layout × Format × (RoundingMode → String → Out) × (RoundingMode → String → Out)) :=
    [(L64, Format.binary64, x86D, a64D), (L32, Format.binary32, x86F, a64F),
      (L128, Format.binary128, afterQ, a64L)]
  for (L, f, after, before) in jobs do
    for (m, s) in qs do
      let rm := modeOf m
      r := r.check s!"{L.name}/a64-vs-x86"
      let want := beforeFromAfter f L s (after rm s)
      let got := fault.apply L (before rm s)
      if got != want then
        r ← r.fail s!"a64 {L.name} {repr s} mode {m}: {repr got}, expected {repr want}"
  return r

def isA64Host : Bool := System.Platform.target.startsWith "aarch64"

def run (full : Bool) (seed : UInt64) (fault : SFault) : IO UInt32 := do
  IO.println s!"littest strtod {if full then "full" else "quick"} seed {seed} fault {fault.name} host {System.Platform.target}"
  for p in [LitTest.oraclePath, LitTestX87.oraclePath, LitTestF128.oraclePath] do
    unless ← p.pathExists do
      IO.eprintln s!"oracle {p} not found: run `make -C tests/literals`"
      return 3
  let t0 ← IO.monoMsNow
  let n := if full then 400000 else 25000
  let near := if full then 20000 else 1000
  let strs : Array String := (handInputs ++ (Id.run do
      let g := do
        let mut out := #[]
        for _ in [0:n] do out := out.push (← randInput)
        out := out ++ (← nearInputs F64f near) ++ (← nearInputs F32f near)
        return out
      (g.run (Rng.ofSeed (Rng.deriveSeed seed "strtod"))).1)).filter (!·.contains '\n')
  -- every mode for the hand-written inputs and one input in four; nearest otherwise
  let qs : Array (Char × String) := Id.run do
    let mut out := #[]
    for h : i in [0:strs.size] do
      let s := strs[i]
      if i < handInputs.size || i % 4 == 0 then
        for m in modes do out := out.push (m, s)
      else out := out.push ('n', s)
    return out
  let mut r : Report := {}
  let x87 ← LitTestX87.oracleSkip?
  let q ← LitTestF128.oracleName
  if isA64Host then
    r ← runJob r ⟨L64, a64D, some 'd', "strtod"⟩ fault qs
    r ← runJob r ⟨L32, a64F, some 'f', "strtof"⟩ fault qs
    match q with
    | .ok "strtold" => r ← runJob r ⟨L128, a64L, none, "strtold"⟩ fault qs
    | .ok other => IO.println s!"  binary128 oracle is {other}, not strtold: skipped"
    | .error why => IO.println s!"  binary128: {why}"
  else
    r ← runJob r ⟨L64, x86D, some 'd', "strtod"⟩ fault qs
    r ← runJob r ⟨L32, x86F, some 'f', "strtof"⟩ fault qs
    match x87 with
    | none => r ← runJob r ⟨L80, x86L, none, "strtold"⟩ fault qs
    | some why => IO.println s!"  x87: {why}"
    match q with
    | .ok "strtof128" => r ← runJob r ⟨L128, afterQ, none, "strtof128"⟩ fault qs
    | .ok other => IO.println s!"  binary128 oracle is {other} on an x86-64 host: skipped"
    | .error why => IO.println s!"  binary128: {why}"
  r ← a64VsX86 r fault qs
  let t1 ← IO.monoMsNow
  IO.println s!"  {strs.size} strings, {qs.size} queries per format, {r.checks} checks in {t1 - t0} ms"
  for (tag, k) in r.perTag.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"    {tag}: {k}"
  IO.println s!"TOTAL checked={r.checks} failures={r.failures} errors=0 fault={fault.name} seed={seed}"
  if r.checks == 0 then return 4
  if r.failures > 0 then
    IO.eprintln s!"FAIL: {r.failures} mismatches (seed {seed})"
    return 1
  IO.println "littest strtod: all checks passed"
  return 0

end HardwareFloatTest.StrtodTest
