/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.PrintTest
import AArch64Float.F128

open IEEEFloat

/-!
# Printing tests, binary128 `long double`

`printtest --f128`: `F128.toHexString` and `F128.toShortestDecimal` on
binary128 encodings of every class against glibc
(`tests/literals/shortest_oracle.c`, queries with type `q`: `printf("%La")`,
`printf("%.*Le")` and `strtold` where `long double` is binary128, as on
AArch64; `strfromf128` with `%a` and `%.Ne` and `strtof128` elsewhere).
The harness reads each pattern itself (sign, exponent, fraction) and
computes its class and exact value `(2^112·[e ≠ 0] + f) · 2^(max(e,1) -
16495)`.  For each pattern:

* the hex string reads back through `F128.parseHexOutput` as the pattern
  (NaN payloads included);
* for an infinity or NaN, `F128.toShortestDecimal` (with and without the
  suffix) is the hex string;
* for a finite value:
  * the digit count of the `L`-suffixed shortest decimal equals the
    oracle's (`%.*Le` in FE_DOWNWARD, FE_TOWARDZERO, FE_UPWARD and
    FE_TONEAREST, read back with the oracle's parser), and when glibc's
    nearest decimal reads back, the value is the same;
  * the decimal and the `L`-suffixed hex string read back as the pattern
    through `F128.ofSignedLiteral?` and through the oracle's parser;
  * the exact value of the hex string, read by the harness, is the
    pattern's value, and glibc's `%La` of the pattern is the same string
    (without the suffix) in all four rounding modes, reading back as the
    pattern;
* infinities read back through the oracle's parser.

Fault injection (`--fault`): `ulp`, `nan` and `zerosign` print a wrong
pattern (the next pattern for finite nonzero values, another NaN payload,
the other zero); `digits` appends digits to the decimal string that still
read back to the same bits.
-/

namespace HardwareFloatTest.PrintTestF128

open HardwareFloatTest.PrintTest AArch64Float

def exp128 (n : Nat) : Nat := n / 2 ^ 112 % 2 ^ 15
def frac128 (n : Nat) : Nat := n % 2 ^ 112
def sign128 (n : Nat) : Bool := n / 2 ^ 127 % 2 == 1
def mk128 (s : Bool) (e f : Nat) : Nat := (if s then 2 ^ 127 else 0) + e * 2 ^ 112 + f

inductive Cls where
  | finite | inf | nan
deriving DecidableEq, Repr

def cls128 (n : Nat) : Cls :=
  if exp128 n == 32767 then (if frac128 n == 0 then .inf else .nan) else .finite

/-- A dyadic value `(-1)^neg · m · 2^e`, with `m` odd or zero (then `e = 0`). -/
def norm2 (neg : Bool) (m : Nat) (e : Int) : Bool × Nat × Int := Id.run do
  if m == 0 then return (neg, 0, 0)
  let mut m := m
  let mut e := e
  while m % 2 == 0 do
    m := m / 2; e := e + 1
  return (neg, m, e)

/-- The exact value of a finite pattern. -/
def value128 (n : Nat) : Bool × Nat × Int :=
  norm2 (sign128 n) ((if exp128 n != 0 then 2 ^ 112 else 0) + frac128 n)
    ((max (exp128 n) 1 : Nat) - 16495)

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The exact value of a hex float `[-]0xH[.HHH]p±D[L]` (ours or glibc's). -/
def parseHexVal (s : String) : Option (Bool × Nat × Int) := do
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let cs := if cs.getLast? == some 'L' then cs.dropLast else cs
  let cs ← match cs with
    | '0' :: 'x' :: r => some r
    | _ => none
  let ip := cs.takeWhile (hexDigit? · |>.isSome)
  let cs := cs.drop ip.length
  let (fp, cs) := match cs with
    | '.' :: r => let fp := r.takeWhile (hexDigit? · |>.isSome); (fp, r.drop fp.length)
    | r => ([], r)
  if ip.isEmpty then none
  let ex ← match cs with
    | 'p' :: '-' :: r => if !r.isEmpty && r.all Char.isDigit then some (-((String.ofList r).toNat! : Int)) else none
    | 'p' :: '+' :: r => if !r.isEmpty && r.all Char.isDigit then some ((String.ofList r).toNat! : Int) else none
    | _ => none
  let m := (ip ++ fp).foldl (fun a c => a * 16 + (hexDigit? c).getD 0) 0
  return norm2 neg m (ex - 4 * fp.length)

/-- 32 lower-case hex digits. -/
def hex32 (n : Nat) : String :=
  let s := hexOf n
  String.ofList (List.replicate (32 - s.length) '0') ++ s

/-- The pattern the printers are given (the fault applied to `n`). -/
def printed (pf : PrintFault) (n : Nat) : Nat :=
  match pf.kind with
  | .ulp => if cls128 n == .finite && n % 2 ^ 127 != 0 then (n + 1) % 2 ^ 128 else n
  | .nanPayload =>
    if cls128 n == .nan then
      if cls128 (n ^^^ 1) == .nan then n ^^^ 1 else n ^^^ 2
    else n
  | .zeroSign => if cls128 n == .finite && n % 2 ^ 127 == 0 then n ^^^ 2 ^ 127 else n
  | _ => n

def q128 (n : Nat) : IEEEFloat.F128 := .ofBits (BitVec.ofNat 128 n)

/-- The library's reading of a string. -/
def readC (s : String) : Option Nat :=
  match F128.ofSignedLiteral? s with
  | .ok (b, _) => some b.toBits.toNat
  | .error _ => none

/-- The decimal string under test.  The `digits` fault appends digits to a
nonzero value, and only when the longer string still reads back to the same
bits; zeros are left alone. -/
def decString (pf : PrintFault) (n : Nat) : String :=
  let s := F128.toShortestDecimal (q128 (printed pf n)) true
  if !pf.digits then s else
  match parseOutput s 'L' with
  | some d =>
    if d.m == 0 then s else
    let j := 40 - min 36 (toString d.m).length
    let t := renderOut d.neg (d.m * 10 ^ j + 1) (d.e - j) d.suffix "L"
    if readC t == readC s then t else s
  | none => s

/-- Check a batch of 128-bit patterns. -/
def runBatch (r : Report) (tag : String) (xs : Array Nat) (pf : PrintFault := {}) : IO Report := do
  let mut r := r
  for n in xs do
    let s := F128.toHexString (q128 (printed pf n))
    r := { r with checks := r.checks + 1 }
    if (F128.parseHexOutput s).map (·.toBits.toNat) != some n then
      r ← r.fail s!"{tag} f128 hex round trip {hex32 n}: {s}"
    if cls128 n != .finite then
      for sfx in [false, true] do
        r := { r with checks := r.checks + 1 }
        let d := F128.toShortestDecimal (q128 (printed pf n)) sfx
        if d != s then
          r ← r.fail s!"{tag} f128 decimal of a non-finite {hex32 n}: {d}, want {s}"
  let fin := xs.filter (cls128 · == .finite)
  let infs := xs.filter (cls128 · == .inf)
  let decs := fin.map (decString pf)
  let hexsL := fin.map fun n => F128.toHexString (q128 (printed pf n)) true
  let qs := fin.map (fun n => s!"K q {hex32 (n % 2 ^ 127)}") ++ decs.map (s!"C q " ++ ·) ++
    hexsL.map (s!"C q " ++ ·) ++ fin.map (fun n => s!"A q {hex32 n}") ++
    infs.map fun n => s!"C q {F128.toHexString (q128 (printed pf n))}"
  let ans ← runOracle qs
  let nf := fin.size
  for i in [0:nf] do
    let n := fin[i]!
    let s := decs[i]!
    r := { r with checks := r.checks + 8 }
    match parseOutput s 'L' with
    | none => r ← r.fail s!"{tag} malformed decimal output {hex32 n}: {s}"
    | some d =>
      let k := d.digits
      r := { r with digitHist := r.digitHist.modify (min k 40) (· + 1) }
      if !d.suffix then
        r ← r.fail s!"{tag} suffix {hex32 n}: {s}"
      match ans[i]!.splitOn " " with
      | ["K", ks, near, rt] =>
        if ks.toNat? != some k then
          r ← r.fail s!"{tag} digits {hex32 n}: ours {s} ({k}), oracle {ks} ({near})"
        else if rt == "1" then
          match parseE near with
          | some (m, e) =>
            if (d.m, d.e) != (m, e) && d.m != 0 then
              r ← r.fail s!"{tag} not the nearest {hex32 n}: ours {s}, glibc {near}"
          | none => r ← r.err s!"{tag} bad oracle string {near}"
      | _ => r ← r.err s!"{tag} oracle answer {ans[i]!} for {hex32 n}"
    -- our own parser, on the decimal and the hex string
    if readC s != some n then
      r ← r.fail s!"{tag} library reader {hex32 n}: {s} -> {(readC s).map hex32}"
    let hs := hexsL[i]!
    if readC hs != some n then
      r ← r.fail s!"{tag} library reader hex {hex32 n}: {hs} -> {(readC hs).map hex32}"
    -- the exact value of our hex string
    if parseHexVal hs != some (value128 n) then
      r ← r.fail s!"{tag} hex value {hex32 n}: {hs}"
    -- the oracle's parser on the decimal and on the hex string
    if ans[nf + i]! != s!"B {hex32 n}" then
      r ← r.fail s!"{tag} glibc reading of the decimal {hex32 n}: {s} -> {ans[nf + i]!}"
    if ans[2 * nf + i]! != s!"B {hex32 n}" then
      r ← r.fail s!"{tag} glibc reading of the hex string {hex32 n}: {hs} -> {ans[2 * nf + i]!}"
    -- glibc %La of the pattern: our hex string, in every mode
    match ans[3 * nf + i]!.splitOn " " with
    | ["A", gs, gb, same] =>
      if same != "1" then r ← r.fail s!"{tag} %La depends on the rounding mode {hex32 n}: {gs}"
      if parseHexVal gs != some (value128 n) then
        r ← r.fail s!"{tag} %La value {hex32 n}: glibc {gs}, ours {hs}"
      if gs ++ "L" != hs then
        r ← r.fail s!"{tag} %La string {hex32 n}: glibc {gs}, ours {hs}"
      if gb != hex32 n then
        r ← r.fail s!"{tag} glibc reading of %La {hex32 n}: {gs} -> {gb}"
    | _ => r ← r.err s!"{tag} oracle answer {ans[3 * nf + i]!} for {hex32 n}"
  for i in [0:infs.size] do
    let n := infs[i]!
    r := { r with checks := r.checks + 1 }
    if ans[4 * nf + i]! != s!"B {hex32 n}" then
      r ← r.fail s!"{tag} glibc reading of inf {hex32 n}: {ans[4 * nf + i]!}"
  return r

/-- One encoding of every class and boundary: zeros, the subnormal and
normal ends, one, the largest finite, infinities, and NaNs (quiet and
signalling, the payload ends, the default NaNs). -/
def classCorpus : Array Nat := Id.run do
  let mut out := #[]
  for s in [false, true] do
    for (e, f) in [(0, 0), (0, 1), (0, 2), (0, 2 ^ 111), (0, 2 ^ 112 - 1), (1, 0), (1, 1),
        (16383, 0), (16383, 1), (16382, 2 ^ 112 - 1), (32766, 2 ^ 112 - 1), (32766, 0),
        (32767, 0), (32767, 1), (32767, 2 ^ 111 - 1), (32767, 2 ^ 111), (32767, 2 ^ 111 + 1),
        (32767, 2 ^ 112 - 1)] do
      out := out.push (mk128 s e f)
  return out

/-- Powers of two (normal and subnormal, every `step`-th exponent and the
ends), both signs. -/
def powersOfTwo (step : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for i in [0:112] do
    out := out.push (2 ^ i)
  for be in [1:32767] do
    if be % step == 0 || be < 4 || be > 32762 || (be > 16380 && be < 16386) then
      out := out.push (mk128 false be 0)
  return out ++ out.map (· + 2 ^ 127)

/-- The binade and subnormal edges at every `step`-th exponent: the
smallest and largest fraction, just above the bottom and below the top,
both signs. -/
def binadeEdges (step : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for be in [0:32767] do
    if be % step == 0 || be < 3 || be > 32763 then
      for f in [0, 1, 2, 2 ^ 111, 2 ^ 111 + 1, 2 ^ 112 - 2, 2 ^ 112 - 1] do
        out := out.push (mk128 false be f)
        out := out.push (mk128 true be f)
  return out

/-- Random 128-bit patterns, all classes. -/
def randomBits (seed : UInt64) (count : Nat) : Array Nat := Id.run do
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  for _ in [0:count] do
    let (x, g1) := g.next
    let (y, g2) := g1.next
    g := g2
    out := out.push (x.toNat + y.toNat * 2 ^ 64)
  return out

/-- Random subnormals and values near the binade ends and around one. -/
def structured (seed : UInt64) (count : Nat) : Array Nat := Id.run do
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  for _ in [0:count] do
    let (x, g1) := g.next
    let (y, g2) := g1.next
    let (z, g3) := g2.next
    g := g3
    let be := match y.toNat % 5 with
      | 0 => 0
      | 1 => 1
      | 2 => 32766
      | 3 => 16383 + y.toNat / 8 % 64 - 32
      | _ => y.toNat / 8 % 32767
    let wide := (x.toNat + z.toNat * 2 ^ 64) % 2 ^ 112
    let fr := match y.toNat / 7 % 3 with
      | 0 => wide
      | 1 => x.toNat % 16
      | _ => 2 ^ 112 - 1 - x.toNat % 16
    out := out.push (mk128 (y.toNat / 128 % 2 == 1) be fr)
  return out

/-- `some why` if the oracle cannot answer binary128 queries here (it
answers the probe `P q 0` with a `SKIP` line), else `none` and the name of
the entry points it uses. -/
def oracleProbe : IO (Except String String) := do
  let ans ← runOracle #["P q 0"]
  match ans[0]? with
  | some a =>
    if a.startsWith "SKIP" then return .error a
    match a.splitOn " " with
    | ["P", n] => return .ok n
    | _ => throw <| IO.userError s!"oracle answer {a} to the binary128 probe"
  | none => throw <| IO.userError "no oracle answer to the binary128 probe"

/-- The binary128 mode of `printtest`. -/
def run (full : Bool) (seed : UInt64) (pf : PrintFault) : IO Report := do
  let nRand := if full then 100000 else 2000
  let mut r : Report := { digitHist := Array.replicate 41 0 }
  r ← runBatch r "f128-classes" classCorpus pf
  r ← runBatch r "f128-pow2" (powersOfTwo (if full then 1 else 61)) pf
  r ← runBatch r "f128-edges" (binadeEdges (if full then 7 else 257)) pf
  let mut i := 0
  while i < nRand do
    let m := min 20000 (nRand - i)
    r ← runBatch r "f128-random" (randomBits (Rng.deriveSeed seed s!"f128r{i}") m) pf
    r ← runBatch r "f128-structured" (structured (Rng.deriveSeed seed s!"f128s{i}") (m / 2)) pf
    i := i + m
  return r

end HardwareFloatTest.PrintTestF128
