/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.PrintTest
import HardwareFloatTest.X87Hw

open IEEEFloat

/-!
# Printing tests, x87 `long double`

`printtest --x87`: `X87.Ext.toHexString` and `X87.Ext.toShortestDecimal` on 80-bit
encodings of every class against glibc (`tests/literals/shortest_oracle.c`,
queries with type `l`).  The harness reads each pattern itself (sign,
exponent, integer bit `J`, fraction), and computes its class, its exact
value `(J·2^63 + f) · 2^(max(e,1) - 16446)` and the canonical encoding a
parser must return (the pattern itself, or for a pseudo-denormal the
normal with exponent 1 and the same sign and fraction).  For each pattern:

* the hex string reads back through `X87.Ext.parseHexOutput` as the canonical
  encoding; an unsupported encoding (`J = 0` with a nonzero exponent) prints
  exactly as `[-]x87:0x` and its 20 hex digits, from `X87.Ext.toHexString`
  and from `X87.Ext.toShortestDecimal` with and without the suffix;
* for a finite value (canonical finite or pseudo-denormal):
  * the digit count of the `L`-suffixed shortest decimal equals the
    oracle's (`printf("%.*Le")` in FE_DOWNWARD, FE_TOWARDZERO, FE_UPWARD
    and FE_TONEAREST, read back with `strtold`), and when glibc's nearest
    decimal reads back, the value is the same.  glibc's `%Le` reads a
    pseudo-denormal as a denormal, so the oracle is given the canonical
    encoding;
  * the decimal and the `L`-suffixed hex string read back as the
    canonical encoding through `X87.Ext.ofSignedLiteral?` and through `strtold`;
  * the exact value of the hex string, read by the harness, is the
    pattern's value, and so is that of glibc's `printf("%La")` of the raw
    pattern (read by the same reader; glibc prints `0x8.…p` forms), which is
    the same string in all four rounding modes and reads back with
    `strtold` as the canonical encoding;
* infinities read back through `strtold`.

Fault injection (`--fault`): `ulp`, `nan`, `zerosign` and `jbit` print a
wrong pattern (the next pattern for finite nonzero values, another NaN
payload, the other zero, `J` as the exponent implies); `digits` appends
digits to the decimal string that still read back to the same bits.
-/

namespace HardwareFloatTest.PrintTestX87

open X86Float HardwareFloatTest.PrintTest HardwareFloatTest.X87Hw

/-- The harness's own classification of an 80-bit pattern. -/
inductive Cls where
  | finite | pseudoDenormal | inf | nan | unsupported
deriving DecidableEq, Repr

def cls80 (n : Nat) : Cls :=
  let e := exp80 n
  if e == 0 then (if jbit80 n then .pseudoDenormal else .finite)
  else if !jbit80 n then .unsupported
  else if e == 32767 then (if frac80 n == 0 then .inf else .nan)
  else .finite

def isFin (n : Nat) : Bool := cls80 n == .finite || cls80 n == .pseudoDenormal

def sign80 (n : Nat) : Bool := bit n 79

/-- The canonical encoding a parser returns for the value of `n`. -/
def canon80 (n : Nat) : Nat :=
  if cls80 n == .pseudoDenormal then mk80 (sign80 n) 1 true (frac80 n) else n

/-- A dyadic value `(-1)^neg · m · 2^e`, with `m` odd or zero (then `e = 0`). -/
def norm2 (neg : Bool) (m : Nat) (e : Int) : Bool × Nat × Int := Id.run do
  if m == 0 then return (neg, 0, 0)
  let mut m := m
  let mut e := e
  while m % 2 == 0 do
    m := m / 2; e := e + 1
  return (neg, m, e)

/-- The exact value of a finite (or pseudo-denormal) pattern. -/
def value80 (n : Nat) : Bool × Nat × Int :=
  norm2 (sign80 n) ((if jbit80 n then 2 ^ 63 else 0) + frac80 n) ((max (exp80 n) 1 : Nat) - 16446)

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

/-- 20 lower-case hex digits. -/
def hex20 (n : Nat) : String :=
  let s := hexOf n
  String.ofList (List.replicate (20 - s.length) '0') ++ s

/-- The raw form of an unsupported pattern, by the harness. -/
def rawForm (n : Nat) : String := s!"{if sign80 n then "-" else ""}x87:0x{hex20 n}"

/-- The pattern the printers are given (the fault applied to `n`). -/
def printed (pf : PrintFault) (n : Nat) : Nat :=
  if pf.jbit then canonJ n else
  match pf.kind with
  | .ulp => if isFin n && n % 2 ^ 79 != 0 && !(exp80 n == 0 && frac80 n == 0 && !jbit80 n) then
      (n + 1) % 2 ^ 80 else n
  | .nanPayload =>
    if cls80 n == .nan then
      if cls80 (n ^^^ 1) == .nan then n ^^^ 1 else n ^^^ 2
    else n
  | .zeroSign => if cls80 n == .finite && n % 2 ^ 79 == 0 then n ^^^ 2 ^ 79 else n
  | _ => n

/-- The x87 value with the 80-bit encoding `n`. -/
def ext80 (n : Nat) : X87.Ext := X87.Ext.ofBits (BitVec.ofNat 80 n)

/-- The library's reader: the encoding `X87.Ext.ofSignedLiteral?` reads `s` as. -/
def readC (s : String) : Option Nat :=
  match X87.Ext.ofSignedLiteral? s with
  | .ok (b, _) => some b.toBits.toNat
  | .error _ => none

/-- The decimal string under test.  The `digits` fault appends digits to a
nonzero value, and only when the longer string still reads back to the same
bits; zeros are left alone. -/
def decString (pf : PrintFault) (n : Nat) : String :=
  let s := (ext80 (printed pf n)).toShortestDecimal true
  if !pf.digits then s else
  match parseOutput s 'L' with
  | some d =>
    if d.m == 0 then s else
    let j := 25 - min 21 (toString d.m).length
    let t := renderOut d.neg (d.m * 10 ^ j + 1) (d.e - j) d.suffix "L"
    if readC t == readC s then t else s
  | none => s

/-- Check a batch of 80-bit patterns. -/
def runBatch (r : Report) (tag : String) (xs : Array Nat) (pf : PrintFault := {}) : IO Report := do
  let mut r := r
  for n in xs do
    let s := (ext80 (printed pf n)).toHexString
    r := { r with checks := r.checks + 1 }
    if (X87.Ext.parseHexOutput s).map (·.toBits.toNat) != some (canon80 n) then
      r ← r.fail s!"{tag} x87 hex round trip {hex20 n}: {s}"
    if cls80 n == .unsupported then
      r := { r with checks := r.checks + 1 }
      if s != rawForm n then
        r ← r.fail s!"{tag} x87 raw form {hex20 n}: {s}, want {rawForm n}"
      for sfx in [false, true] do
        r := { r with checks := r.checks + 1 }
        let d := (ext80 (printed pf n)).toShortestDecimal sfx
        if d != rawForm n then
          r ← r.fail s!"{tag} x87 decimal raw form {hex20 n}: {d}, want {rawForm n}"
  let fin := xs.filter isFin
  let infs := xs.filter (cls80 · == .inf)
  let decs := fin.map (decString pf)
  let hexsL := fin.map fun n => (ext80 (printed pf n)).toHexString true
  let qs := fin.map (fun n => s!"K l {hex20 (canon80 n % 2 ^ 79)}") ++ decs.map (s!"C l " ++ ·) ++
    hexsL.map (s!"C l " ++ ·) ++ fin.map (fun n => s!"A l {hex20 n}") ++
    infs.map fun n => s!"C l {(ext80 (printed pf n)).toHexString}"
  let ans ← runOracle qs
  let nf := fin.size
  for i in [0:nf] do
    let n := fin[i]!
    let c := canon80 n
    let s := decs[i]!
    r := { r with checks := r.checks + 8 }
    match parseOutput s 'L' with
    | none => r ← r.fail s!"{tag} malformed decimal output {hex20 n}: {s}"
    | some d =>
      let k := d.digits
      r := { r with digitHist := r.digitHist.modify (min k 21) (· + 1) }
      if !d.suffix then
        r ← r.fail s!"{tag} suffix {hex20 n}: {s}"
      match ans[i]!.splitOn " " with
      | ["K", ks, near, rt] =>
        if ks.toNat? != some k then
          r ← r.fail s!"{tag} digits {hex20 n}: ours {s} ({k}), oracle {ks} ({near})"
        else if rt == "1" then
          match parseE near with
          | some (m, e) =>
            if (d.m, d.e) != (m, e) && d.m != 0 then
              r ← r.fail s!"{tag} not the nearest {hex20 n}: ours {s}, glibc {near}"
          | none => r ← r.err s!"{tag} bad oracle string {near}"
      | _ => r ← r.err s!"{tag} oracle answer {ans[i]!} for {hex20 n}"
    -- our own parser, on the decimal and the hex string
    if readC s != some c then
      r ← r.fail s!"{tag} library reader {hex20 n}: {s} -> {(readC s).map hex20}"
    let hs := hexsL[i]!
    if readC hs != some c then
      r ← r.fail s!"{tag} library reader hex {hex20 n}: {hs} -> {(readC hs).map hex20}"
    -- the exact value of our hex string
    if parseHexVal hs != some (value80 n) then
      r ← r.fail s!"{tag} hex value {hex20 n}: {hs}"
    -- strtold of the decimal and of the hex string
    if ans[nf + i]! != s!"B {hex20 c}" then
      r ← r.fail s!"{tag} strtold decimal {hex20 n}: {s} -> {ans[nf + i]!}"
    if ans[2 * nf + i]! != s!"B {hex20 c}" then
      r ← r.fail s!"{tag} strtold hex {hex20 n}: {hs} -> {ans[2 * nf + i]!}"
    -- glibc %La of the pattern: the same exact value, in every mode
    match ans[3 * nf + i]!.splitOn " " with
    | ["A", gs, gb, same] =>
      if same != "1" then r ← r.fail s!"{tag} %La depends on the rounding mode {hex20 n}: {gs}"
      if parseHexVal gs != some (value80 n) then
        r ← r.fail s!"{tag} %La value {hex20 n}: glibc {gs}, ours {hs}"
      if gb != hex20 c then
        r ← r.fail s!"{tag} strtold of %La {hex20 n}: {gs} -> {gb}"
    | _ => r ← r.err s!"{tag} oracle answer {ans[3 * nf + i]!} for {hex20 n}"
  for i in [0:infs.size] do
    let n := infs[i]!
    r := { r with checks := r.checks + 1 }
    if ans[4 * nf + i]! != s!"B {hex20 n}" then
      r ← r.fail s!"{tag} strtold inf {hex20 n}: {ans[4 * nf + i]!}"
  return r

/-- Powers of two (normal and denormal, every `step`-th exponent and the
ends), pseudo-denormal powers, both signs. -/
def powersOfTwo (step : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for i in [0:63] do
    out := out.push (2 ^ i)
    out := out.push (2 ^ 63 + 2 ^ i)
  out := out.push (2 ^ 63)
  for be in [1:32767] do
    if be % step == 0 || be < 4 || be > 32762 || (be > 16380 && be < 16386) then
      out := out.push (mk80 false be true 0)
  return out ++ out.map (· + 2 ^ 79)

/-- The binade and subnormal edges at every `step`-th exponent: the
smallest and largest fraction, just above the bottom and below the top,
both signs, canonical and with `J` flipped. -/
def binadeEdges (step : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for be in [0:32767] do
    if be % step == 0 || be < 3 || be > 32763 then
      let j := be != 0
      for f in [0, 1, 2, 2 ^ 62, 2 ^ 62 + 1, 2 ^ 63 - 2, 2 ^ 63 - 1] do
        out := out.push (mk80 false be j f)
        out := out.push (mk80 true be j f)
        out := out.push (mk80 false be (!j) f)
  return out

/-- Random 80-bit patterns: all classes (`raw`), or with the integer bit
the exponent implies (canonical). -/
def randomBits (seed : UInt64) (count : Nat) (raw : Bool) : Array Nat := Id.run do
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  for _ in [0:count] do
    let (x, g1) := g.next
    let (y, g2) := g1.next
    g := g2
    let n := x.toNat + (y.toNat % 2 ^ 16) * 2 ^ 64
    out := out.push (if raw then n else canonJ n)
  return out

/-- Random subnormals, pseudo-denormals and values near the binade ends. -/
def structured (seed : UInt64) (count : Nat) : Array Nat := Id.run do
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  for _ in [0:count] do
    let (x, g1) := g.next
    let (y, g2) := g1.next
    g := g2
    let be := match y.toNat % 5 with
      | 0 => 0
      | 1 => 1
      | 2 => 32766
      | 3 => 16383
      | _ => y.toNat / 8 % 32767
    let fr := match y.toNat / 7 % 3 with
      | 0 => x.toNat % 2 ^ 63
      | 1 => x.toNat % 16
      | _ => 2 ^ 63 - 1 - x.toNat % 16
    let j := if be == 0 then y.toNat / 64 % 4 == 0 else true
    out := out.push (mk80 (y.toNat / 128 % 2 == 1) be j fr)
  return out

/-- `some why` if the oracle cannot answer x87 queries here (`long double`
is not the x87 format): it answers the probe `P l 0` with a `SKIP` line. -/
def oracleSkip? : IO (Option String) := do
  let ans ← runOracle #["P l 0"]
  match ans[0]? with
  | some "P ok" => return none
  | some a => if a.startsWith "SKIP" then return some a else
      throw <| IO.userError s!"oracle answer {a} to the x87 probe"
  | none => throw <| IO.userError "no oracle answer to the x87 probe"

/-- The x87 mode of `printtest`. -/
def run (full : Bool) (seed : UInt64) (pf : PrintFault) : IO Report := do
  let nRand := if full then 100000 else 2000
  let mut r : Report := { digitHist := Array.replicate 22 0 }
  r ← runBatch r "x87-classes" classCorpus80.toArray pf
  r ← runBatch r "x87-pow2" (powersOfTwo (if full then 1 else 61)) pf
  r ← runBatch r "x87-edges" (binadeEdges (if full then 7 else 257)) pf
  let mut i := 0
  while i < nRand do
    let m := min 20000 (nRand - i)
    r ← runBatch r "x87-random" (randomBits (Rng.deriveSeed seed s!"x87r{i}") m true) pf
    r ← runBatch r "x87-random-canonical" (randomBits (Rng.deriveSeed seed s!"x87c{i}") m false) pf
    r ← runBatch r "x87-structured" (structured (Rng.deriveSeed seed s!"x87s{i}") (m / 2)) pf
    i := i + m
  return r

end HardwareFloatTest.PrintTestX87
