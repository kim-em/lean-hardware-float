import X86Float
import HardwareFloatTest.Gen
import HardwareFloatTest.Fault
import HardwareFloatTest.Process

open IEEEFloat

/-!
# Printing tests: shortest decimal and hex printing against glibc

For each value, with the digit count and the decimal value read from the
emitted string itself (by `parseOutput`, the harness's own reader, not the
library's), so that a rendering that emits extra digits fails:
* the digit count of `toShortestDecimal`'s string equals that of the independent oracle
  `tests/literals/shortest_oracle.c` (the first `k` for which one of the
  `k`-digit decimals just below / nearest / just above `|x|`, printed by
  glibc `printf("%.*e")` in FE_DOWNWARD / FE_TONEAREST / FE_UPWARD, reads
  back through strtod/strtof);
* when glibc's nearest `k`-digit decimal reads back, the output has the
  same value (both are the closest `k`-digit decimal);
* the string reads back to the same bits through the library's own C
  literal parser (`F64/F32.ofSignedLiteral?`) and through glibc
  strtod/strtof;
* the hex string reads back through `parseHexOutput` for every bit pattern,
  through glibc strtod/strtof for finite values and infinities, and (with
  the `f` suffix for binary32) through `F64/F32.ofSignedLiteral?` for
  finite values.

Fault injection (`--fault`): `ulp`, `nan` and `zerosign` print a wrong bit
pattern (`FaultKind.applyBits`: the next pattern for finite nonzero values,
another NaN payload, the other zero) in both printers; `digits` appends
digits to the decimal string (`d·10^j + 1` at 20 digits, which still reads
back to the same bits), which only the digit-count check detects.
-/

open X86Float IEEEFloat.Literal

namespace HardwareFloatTest.PrintTest

def oraclePath : System.FilePath := "tests/.lake/literals/shortest-oracle"

def hexOf (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- Run queries through the oracle in chunks; one answer line per query. -/
def runOracle (qs : Array String) : IO (Array String) := do
  let mut out : Array String := #[]
  let chunk := 20000
  let mut i := 0
  while i < qs.size do
    let part := qs.extract i (i + chunk)
    let input := String.join (part.toList.map (· ++ "\n"))
    let r ← HardwareFloatTest.outputWithInput oraclePath.toString input
    if r.exitCode != 0 then
      throw <| IO.userError s!"oracle exited with {r.exitCode}: {r.stderr}"
    let lines := (r.stdout.splitOn "\n").filter (· ≠ "")
    if lines.length != part.size then
      throw <| IO.userError s!"oracle returned {lines.length} lines for {part.size} queries"
    out := out ++ lines.toArray
    i := i + chunk
  return out

/-- The value `m · 10^e` (with trailing zeros of `m` removed) of a glibc
`%e` string `d.ddde±x`. -/
def parseE (s : String) : Option (Nat × Int) := do
  let s := if s.startsWith "-" then (s.drop 1).toString else s
  match s.splitOn "e" with
  | [mant, ex] =>
    let (ip, fp) := match mant.splitOn "." with
      | [a, b] => (a, b)
      | _ => (mant, "")
    let m ← (ip ++ fp).toNat?
    let ex ← if ex.startsWith "+" then (ex.drop 1).toString.toInt? else ex.toInt?
    let mut m := m
    let mut e : Int := ex - fp.length
    while m != 0 && m % 10 == 0 do
      m := m / 10; e := e + 1
    if m == 0 then e := 0
    return (m, e)
  | _ => none

/-- A decimal string `[-]D[.DDD]e[-]X[f]` (or `…L` for x87) as read by the
harness: sign, significand `m` with trailing zeros removed, exponent `e`
(value `m · 10^e`), whether it has the suffix, and the number of
significant digits of the string (leading and trailing zeros not counted;
1 for zero). -/
structure OutDec where
  neg : Bool
  m : Nat
  e : Int
  suffix : Bool
  digits : Nat

/-- Read a decimal string emitted by the library (independently of the
library's `parseDecimalOutput`), with the suffix `sc` (`f`, or `L` for
x87). -/
def parseOutput (s : String) (sc : Char := 'f') : Option OutDec := do
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let (suffix, cs) := if cs.getLast? == some sc then (true, cs.dropLast) else (false, cs)
  let isD := fun (c : Char) => '0' ≤ c && c ≤ '9'
  let ip := cs.takeWhile isD
  let cs := cs.drop ip.length
  let (fp, cs) := match cs with
    | '.' :: r => let fp := r.takeWhile isD; (fp, r.drop fp.length)
    | r => ([], r)
  if ip.isEmpty then none
  let ex ← match cs with
    | 'e' :: '-' :: r => if !r.isEmpty && r.all isD then some (-(String.ofList r).toNat! : Int) else none
    | 'e' :: r => if !r.isEmpty && r.all isD then some ((String.ofList r).toNat! : Int) else none
    | _ => none
  let ds := ip ++ fp
  let sig := (ds.dropWhile (· == '0')).reverse.dropWhile (· == '0')
  let m0 := (String.ofList ds).toNat!
  let mut m := m0
  let mut e : Int := ex - fp.length
  while m != 0 && m % 10 == 0 do
    m := m / 10; e := e + 1
  if m == 0 then e := 0
  return ⟨neg, m, e, suffix, max 1 sig.length⟩

/-- Render `(-1)^neg · m · 10^e` as `[-]D[.DDD]e[-]X[f]` (for the `digits` fault;
the suffix `sc` is `f`, or `L` for x87). -/
def renderOut (neg : Bool) (m : Nat) (e : Int) (suffix : Bool) (sc : String := "f") : String :=
  let ds := (toString m).toList
  let x := e + (ds.length - 1 : Nat)
  let body := match ds with
    | d0 :: rest@(_ :: _) => String.ofList (d0 :: '.' :: rest)
    | _ => String.ofList ds
  s!"{if neg then "-" else ""}{body}e{x}{if suffix then sc else ""}"

/-- A fault variant of the printers: a wrong bit pattern printed (`kind`),
extra digits (`digits`), or, for x87 only, the pattern printed with the
integer bit the exponent implies (`jbit`: a pseudo-denormal as a denormal,
an unsupported encoding as a canonical one). -/
structure PrintFault where
  kind : FaultKind := .none
  digits : Bool := false
  jbit : Bool := false

def PrintFault.name (f : PrintFault) : String :=
  if f.digits then "digits" else if f.jbit then "jbit" else f.kind.name

def PrintFault.ofString? (s : String) : Option PrintFault :=
  if s == "digits" then some { digits := true }
  else if s == "jbit" then some { jbit := true }
  else (FaultKind.ofString? s).map ({ kind := · })

structure Report where
  checks : Nat := 0
  failures : Nat := 0
  /-- Malformed oracle answers (infrastructure errors, not mismatches). -/
  errors : Nat := 0
  digitHist : Array Nat := Array.replicate 18 0
  shown : Nat := 0

def Report.fail (r : Report) (msg : String) : IO Report := do
  if r.shown < 30 then IO.eprintln s!"FAIL {msg}"
  return { r with failures := r.failures + 1, shown := r.shown + 1 }

def Report.err (r : Report) (msg : String) : IO Report := do
  if r.shown < 30 then IO.eprintln s!"ORACLE ERROR {msg}"
  return { r with errors := r.errors + 1, shown := r.shown + 1 }

/-- A format under test. -/
structure Fmt where
  f : Format
  ty : Char
  width : Nat
  suffix : Bool
  /-- The library's own C-literal reader for signed constants. -/
  readC : String → Option Nat

def F64f : Fmt := ⟨Format.binary64, 'd', 64, false,
  fun s => match F64.ofSignedLiteral? s with | .ok (b, _) => some b.toBits.toNat | .error _ => none⟩
def F32f : Fmt := ⟨Format.binary32, 'f', 32, true,
  fun s => match F32.ofSignedLiteral? s with | .ok (b, _) => some b.toBits.toNat | .error _ => none⟩

def Fmt.bits (F : Fmt) (n : Nat) : Bits F.f := BitVec.ofNat F.f.width n

def isFiniteBits (F : Fmt) (n : Nat) : Bool := (F.bits n).bexp != F.f.maxBExp

/-- The pattern the printers are given (the fault applied to `n`). -/
def Fmt.printed (F : Fmt) (pf : PrintFault) (n : Nat) : Bits F.f :=
  F.bits (pf.kind.applyBits (if F.width = 64 then .f64 else .f32) n 0).1

/-- The decimal string under test. -/
def Fmt.decString (F : Fmt) (pf : PrintFault) (n : Nat) : String :=
  let s := toShortestDecimal F.f (F.printed pf n) F.suffix
  if !pf.digits then s else
  match parseOutput s with
  | some d =>
    let j := 20 - min 17 (toString d.m).length
    renderOut d.neg (d.m * 10 ^ j + 1) (d.e - j) d.suffix
  | none => s

/-- Check a batch of bit patterns of format `F`. -/
def runBatch (r : Report) (F : Fmt) (tag : String) (xs : Array Nat) (pf : PrintFault := {}) :
    IO Report := do
  let mut r := r
  -- hex printing: our parser, every pattern
  for n in xs do
    let s := toHexString F.f (F.printed pf n)
    r := { r with checks := r.checks + 1 }
    if (parseHexOutput F.f s).map BitVec.toNat != some n then
      r ← r.fail s!"{tag} hex round trip {hexOf n}: {s}"
  let fin := xs.filter (isFiniteBits F)
  let infs := xs.filter fun n => (F.bits n).isInf
  -- oracle queries: shortest digit counts, strtod of our decimal and hex strings
  let decs := fin.map (F.decString pf)
  let hexs := (fin ++ infs).map fun n => toHexString F.f (F.printed pf n)
  let qs := fin.map (fun n => s!"K {F.ty} {hexOf n}") ++ decs.map (s!"C {F.ty} " ++ ·) ++
    hexs.map (s!"C {F.ty} " ++ ·)
  let ans ← runOracle qs
  let nf := fin.size
  for i in [0:nf] do
    let n := fin[i]!
    let s := decs[i]!
    r := { r with checks := r.checks + 4 }
    -- digit count and value, read from the emitted string
    match parseOutput s with
    | none => r ← r.fail s!"{tag} malformed decimal output {hexOf n}: {s}"
    | some d =>
      let k := d.digits
      r := { r with digitHist := r.digitHist.modify (min k 17) (· + 1) }
      if d.suffix != F.suffix then
        r ← r.fail s!"{tag} suffix {hexOf n}: {s}"
      match ans[i]!.splitOn " " with
      | ["K", ks, near, rt] =>
        if ks.toNat? != some k then
          r ← r.fail s!"{tag} digits {hexOf n}: ours {s} ({k}), oracle {ks} ({near})"
        else if rt == "1" then
          match parseE near with
          | some (m, e) =>
            if (d.m, d.e) != (m, e) && d.m != 0 then
              r ← r.fail s!"{tag} not the nearest {hexOf n}: ours {s}, glibc {near}"
          | none => r ← r.err s!"{tag} bad oracle string {near}"
      | _ => r ← r.err s!"{tag} oracle answer {ans[i]!} for {hexOf n}"
    -- our own parser
    if F.readC s != some n then
      r ← r.fail s!"{tag} library reader {hexOf n}: {s} -> {F.readC s}"
    -- our own parser, on the hex string (with the `f` suffix for binary32)
    let hs := toHexString F.f (F.printed pf n) F.suffix
    r := { r with checks := r.checks + 1 }
    if F.readC hs != some n then
      r ← r.fail s!"{tag} library reader hex {hexOf n}: {hs} -> {F.readC hs}"
    -- glibc strtod/strtof of the decimal
    if ans[nf + i]! != s!"B {hexOf n}" then
      r ← r.fail s!"{tag} strtod decimal {hexOf n}: {s} -> {ans[nf + i]!}"
  -- glibc strtod/strtof of the hex strings
  let hx := fin ++ infs
  for i in [0:hx.size] do
    let n := hx[i]!
    r := { r with checks := r.checks + 1 }
    if ans[2 * nf + i]! != s!"B {hexOf n}" then
      r ← r.fail s!"{tag} strtod hex {hexOf n}: {hexs[i]!} -> {ans[2 * nf + i]!}"
  return r

/-- Every power of two of the format (normal and subnormal), both signs. -/
def powersOfTwo (F : Fmt) : Array Nat := Id.run do
  let fb := F.f.fracBits
  let mut out := #[]
  for i in [0:fb] do out := out.push (2 ^ i)
  for be in [1:F.f.maxBExp] do out := out.push (be * 2 ^ fb)
  return out ++ out.map (· + 2 ^ (F.width - 1))

def randomBits (F : Fmt) (seed : UInt64) (count : Nat) : Array Nat := Id.run do
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  for _ in [0:count] do
    let (x, g') := g.next
    g := g'
    out := out.push (x.toNat % 2 ^ F.width)
  return out

/-- Random subnormals and values near the binade ends. -/
def structured (F : Fmt) (seed : UInt64) (count : Nat) : Array Nat := Id.run do
  let fb := F.f.fracBits
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  for _ in [0:count] do
    let (x, g1) := g.next
    let (y, g2) := g1.next
    g := g2
    let be := match y.toNat % 4 with
      | 0 => 0
      | 1 => 1
      | 2 => F.f.maxBExp - 1
      | _ => y.toNat / 4 % F.f.maxBExp
    let fr := match y.toNat / 7 % 3 with
      | 0 => x.toNat % 2 ^ fb
      | 1 => x.toNat % 16
      | _ => 2 ^ fb - 1 - x.toNat % 16
    out := out.push (be * 2 ^ fb + fr)
  return out

end HardwareFloatTest.PrintTest
