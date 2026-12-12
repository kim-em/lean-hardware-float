import X86Float
import X86FloatTest.Gen

/-!
# Printing tests: shortest decimal and hex printing against glibc

For each value:
* the digit count of `toShortestDec` equals that of the independent oracle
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
-/

open X86Float X86Float.Literal

namespace X86FloatTest.PrintTest

def oraclePath : System.FilePath := ".lake/literals/shortest-oracle"

def hexOf (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- Run queries through the oracle in chunks; one answer line per query. -/
def runOracle (qs : Array String) : IO (Array String) := do
  let mut out : Array String := #[]
  let chunk := 20000
  let mut i := 0
  while i < qs.size do
    let part := qs.extract i (i + chunk)
    let input := String.join (part.toList.map (· ++ "\n"))
    let r ← IO.Process.output { cmd := oraclePath.toString } (some input)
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

structure Report where
  checks : Nat := 0
  failures : Nat := 0
  digitHist : Array Nat := Array.replicate 18 0
  shown : Nat := 0

def Report.fail (r : Report) (msg : String) : IO Report := do
  if r.shown < 30 then IO.eprintln s!"FAIL {msg}"
  return { r with failures := r.failures + 1, shown := r.shown + 1 }

/-- A format under test. -/
structure Fmt where
  f : Format
  ty : Char
  width : Nat
  suffix : Bool
  /-- The library's own C-literal reader for signed constants. -/
  readC : String → Option Nat

def F64f : Fmt := ⟨Format.binary64, 'd', 64, false,
  fun s => match F64.ofSignedLiteral? s with | .ok (b, _) => some b.toNat | .error _ => none⟩
def F32f : Fmt := ⟨Format.binary32, 'f', 32, true,
  fun s => match F32.ofSignedLiteral? s with | .ok (b, _) => some b.toNat | .error _ => none⟩

def Fmt.bits (F : Fmt) (n : Nat) : Bits F.f := BitVec.ofNat F.f.width n

def isFiniteBits (F : Fmt) (n : Nat) : Bool := (F.bits n).bexp != F.f.maxBExp

/-- Check a batch of bit patterns of format `F`. -/
def runBatch (r : Report) (F : Fmt) (tag : String) (xs : Array Nat) : IO Report := do
  let mut r := r
  -- hex printing: our parser, every pattern
  for n in xs do
    let b := F.bits n
    let s := toHexString F.f b
    r := { r with checks := r.checks + 1 }
    if (parseHexOutput F.f s).map BitVec.toNat != some n then
      r ← r.fail s!"{tag} hex round trip {hexOf n}: {s}"
  let fin := xs.filter (isFiniteBits F)
  let infs := xs.filter fun n => (F.bits n).isInf
  -- oracle queries: shortest digit counts, strtod of our decimal and hex strings
  let decs := fin.map fun n => toShortestDecimal F.f (F.bits n) F.suffix
  let hexs := (fin ++ infs).map fun n => toHexString F.f (F.bits n)
  let qs := fin.map (fun n => s!"K {F.ty} {hexOf n}") ++ decs.map (s!"C {F.ty} " ++ ·) ++
    hexs.map (s!"C {F.ty} " ++ ·)
  let ans ← runOracle qs
  let nf := fin.size
  for i in [0:nf] do
    let n := fin[i]!
    let b := F.bits n
    let d := toShortestDec b
    let s := decs[i]!
    let k := numDigits 10 d.m
    r := { r with checks := r.checks + 4,
                  digitHist := r.digitHist.modify (min k 17) (· + 1) }
    -- digit count
    match ans[i]!.splitOn " " with
    | ["K", ks, near, rt] =>
      if ks.toNat? != some k then
        r ← r.fail s!"{tag} digits {hexOf n}: ours {s} ({k}), oracle {ks} ({near})"
      else if rt == "1" then
        match parseE near with
        | some (m, e) =>
          if (d.m, d.e) != (m, e) && d.m != 0 then
            r ← r.fail s!"{tag} not the nearest {hexOf n}: ours {s}, glibc {near}"
        | none => r ← r.fail s!"{tag} bad oracle string {near}"
    | _ => r ← r.fail s!"{tag} oracle answer {ans[i]!} for {hexOf n}"
    -- our own parser
    if F.readC s != some n then
      r ← r.fail s!"{tag} library reader {hexOf n}: {s} -> {F.readC s}"
    -- our own parser, on the hex string (with the `f` suffix for binary32)
    let hs := toHexString F.f b F.suffix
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

/-- Worst time (ns) of `toShortestDec` over the values, best of `reps`. -/
def worstTime (F : Fmt) (xs : Array Nat) (reps : Nat) : IO (Nat × Nat) := do
  let mut worst := 0
  let mut arg := 0
  for n in xs do
    let mut best := 1000000000000
    for _ in [0:reps] do
      let t0 ← IO.monoNanosNow
      let d := toShortestDec (F.bits n)
      if d.m == 12345678901234567890 then IO.println ""
      let t1 ← IO.monoNanosNow
      best := min best (t1 - t0)
    if best > worst then
      worst := best; arg := n
  return (worst, arg)

end X86FloatTest.PrintTest
