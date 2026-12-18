/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.LitTest
import AArch64Float.F128

open IEEEFloat

/-!
# binary128 `long double` literals against `strtold` / `strtof128`

Support code for `lake -d tests exe littest f128` (`HardwareFloatTest.LitTestMain`): the
entry points `F128.ofCLiteralWith?`, `F128.ofCLiteral?` and
`F128.ofSignedLiteral?` against glibc at binary128 (the oracle
`tests/literals/strtof128_oracle.c`, built to
`tests/.lake/literals/strtof128-oracle`), in the four rounding modes.  The oracle
calls `strtold` where `long double` is binary128 (AArch64) and `strtof128`
on `_Float128` elsewhere (x86-64); it names the entry point it uses.

* An `l`/`L` constant must convert, and its 128-bit pattern and the flags
  IE, ZE, OE, UE and PE must equal the oracle's on the text without the
  suffix.  One difference is allowed, and only with `strtof128`: glibc on
  x86-64 detects tininess after rounding, binary128 on AArch64 before
  (`f128Policy`), so for an inexact result of magnitude exactly 2^-16382
  rounded from a value below it our UE may be set where `strtof128`'s is
  not.  The input's magnitude is checked from its exact rational value
  (`tininessAfterOnly`, with known answers in `exemptionCases`).  These
  cases are counted and reported (`tininess-after`), and must be the only
  flag differences.  With `strtold` (AArch64) nothing is allowed.
* A constant without the suffix must give `ParseError.wrongType
  .longDouble .double`, an `f`/`F` constant `wrongType .longDouble .float`,
  and anything else a syntax error.  The class comes from the independent
  recogniser `LitTest.indep`.
* On every `l`/`L` constant the `double` and `float` entry points give
  `ParseError.longDouble` (`ofCLiteral`) or `wrongType` (`F64.ofCLiteral?`,
  `F32.ofCLiteral?`).
* `F128.ofSignedLiteral?` with a leading sign, against the oracle on the
  signed text in nearest-even.
* The specification against the public entry point: `roundBitsWith
  .beforeRounding Format.binary128` on the exact rational against
  `F128.ofCLiteralWith?` in all six modes (`nearestAway` and `odd` too,
  which the oracle does not have).

The format is described test-side as a bit layout (`LitTest.Fmt` with 15
exponent bits and `p = 113`).
-/

open X86Float HardwareFloatTest HardwareFloatTest.LitTest

namespace HardwareFloatTest.LitTestF128

/-! ## The binary128 layout -/

/-- binary128 as a bit layout: 15 exponent bits, `p = 113`. -/
def F128f : Fmt := ⟨15, 113, 'q'⟩

/-- A random positive finite pattern index, biased towards the edges and
towards exponents near zero. -/
def randPattern128 : Gen Nat := do
  match ← rand 10 with
  | 0 => randBits 112                                   -- subnormal
  | 1 => return 2 ^ 112 + (← rand 4) - 2                -- around the smallest normal
  | 2 => return F128f.maxFinite - (← rand 4)            -- near overflow
  | 3 => rand 8                                         -- tiny subnormals
  | 4 | 5 =>                                            -- binary exponents in [-120, 120]
    let e := 16383 - 120 + (← rand 241)
    return e * 2 ^ 112 + (← randBits 112)
  | _ => return (← randBits 127) % (F128f.maxFinite + 1)

/-! ## The oracle -/

def oraclePath : System.FilePath := "tests/.lake/literals/strtof128-oracle"

/-- The oracle's exit status where neither binary128 entry point exists. -/
def noQuadStatus : UInt32 := 5

/-- The oracle's entry point (`strtold` or `strtof128`), from its first
line, or `none` if it cannot run here (its `SKIP` line). -/
def oracleName : IO (Except String String) := do
  let r ← HardwareFloatTest.outputWithInput oraclePath.toString ""
  if r.exitCode == noQuadStatus then
    return .error r.stdout.trimAscii.toString
  if r.exitCode != 0 then
    throw <| IO.userError s!"binary128 oracle exited with {r.exitCode}: {r.stderr}"
  match r.stdout.trimAscii.toString.splitOn " " with
  | ["I", n] => return .ok n
  | _ => throw <| IO.userError s!"binary128 oracle: bad first line {r.stdout}"

/-- Run `(mode, text)` queries through the oracle, in chunks (the first
line of each run names the entry point and is dropped). -/
def runOracle (qs : Array (Char × String)) : IO (Array Answer) := do
  let mut out : Array Answer := #[]
  let chunk := 20000
  let mut i := 0
  while i < qs.size do
    let part := qs.extract i (i + chunk)
    let input := String.join (part.toList.map fun (m, s) => s!"{m} {s}\n")
    let r ← HardwareFloatTest.outputWithInput oraclePath.toString input
    if r.exitCode != 0 then
      throw <| IO.userError s!"binary128 oracle exited with {r.exitCode}: {r.stderr}"
    let lines := ((r.stdout.splitOn "\n").filter (· ≠ "")).drop 1
    if lines.length != part.size then
      throw <| IO.userError s!"binary128 oracle returned {lines.length} lines for {part.size} queries"
    for l in lines do
      match parseAnswer l with
      | some a => out := out.push a
      | none => throw <| IO.userError s!"bad binary128 oracle line: {l}"
    i := i + chunk
  return out

/-! ## Faults on 128-bit results -/

/-- The fault variants that apply to a parsed constant (`ulp`, `flag`,
`zerosign`; a constant has no operands to swap and is never a NaN), on a
128-bit pattern and its flags (MXCSR bit order). -/
def fault128 (k : FaultKind) (bits fl : Nat) : Nat × Nat :=
  let e := bits / 2 ^ 112 % 2 ^ 15
  let sig := bits % 2 ^ 112
  let zero := e == 0 && sig == 0
  match k with
  | .ulp => if e != 0x7FFF && !zero then (bits + 1, fl) else (bits, fl)
  | .flag => (bits, fl ^^^ 0x20)
  | .zeroSign => if zero then (bits ^^^ 2 ^ 127, fl) else (bits, fl)
  | _ => (bits, fl)

/-! ## The comparison pipeline -/

/-- Flags compared against `strtold`: IE, ZE, OE, UE, PE (the oracle does
not report DE, and a literal never raises it). -/
def comparedFlags : Nat := 0x01 ||| 0x04 ||| 0x08 ||| 0x10 ||| 0x20

def flagNames : Array (Nat × String) :=
  #[(0x01, "invalid"), (0x04, "divByZero"), (0x08, "overflow"), (0x10, "underflow"),
    (0x20, "inexact")]

/-- A fresh report with one disagreement counter per compared flag. -/
def newReport : Report := { flagDiff := #[0, 0, 0, 0, 0] }

/-- An accepted input waiting for the oracle: the input, the mode, the
oracle text, and our (possibly faulted) result. -/
structure Pending where
  tag : String
  s : String
  mode : Char
  query : String
  bits : Nat
  flags : Nat

def strip (s : String) : String := String.ofList s.toList.dropLast

/-- Whether the exact value of the signed or unsigned constant `s` is below
the smallest normal 2^-16382 in magnitude, from its exact rational value
(`false` if `s` does not parse).  Called only for a result of magnitude
2^-16382, so the value is near the boundary and its rational is small. -/
def exactTinyBefore (s : String) : Bool :=
  match IEEEFloat.parseSigned s with
  | .ok (_, l) => IEEEFloat.isTinyBefore Format.binary128 l.value
  | .error _ => false

/-- The one allowed flag difference with an oracle that detects tininess
after rounding (`after`): our UE set and the oracle's clear, everything
else equal, for an inexact result of magnitude exactly 2^-16382 whose exact
input `s` is below 2^-16382 in magnitude (tiny before rounding, not after).
An exact 2^-16382, or a value above it that rounds down to it, is not
tiny before rounding either, so a UE there is never exempt. -/
def tininessAfterOnly (after : Bool) (s : String) (bits ours theirs : Nat) : Bool :=
  after && bits % 2 ^ 127 == 2 ^ 112 && ours &&& 0x20 != 0 && ours &&& 0x10 != 0 &&
    theirs &&& 0x10 == 0 && (ours ^^^ theirs) &&& comparedFlags == 0x10 && exactTinyBefore s

/-- Known answers for the exemption: `(input, our flags, oracle flags,
exempt)`, each with result 2^-16382 (bits `2^112`) and the oracle detecting
tininess after rounding.  Only a value below 2^-16382 rounded up to it is
exempt; an exact 2^-16382 and values above it rounded down to it are not,
even with a spurious UE and PE. -/
def exemptionCases : Array (String × Nat × Nat × Bool) := #[
  ("0x1.ffffffffffffffffffffffffffff8p-16383", 0x30, 0x20, true),
  ("-0x1.ffffffffffffffffffffffffffff8p-16383", 0x30, 0x20, true),
  ("0x1p-16382", 0x30, 0x20, false),
  ("0x1p-16382", 0x10, 0x00, false),
  ("0x1.00000000000000000000000000001p-16382", 0x30, 0x20, false),
  ("-0x1.00000000000000000000000000001p-16382", 0x30, 0x20, false),
  -- 2^-16382 = 3.362103143112093506262677817321752602598...e-4932
  ("3.3621031431120935062626778173217526e-4932", 0x30, 0x20, true),
  ("3.3621031431120935062626778173217527e-4932", 0x30, 0x20, false),
  -- not inexact on our side, or another flag differing: never exempt
  ("0x1.ffffffffffffffffffffffffffff8p-16383", 0x10, 0x00, false),
  ("0x1.ffffffffffffffffffffffffffff8p-16383", 0x31, 0x20, false)]

/-- Check `tininessAfterOnly` against `exemptionCases`. -/
def checkExemption (r0 : Report) : IO Report := do
  let mut r := r0
  for (s, ours, theirs, want) in exemptionCases do
    r := r.check "l-exemption"
    let got := tininessAfterOnly true s (2 ^ 112) ours theirs
    if got != want then
      r ← r.fail s!"[l-exemption] {repr s} flags ours {toHex ours 2}, oracle {toHex theirs 2}: exempt {got}, expected {want}"
    if tininessAfterOnly false s (2 ^ 112) ours theirs then
      r ← r.fail s!"[l-exemption] {repr s}: exempt with an oracle that detects tininess before rounding"
  return r

/-- Compare pending results with the oracle (`after`: the oracle detects
tininess after rounding, see `tininessAfterOnly`). -/
def flush (r0 : Report) (pend : Array Pending) (after : Bool) : IO Report := do
  let mut r := r0
  let ans ← runOracle (pend.map fun p => (p.mode, p.query))
  for h : i in [0:pend.size] do
    let p := pend[i]
    let a := ans[i]!
    r := r.check s!"{p.tag}/oracle"
    if a.consumed != a.len then
      r ← r.fail s!"[{p.tag}] {repr p.s}: accepted, but the oracle consumed {a.consumed} of {a.len} characters of {repr p.query}"
    else if a.bits != p.bits then
      r ← r.fail s!"[{p.tag}] {repr p.s} mode {p.mode}: ours {toHex p.bits 32}, oracle {toHex a.bits 32} (flags ours {toHex p.flags 2}, oracle {toHex a.flags 2})"
    else if tininessAfterOnly after p.query p.bits p.flags a.flags then
      let k := "allowed: UE, tininess after rounding in the oracle"
      r := { r with perTag := r.perTag.insert k (r.perTag.getD k 0 + 1) }
    else
      let diff := (p.flags ^^^ a.flags) &&& comparedFlags
      if diff != 0 then
        let mut fd := r.flagDiff
        for h : j in [0:flagNames.size] do
          if diff &&& flagNames[j].1 != 0 then fd := fd.modify j (· + 1)
        let ex := if r.flagExamples.size < 12 then
            r.flagExamples.push s!"{repr p.s} mode {p.mode} bits {toHex p.bits 32}: ours {toHex p.flags 2}, glibc {toHex a.flags 2}"
          else r.flagExamples
        r := { r with flagDiff := fd, flagExamples := ex }
        r ← r.fail s!"[{p.tag}] {repr p.s} mode {p.mode}: flags ours {toHex p.flags 2}, oracle {toHex a.flags 2} (bits {toHex p.bits 32})"
  return r

/-- Show a result for a message. -/
def showRes (x : Except ParseError (IEEEFloat.F128 × Flags)) : String :=
  match x with
  | .ok (b, fl) => s!"ok {toHex b.toBits.toNat 32} flags {toHex (IEEEFloat.Flags.toNat fl) 2}"
  | .error e => reprStr e

/-- Run a batch of cases: the class of every input, the error of every
rejected input, the unchanged `double`/`float` entry points on `l`/`L`
constants, and every accepted conversion against the oracle.  One `l`/`L`
case in `signedEvery` is also run, with a sign, through
`F128.ofSignedLiteral?` in nearest-even. -/
def runCases (r0 : Report) (cases : Array Case) (after : Bool) (fault : FaultKind := .none)
    (signedEvery : Nat := 4) : IO Report := do
  let mut r := r0
  let mut pend : Array Pending := #[]
  let mut nLong := 0
  for c in cases do
    let ic := indep c.s
    r := r.check c.tag
    if let some ex := c.expect then
      if ic != ex then r ← r.fail s!"[{c.tag}] class of {repr c.s}: independent recogniser {ic}, expected {ex}"
    for m in c.modes do
      let res := AArch64Float.F128.ofCLiteralWith? (modeOf m) c.s
      match ic, res with
      | .long, .ok (b, fl) =>
        let fn := IEEEFloat.Flags.toNat fl
        if fn &&& 0x02 != 0 then r ← r.fail s!"[{c.tag}] {repr c.s} mode {m}: DE raised"
        let (fb, ff) := fault128 fault b.toBits.toNat fn
        pend := pend.push ⟨c.tag, c.s, m, strip c.s, fb, ff⟩
      | .dbl, .error (.wrongType .longDouble .double) => pure ()
      | .flt, .error (.wrongType .longDouble .float) => pure ()
      | .bad, .error (.syntax _) => pure ()
      | _, _ =>
        r ← r.fail s!"[{c.tag}] AArch64Float.F128.ofCLiteralWith? {repr c.s} mode {m}: {showRes res}, independent recogniser {ic}"
    if ic == .long then
      -- the `double` and `float` entry points are unchanged on `l`/`L` constants
      if !exEq (ofCLiteral c.s) (.error .longDouble) ||
          !exEq (F64.ofCLiteral? c.s) (.error (.wrongType .double .longDouble)) ||
          !exEq (F32.ofCLiteral? c.s) (.error (.wrongType .float .longDouble)) then
        r ← r.fail s!"[{c.tag}] {repr c.s}: a double or float entry point does not reject the long double constant"
      let near := AArch64Float.F128.ofCLiteralWith? .nearestEven c.s
      if !exEq (AArch64Float.F128.ofCLiteral? c.s) near || !exEq (AArch64Float.F128.ofSignedLiteral? c.s) near then
        r ← r.fail s!"[{c.tag}] {repr c.s}: AArch64Float.F128.ofCLiteral? or AArch64Float.F128.ofSignedLiteral? differs from ofCLiteralWith? .nearestEven"
      nLong := nLong + 1
      if signedEvery != 0 && nLong % signedEvery == 0 then
        let sg := if nLong % (2 * signedEvery) == 0 then "-" else "+"
        let s := sg ++ c.s
        match AArch64Float.F128.ofSignedLiteral? s with
        | .ok (b, fl) =>
          let (fb, ff) := fault128 fault b.toBits.toNat (IEEEFloat.Flags.toNat fl)
          pend := pend.push ⟨s!"{c.tag}-signed", s, 'n', strip s, fb, ff⟩
        | .error e => r ← r.fail s!"[{c.tag}-signed] AArch64Float.F128.ofSignedLiteral? {repr s}: {repr e}"
  flush r pend after

/-! ## Case generators -/

/-- Decimal variants of `d · 10^x`: exact, ±1 in the last digit,
truncations (and the next value up) at lengths around the 113-bit
significand's 34 to 36 digits and beyond, and appended `0…01`.  The exact
expansions of values in the subnormal range and below `2^-1000` or so are
thousands of digits long (11 500 at most); unless `long` is set, those over
1500 digits are kept for one value in eight only (for time), the
truncations always (`littest f128 full` keeps all of them). -/
def decVariants (d : Nat) (x : Int) (long : Bool) : Gen (Array (Nat × Int)) := do
  let L := numDigits d
  let full := long || L ≤ 1500 || (← coin 8)
  let mut vs : Array (Nat × Int) := #[]
  if full then
    vs := vs.push (d, x) |>.push (d + 1, x)
    if d > 1 then vs := vs.push (d - 1, x)
  for n in [33, 34, 35, 36, 37, 40, 45, 60, 100, 400, 1000, 3000] do
    if n < L then
      let t := d / 10 ^ (L - n)
      vs := vs.push (t, x + (L - n : Nat))
      vs := vs.push (t + 1, x + (L - n : Nat))
  if full then
    let j := 1 + (← rand 30)
    vs := vs.push (d * 10 ^ j + 1, x - j)
    if d > 0 then vs := vs.push (d * 10 ^ j - 1, x - j)
  return vs

def lsuffix : Gen String := pick #["L", "L", "l"]

/-- Midpoint and representable-value cases at binary128, with an
`l`/`L` suffix; and one in four of the midpoint strings again without a
suffix and with `f`, which must give `wrongType`. -/
def genNearValues (count : Nat) (allLong : Bool) : Gen (Array Case) := do
  let f := F128f
  let mut out : Array Case := #[]
  let fixed := #[0, 1, 2, 3, 2 ^ 112 - 1, 2 ^ 112, 2 ^ 112 + 1, 16383 * 2 ^ 112, f.maxFinite - 1,
    f.maxFinite]
  for i in [0:count] do
    let b ← if i < fixed.size then pure fixed[i]! else randPattern128
    -- midpoints (the overflow threshold for `maxFinite`)
    let (n, k) := midpoint f b
    let (d, x) := toDec n k
    let ms ← modesFor 4
    for (d', x') in ← decVariants d x (allLong || i < fixed.size) do
      if d' = 0 then continue
      let s ← renderDec d' x'
      out := out.push { s := s ++ (← lsuffix), modes := ms, tag := "l-mid-dec", expect := some .long }
      if ← coin 4 then
        out := out.push { s, modes := ['n'], tag := "l-mid-dec-as-double", expect := some .dbl }
        out := out.push { s := s ++ "f", modes := ['n'], tag := "l-mid-dec-as-float", expect := some .flt }
    -- representable values (boundaries for the directed modes)
    if b > 0 then
      let (m, q) := f.val b
      let (n, k) := normOdd m q
      let (d, x) := toDec n k
      let ms ← modesFor 2
      for (d', x') in ← decVariants d x (allLong || i < fixed.size) do
        if d' = 0 then continue
        let s ← renderDec d' x'
        out := out.push { s := s ++ (← lsuffix), modes := ms, tag := "l-exact-dec", expect := some .long }
    -- hexadecimal: the midpoint, extra trailing digits either side, the value
    let (n, k) := midpoint f b
    let (m, q) := f.val b
    let j := 1 + (← rand 20)
    let hvs : Array (Nat × Int) := #[(n, k), (n * 16 ^ j + 1, k - 4 * j), (n * 16 ^ j - 1, k - 4 * j),
      (if m = 0 then 1 else m, q)]
    let ms ← modesFor 3
    for (n', k') in hvs do
      let s ← renderHex n' k'
      out := out.push { s := s ++ (← lsuffix), modes := ms, tag := "l-hex", expect := some .long }
  return out

/-- Grammar-valid random strings at the binary128 ranges, with their known
class (mostly `l`/`L`, some without a suffix and with `f`/`F`). -/
def genValid : Gen (String × Cls) := do
  let hex ← coin 4
  let (sfx, cls) ← pick #[("L", Cls.long), ("L", .long), ("l", .long), ("l", .long), ("L", .long),
    ("", .dbl), ("f", .flt), ("F", .flt)]
  let len : Gen Nat := do
    match ← rand 8 with
    | 0 => return 1 + (← rand 60)
    | 1 => return 1 + (← rand 300)
    | 2 => return 30 + (← rand 10)
    | _ => return 1 + (← rand 8)
  let lead ← if ← coin 6 then pure (zeros (← rand 5)) else pure ""
  let shape ← rand 4
  let ip ← if shape == 2 then pure "" else do pure (lead ++ (← randDigits hex (← len)))
  let fp ← if shape == 0 || shape == 1 then pure "" else randDigits hex (← len)
  let body := match shape with
    | 0 => ip
    | 1 => ip ++ "."
    | _ => ip ++ "." ++ fp
  let needExp := hex || shape == 0
  let hasExp ← if needExp then pure true else coin 2 >>= fun b => pure (!b)
  let ilen : Int := ip.length
  let ex ← if !hasExp then pure "" else do
    let t ← match ← rand 10 with
      | 0 => randInt (-10 ^ (1 + (← rand 15))) (10 ^ (1 + (← rand 15)))
      | 1 => randInt (-30) 30
      | 2 => if hex then randInt (-16500) (-16370) else randInt (-4970) (-4920)
      | 3 => if hex then randInt 16370 16390 else randInt 4920 4940
      | _ => if hex then randInt (-16500) 16390 else randInt (-4970) 4940
    let x := if hex then t - 4 * ilen else t - ilen
    let letter ← if hex then pick #['p', 'P'] else pick #['e', 'E']
    expStr letter x
  let pre ← if hex then pick #["0x", "0X"] else pure ""
  return (pre ++ body ++ ex ++ sfx, cls)

/-! ## Hand-written cases -/

/-- Accepted `l`/`L` constants with extreme or boundary values at
binary128 (all four modes). -/
def extremes : Array String :=
  #[-- enormous written exponents
    "1e99999999999999L", "1e-99999999999999L", "1e999999999999999999999L", "0e99999999999999L",
    "0e-99999999999999L", "0.0e99999999999999999999999L", "0x1p99999999999999L",
    "0x1p-99999999999999L", "0x0p99999999999999L", "123456789012345678901234567890e-99999L",
    "1e-400L", "1e400L", "1e-5000L", "1e5000L", "1e-99999L", "1e99999L",
    -- the overflow threshold: largest finite (2 - 2^-112)·2^16383, midpoint (2 - 2^-113)·2^16383
    "1e4932L", "1e4933L", "1.189731495357231765085759326628007e4932L",
    "1.1897314953572317650857593266280070e4932L", "1.18973149535723176508575932662800702e4932L",
    "1.18973149535723176508575932662800707e4932L", "1.189731495357231765085759326628007073e4932L",
    "1.189731495357231765085759326628007074e4932L", "1.18973149535723176508575932662800708e4932L",
    "1.18973149535723176508575932662800713e4932L", "1.1897314953572317650857593266280071e4932L",
    "1.2e4932L",
    "0x1p16384L", "0x1p16383L", "0x1.ffffffffffffffffffffffffffffp16383L",
    "0x1.ffffffffffffffffffffffffffff8p16383L", "0x1.ffffffffffffffffffffffffffff7p16383L",
    "0x1.ffffffffffffffffffffffffffff9p16383L", "0x1.fffffffffffffffffffffffffffffp16383L",
    "0xf.fffffffffffffffffffffffffff8p16380L", "0x.ffffffffffffffffffffffffffff8p16384L",
    -- the subnormal range: smallest subnormal 2^-16494, half of it 2^-16495
    "0x1p-16494L", "0x1p-16495L", "0x1p-16496L", "0x1.8p-16495L", "0x1.0000000000000001p-16495L",
    "0x1.8p-16494L", "0x1.4p-16494L", "0x1p-16493L", "0x3p-16495L",
    "6.5e-4966L", "6.47517511943802511092443895822764655e-4966L", "6.475175119438025110924438958227646e-4966L",
    "3.237587559719012555462219479113823e-4966L", "3.2375875597190125554622194791138233e-4966L",
    "3.2375875597190125554622194791138232e-4966L",
    "1e-4966L", "1e-4967L", "9.7e-4966L", "9.8e-4966L", "1.3e-4965L",
    "0." ++ zeros 4965 ++ "1L", "0." ++ zeros 4964 ++ "4L", "0." ++ zeros 4965 ++ "3L",
    "0x0.ffffffffffffffffffffffffffffp-16382L", "0x0.ffffffffffffffffffffffffffff8p-16382L",
    "0x0.0000000000000000000000000002p-16382L",
    -- tininess before rounding, just below the smallest normal 2^-16382
    "0x1p-16382L", "0x1.ffffffffffffffffffffffffffffp-16383L", "0x1.ffffffffffffffffffffffffffff8p-16383L",
    "0x1.ffffffffffffffffffffffffffff7p-16383L", "0x1.ffffffffffffffffffffffffffff9p-16383L",
    "0x1.ffffffffffffffffffffffffffffcp-16383L", "0x1.ffffffffffffffffffffffffffff4p-16383L",
    "0x1.fffffffffffffffffffffffffffep-16383L", "0x1.fffffffffffffffffffffffffffdp-16383L",
    "0x1.ffffffffffffffffffffffffffff800000000000001p-16383L",
    "3.3621031431120935062626778173217526e-4932L", "3.3621031431120935062626778173217525e-4932L",
    "3.3621031431120935062626778173217527e-4932L", "3.36210314311209350626267781732175260e-4932L",
    "3.362103143112093506262677817321752602598e-4932L", "3.362103143112093506262677817321752603e-4932L",
    "3.36210314311209350626267781732175259e-4932L", "3.3621031431120935062626778173217e-4932L",
    -- 113-bit significand boundaries near 1 and 2^113
    "10384593717069655257060992658440191.L", "10384593717069655257060992658440192.L",
    "10384593717069655257060992658440193.L", "10384593717069655257060992658440194.L",
    "10384593717069655257060992658440195.L", "20769187434139310514121985316880383.L",
    "5192296858534827628530496329220095.25L", "5192296858534827628530496329220095.75L",
    "5192296858534827628530496329220095.5L",
    "0x1.0000000000000000000000000001p0L", "0x1.00000000000000000000000000008p0L",
    "0x1.00000000000000000000000000018p0L", "0x1.000000000000000000000000000080000001p0L",
    "1.00000000000000000000000000000000009629649721936179265279889712924636592690508241076940976199693977832794189453125L",
    "1.00000000000000000000000000000000009629649721936179265279889712924636592690508241076940976199693977832794189453124L",
    "1.000000000000000000000000000000000096296497219361792652798897129246365926905082410769409761996939778327941894531251L",
    "0.99999999999999999999999999999999999L", "0.999999999999999999999999999999999973L",
    "0.99999999999999999999999999999999998L",
    -- binary64 and x87 values and their rounding traps
    "1.7976931348623157e308L", "1.7976931348623158e308L", "4.9e-324L", "2.4703282292062327e-324L",
    "0x1p-1074L", "0x1p-1075L", "0x1p1024L", "2.2250738585072011e-308L",
    "1.18973149535723176502e4932L", "3.6451995318824746025e-4951L", "0x1.fffffffffffffffep16383L",
    "0x1.0000000000000001p0L", "1.0000000000000000000542101086242752217003726400434970855712890625L",
    -- long strings of zeros
    "0." ++ zeros 5000 ++ "1e+5000L", "1" ++ zeros 5000 ++ "e-5000L", "0x" ++ zeros 300 ++ "1p0L",
    "0x0." ++ zeros 300 ++ "1p1200L", "9" ++ zeros 1000 ++ "e-5967L", "1" ++ zeros 400 ++ ".e-400L",
    "0." ++ zeros 330 ++ "1e+10L",
    -- typical constants and every form
    "0.1L", "1.0L", "1.l", ".5L", "0.L", "0.0L", "00.00e00L", "0x0p0L", "0x.8p1L", "0x1.p0L",
    "1e0L", "1E+0L", "0X1.8P-3L", "1e+0005L", "3.14159265358979323846264338327950288L",
    "2.71828182845904523536028747135266250L", "6.02214076e23L", "1e-5l", "123.456e-7l"]

/-- Bodies given every suffix. -/
def suffixBodies : Array String :=
  #["1.0", "0.1", "1e5000", "1e-4966", "0x1p-16495", "0x1.ffffffffffffffffffffffffffff8p16383", ".5", "0x1p0",
    "1e99999999999999", "0e0"]

/-- Suffixes: valid (none, `f`, `F`, `l`, `L`) and invalid. -/
def suffixes : Array String :=
  #["", "f", "F", "l", "L", "ll", "LL", "lL", "Ll", "lf", "fl", "Lf", "fL", "d", "D", "q", "Q",
    "w", "W", "f128", "F80", "dl", "DL", "L ", " L", "L\n", "LLL", "u", "UL", "lu"]

/-- Inputs the binary128 entry points must reject (with the class: `.bad` a
syntax error, `.dbl`/`.flt` the wrong-type error). -/
def rejects : Array (String × Cls) :=
  #[("1L", .bad), ("1l", .bad), ("0x1L", .bad), ("0x1.8L", .bad), ("0x1.8l", .bad), ("1e5000LL", .bad),
    ("1.0Ll", .bad), ("1.0lL", .bad), ("L", .bad), ("l", .bad), (".L", .bad), ("1eL", .bad),
    ("1e+L", .bad), ("0x1pL", .bad), ("infL", .bad), ("nanL", .bad), ("+1.0L", .bad),
    ("-1.0L", .bad), (" 1.0L", .bad), ("1.0 L", .bad), ("1.0L ", .bad), ("1.0Lf", .bad),
    ("0x1p0lf", .bad), ("1.0e5L5", .bad), ("1.0\x00L", .bad),
    ("1.0", .dbl), ("1e5000", .dbl), ("0x1p-16495", .dbl), ("1.0f", .flt), ("1e5000F", .flt),
    ("0x1p0f", .flt)]

/-- All hand-written cases. -/
def handCases : Array Case := Id.run do
  let mut out : Array Case := #[]
  for s in extremes do out := out.push { s, modes := allModes, tag := "l-extreme", expect := some .long }
  for b in suffixBodies do
    for x in suffixes do out := out.push { s := b ++ x, modes := allModes, tag := "l-suffix" }
  for (s, c) in rejects do
    out := out.push { s, modes := allModes, tag := "l-reject", expect := some c }
  -- the binary64/binary32 hand-written cases: as they are (now wrong-type or
  -- rejected), and those without a suffix with `L` appended
  for s in LitTest.extremes do
    out := out.push { s, modes := ['n'], tag := "l-f64-extreme" }
    if indep s == .dbl then
      out := out.push { s := s ++ "L", modes := allModes, tag := "l-f64-extreme-L", expect := some .long }
  for (s, c) in LitTest.rejects do
    out := out.push { s, modes := allModes, tag := "l-f64-reject", expect := some c }
  return out

/-! ## Signed literals -/

def signedCases : Array String :=
  #["-1.5L", "+1.5L", "-0.0L", "+0.0L", "-0x0p0L", "-0x1p-16494L", "-0x1p-16495L", "-1e5000L",
    "-1e-5000L", "-0.1L", "+0x1.ffffffffffffffffffffffffffffp16383L",
    "-1.189731495357231765085759326628007e4932L", "-1.18973149535723176508575932662800708e4932L",
    "-6.5e-4966L", "-1e99999999999999L", "-1e-99999999999999L",
    "-0x1.ffffffffffffffffffffffffffff8p-16383L", "-10384593717069655257060992658440193.L", "+.5l",
    "-0X1.8P-3l"]

/-- Signed inputs `F128.ofSignedLiteral?` must reject, with the class of the
error (`.dbl`/`.flt`: wrong type; `.bad`: syntax). -/
def signedRejects : Array (String × Cls) :=
  #[("--1.5L", .bad), ("- 1.5L", .bad), ("+-1.5L", .bad), ("-+1.5L", .bad), ("-", .bad), ("+", .bad),
    ("-L", .bad), ("-infL", .bad), ("-1L", .bad), (" -1.5L", .bad), ("-1.5L ", .bad), ("-1.5LL", .bad),
    ("-1.5lf", .bad), ("-1.5", .dbl), ("+1.5", .dbl), ("-1.5f", .flt), ("+1.5F", .flt),
    ("-0x1p0", .dbl)]

def runSigned (r0 : Report) (after : Bool) (fault : FaultKind := .none) : IO Report := do
  let mut r := r0
  let mut pend : Array Pending := #[]
  for s in signedCases do
    r := r.check "l-signed"
    match AArch64Float.F128.ofSignedLiteral? s with
    | .ok (b, fl) =>
      let (fb, ff) := fault128 fault b.toBits.toNat (IEEEFloat.Flags.toNat fl)
      pend := pend.push ⟨"l-signed", s, 'n', strip s, fb, ff⟩
    | .error e => r ← r.fail s!"[l-signed] AArch64Float.F128.ofSignedLiteral? {repr s}: {repr e}"
    -- the `double` and `float` signed entry points are unchanged
    if !exEq (F64.ofSignedLiteral? s) (.error (.wrongType .double .longDouble)) ||
        !exEq (F32.ofSignedLiteral? s) (.error (.wrongType .float .longDouble)) then
      r ← r.fail s!"[l-signed] F64/F32.ofSignedLiteral? {repr s} is not wrongType"
  for (s, c) in signedRejects do
    r := r.check "l-signed-reject"
    let res := AArch64Float.F128.ofSignedLiteral? s
    match c, res with
    | .dbl, .error (.wrongType .longDouble .double) => pure ()
    | .flt, .error (.wrongType .longDouble .float) => pure ()
    | .bad, .error (.syntax _) => pure ()
    | _, _ => r ← r.fail s!"[l-signed-reject] AArch64Float.F128.ofSignedLiteral? {repr s}: {showRes res}, expected {c}"
  -- the typed entry points on the other types
  r := r.check "l-typed"
  for (s, want) in [("1.0", ParseError.wrongType .longDouble .double),
      ("1.0f", .wrongType .longDouble .float), ("1.0F", .wrongType .longDouble .float)] do
    if !exEq (AArch64Float.F128.ofCLiteral? s) (.error want) then
      r ← r.fail s!"[l-typed] AArch64Float.F128.ofCLiteral? {repr s}: {showRes (AArch64Float.F128.ofCLiteral? s)}, expected {repr want}"
  for s in ["1.0l", "1.0L"] do
    if !exEq (F64.ofCLiteral? s) (.error (.wrongType .double .longDouble)) ||
        !exEq (F32.ofCLiteral? s) (.error (.wrongType .float .longDouble)) then
      r ← r.fail s!"[l-typed] F64/F32.ofCLiteral? {repr s} is not wrongType"
  flush r pend after

/-! ## Specification against the public entry point -/

/-- `(m, e)` with `m · 10^e` near a binary128 midpoint or value, or random. -/
def genSpecInput : Gen (Nat × Int) := do
  if ← coin 3 then
    let m := (← randDigits false (1 + (← rand 40))).toNat!
    return (m, ← randInt (-5010) 4950)
  else
    let b ← randPattern128
    let (n, k) ← if ← coin 2 then pure (midpoint F128f b) else
      let (m, q) := F128f.val b; pure (normOdd m q)
    let (d, x) := toDec n k
    let L := numDigits d
    let keep := 1 + (← rand 60)
    let (d, x) := if keep < L then (d / 10 ^ (L - keep), x + (L - keep : Nat)) else (d, x)
    let d := match ← rand 3 with
      | 0 => d + 1
      | 1 => d - 1
      | _ => d
    return (d, x)

/-- `(m, e)` with `m · 2^e` at or beside a binary128 midpoint, or random. -/
def genSpecHexInput : Gen (Nat × Int) := do
  if ← coin 2 then
    return (← randBits (1 + (← rand 240)), ← randInt (-16700) 16450)
  else
    let (n, k) := midpoint F128f (← randPattern128)
    let j ← rand 10
    let d ← rand 3
    return (n * 16 ^ j + d - 1, k - 4 * j)

/-- `F128.ofCLiteralWith? rm` in all six modes on `m e x L` and the hex
`0x m p e L`, against `roundBitsWith .beforeRounding Format.binary128` of
the exact value. -/
def runSpec (r0 : Report) (count : Nat) (seed : UInt64) (fault : FaultKind := .none) : IO Report := do
  let mut r := r0
  let mut g := Rng.ofSeed (Rng.deriveSeed seed "spec-f128")
  for _ in [0:count] do
    let ((m, e), g1) := genSpecInput.run g
    let ((hm, he), g2) := genSpecHexInput.run g1
    g := g2
    let ds := s!"{m}e{e}L"
    let hs := s!"0x{toHex hm}p{he}L"
    for rm in specModes do
      for (s, q, tag) in [(ds, (m : Rat) * (10 : Rat) ^ e, "l-spec-dec"),
          (hs, (hm : Rat) * (2 : Rat) ^ he, "l-spec-hex")] do
        r := r.check tag
        let spec := roundBitsWith .beforeRounding Format.binary128 rm q
        let want := (spec.1.toNat, IEEEFloat.Flags.toNat spec.2)
        match AArch64Float.F128.ofCLiteralWith? rm s with
        | .ok (b, fl) =>
          let got := fault128 fault b.toBits.toNat (IEEEFloat.Flags.toNat fl)
          if got != want then
            r ← r.fail s!"[{tag}] {repr s} {repr rm}: spec {toHex want.1 32} {toHex want.2 2}, AArch64Float.F128.ofCLiteralWith? {toHex got.1 32} {toHex got.2 2}"
        | .error err => r ← r.fail s!"[{tag}] {repr s}: {repr err}"
  return r

/-! ## The binary128 run -/

structure Sizes where
  near : Nat
  valid : Nat
  garbage : Nat
  spec : Nat

def quickSizes : Sizes := ⟨300, 20000, 20000, 100⟩
def fullSizes : Sizes := ⟨6000, 400000, 400000, 2000⟩

def genCases (seed : UInt64) (label : String) (g : Gen (Array Case)) : Array Case :=
  (g.run (Rng.ofSeed (Rng.deriveSeed seed label))).1

/-- `littest f128 [quick|full]`: exit status as for the other modes, and 77
with a `SKIP` line if neither binary128 `strtold` nor `strtof128` exists
here. -/
def run (full : Bool) (seed : UInt64) (fault : FaultKind) : IO UInt32 := do
  let sz := if full then fullSizes else quickSizes
  IO.println s!"littest f128 {if full then "full" else "quick"} seed {seed} fault {fault.name}"
  unless ← oraclePath.pathExists do
    IO.eprintln s!"oracle {oraclePath} not found: run `make -C tests/literals`"
    return 3
  let name ← match ← oracleName with
    | .ok n => pure n
    | .error why =>
      IO.println (if why.startsWith "SKIP" then why else s!"SKIP {why}")
      return 77
  -- glibc's strtof128 (x86-64) detects tininess after rounding; strtold on
  -- AArch64 must agree exactly
  let after := name == "strtof128"
  IO.println s!"  oracle: glibc {name}{if after then " (UE allowed to differ at 2^-16382, tininess after rounding)" else ""}"
  let t0 ← IO.monoMsNow
  let mut times : Array (String × Nat) := #[]
  let mut r := newReport
  r ← checkExemption r
  r ← runCases r handCases after fault
  r ← runSigned r after fault
  let ta ← IO.monoMsNow
  times := times.push ("hand-written", ta - t0)
  r ← runCases r (genCases seed "near128" (genNearValues sz.near full)) after fault
  let tb ← IO.monoMsNow
  times := times.push ("near midpoints and values", tb - ta)
  let valid := genCases seed "valid128" do
    let mut out : Array Case := #[]
    for _ in [0:sz.valid] do
      let (s, c) ← genValid
      let ms ← modesFor 4
      out := out.push { s, modes := ms, tag := "l-random-valid", expect := some c }
    return out
  r ← runCases r valid after fault
  let tc ← IO.monoMsNow
  times := times.push ("random valid", tc - tb)
  let garbage := genCases seed "garbage128" do
    let mut out : Array Case := #[]
    for _ in [0:sz.garbage] do
      let s ← genGarbage
      let ms ← modesFor 8
      out := out.push { s, modes := ms, tag := "l-random-garbage" }
    return out
  r ← runCases r garbage after fault
  let td ← IO.monoMsNow
  times := times.push ("random garbage", td - tc)
  r ← runSpec r sz.spec seed fault
  let t1 ← IO.monoMsNow
  times := times.push ("specification", t1 - td)
  IO.println s!"  {r.checks} checks in {t1 - t0} ms ({String.intercalate ", " (times.toList.map fun (n, t) => s!"{n} {t} ms")})"
  for (tag, n) in r.perTag.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"    {tag}: {n}"
  let fd := String.intercalate ", " ((flagNames.zip r.flagDiff).toList.map fun ((_, nm), n) => s!"{nm} {n}")
  IO.println s!"  flag disagreements with glibc {name} (bits equal): {fd} (all enforced)"
  for e in r.flagExamples do IO.println s!"    e.g. {e}"
  IO.println s!"TOTAL checked={r.checks} failures={r.failures} errors=0 fault={fault.name} seed={seed}"
  if r.checks == 0 then return 4
  if r.failures > 0 then
    IO.eprintln s!"FAIL: {r.failures} mismatches (seed {seed})"
    return 1
  IO.println "littest f128: all checks passed"
  return 0

end HardwareFloatTest.LitTestF128
