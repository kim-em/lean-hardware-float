/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.LitTest

open IEEEFloat

/-!
# x87 `long double` literals against `strtold`

Support code for `lake -d tests exe littest x87` (`HardwareFloatTest.LitTestMain`): the
entry points `X87.Ext.ofCLiteralWith?`, `X87.Ext.ofCLiteral?` and
`X87.Ext.ofSignedLiteral?` against glibc's `strtold` at the x87 format (the
oracle `tests/literals/strtold_oracle.c`, built to
`tests/.lake/literals/strtold-oracle`), in the four rounding modes.

* An `l`/`L` constant must convert, and its 80-bit pattern and the flags
  IE, ZE, OE, UE and PE must equal `strtold`'s on the text without the
  suffix.
* A constant without the suffix must give `ParseError.wrongType
  .longDouble .double`, an `f`/`F` constant `wrongType .longDouble .float`,
  and anything else a syntax error.  The class comes from the independent
  recogniser `LitTest.indep`.
* On every `l`/`L` constant the `double` and `float` entry points give
  `ParseError.longDouble` (`ofCLiteral`) or `wrongType` (`F64.ofCLiteral?`,
  `F32.ofCLiteral?`).
* `X87.Ext.ofSignedLiteral?` with a leading sign, against `strtold` on the
  signed text in nearest-even.
* The specification against the public entry point: `roundBits Format.x87`
  on the exact rational against `X87.Ext.ofCLiteralWith?` in all six modes
  (`nearestAway` and `odd` too, which `strtold` does not have).

The formats are described test-side as bit layouts (`LitTest.Fmt` with 15
exponent bits and a 64-bit significand: the x87 values are those of a
binary format with `p = 64`); `enc` adds the explicit integer bit.
-/

open X86Float HardwareFloatTest HardwareFloatTest.LitTest

namespace HardwareFloatTest.LitTestX87

/-! ## The x87 layout -/

/-- The x87 values as a binary format: 15 exponent bits, `p = 64`. -/
def F80f : Fmt := ⟨15, 64, 'l'⟩

/-- The canonical 80-bit encoding of the positive pattern index `b`
(`b ≤ F80f.maxFinite + 1`, the last being infinity): the integer bit is
set iff the biased exponent is nonzero. -/
def enc (b : Nat) : Nat :=
  let e := b / 2 ^ 63
  let fr := b % 2 ^ 63
  if e = 0 then fr else e * 2 ^ 64 + 2 ^ 63 + fr

/-- A random positive finite pattern index, biased towards the edges and
towards exponents near zero. -/
def randPattern80 : Gen Nat := do
  match ← rand 10 with
  | 0 => randBits 63                                    -- subnormal
  | 1 => return 2 ^ 63 + (← rand 4) - 2                 -- around the smallest normal
  | 2 => return F80f.maxFinite - (← rand 4)             -- near overflow
  | 3 => rand 8                                         -- tiny subnormals
  | 4 | 5 =>                                            -- binary exponents in [-80, 80]
    let e := 16383 - 80 + (← rand 161)
    return e * 2 ^ 63 + (← randBits 63)
  | _ => return (← randBits 78) % (F80f.maxFinite + 1)

/-! ## The oracle -/

def oraclePath : System.FilePath := "tests/.lake/literals/strtold-oracle"

/-- The oracle's exit status where `long double` is not the x87 format. -/
def notX87Status : UInt32 := 5

/-- `none` if the oracle runs, else the reason it cannot (its `SKIP` line). -/
def oracleSkip? : IO (Option String) := do
  let r ← HardwareFloatTest.outputWithInput oraclePath.toString ""
  if r.exitCode == notX87Status then
    return some r.stdout.trimAscii.toString
  if r.exitCode != 0 then
    throw <| IO.userError s!"strtold oracle exited with {r.exitCode}: {r.stderr}"
  return none

/-- Run `(mode, text)` queries through the oracle, in chunks. -/
def runOracle (qs : Array (Char × String)) : IO (Array Answer) := do
  let mut out : Array Answer := #[]
  let chunk := 20000
  let mut i := 0
  while i < qs.size do
    let part := qs.extract i (i + chunk)
    let input := String.join (part.toList.map fun (m, s) => s!"{m} {s}\n")
    let r ← HardwareFloatTest.outputWithInput oraclePath.toString input
    if r.exitCode != 0 then
      throw <| IO.userError s!"strtold oracle exited with {r.exitCode}: {r.stderr}"
    let lines := (r.stdout.splitOn "\n").filter (· ≠ "")
    if lines.length != part.size then
      throw <| IO.userError s!"strtold oracle returned {lines.length} lines for {part.size} queries"
    for l in lines do
      match parseAnswer l with
      | some a => out := out.push a
      | none => throw <| IO.userError s!"bad strtold oracle line: {l}"
    i := i + chunk
  return out

/-! ## Faults on 80-bit results -/

/-- The fault variants that apply to a parsed constant (`ulp`, `flag`,
`zerosign`; a constant has no operands to swap and is never a NaN), on an
80-bit pattern and its flags (MXCSR bit order). -/
def fault80 (k : FaultKind) (bits fl : Nat) : Nat × Nat :=
  let e := bits / 2 ^ 64 % 2 ^ 15
  let sig := bits % 2 ^ 64
  let zero := e == 0 && sig == 0
  match k with
  | .ulp => if e != 0x7FFF && !zero then (bits + 1, fl) else (bits, fl)
  | .flag => (bits, fl ^^^ 0x20)
  | .zeroSign => if zero then (bits ^^^ 2 ^ 79, fl) else (bits, fl)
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

/-- Compare pending results with the oracle. -/
def flush (r0 : Report) (pend : Array Pending) : IO Report := do
  let mut r := r0
  let ans ← runOracle (pend.map fun p => (p.mode, p.query))
  for h : i in [0:pend.size] do
    let p := pend[i]
    let a := ans[i]!
    r := r.check s!"{p.tag}/strtold"
    if a.consumed != a.len then
      r ← r.fail s!"[{p.tag}] {repr p.s}: accepted, but strtold consumed {a.consumed} of {a.len} characters of {repr p.query}"
    else if a.bits != p.bits then
      r ← r.fail s!"[{p.tag}] {repr p.s} mode {p.mode}: ours {toHex p.bits 20}, strtold {toHex a.bits 20} (flags ours {toHex p.flags 2}, strtold {toHex a.flags 2})"
    else
      let diff := (p.flags ^^^ a.flags) &&& comparedFlags
      if diff != 0 then
        let mut fd := r.flagDiff
        for h : j in [0:flagNames.size] do
          if diff &&& flagNames[j].1 != 0 then fd := fd.modify j (· + 1)
        let ex := if r.flagExamples.size < 12 then
            r.flagExamples.push s!"{repr p.s} mode {p.mode} bits {toHex p.bits 20}: ours {toHex p.flags 2}, glibc {toHex a.flags 2}"
          else r.flagExamples
        r := { r with flagDiff := fd, flagExamples := ex }
        r ← r.fail s!"[{p.tag}] {repr p.s} mode {p.mode}: flags ours {toHex p.flags 2}, strtold {toHex a.flags 2} (bits {toHex p.bits 20})"
  return r

/-- Show a result for a message. -/
def showRes (x : Except ParseError (X87.Ext × Flags)) : String :=
  match x with
  | .ok (b, fl) => s!"ok {toHex b.toBits.toNat 20} flags {toHex (IEEEFloat.Flags.toNat fl) 2}"
  | .error e => reprStr e

/-- Run a batch of cases: the class of every input, the error of every
rejected input, the unchanged `double`/`float` entry points on `l`/`L`
constants, and every accepted conversion against `strtold`.  One `l`/`L`
case in `signedEvery` is also run, with a sign, through
`X87.Ext.ofSignedLiteral?` in nearest-even. -/
def runCases (r0 : Report) (cases : Array Case) (fault : FaultKind := .none)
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
      let res := X87.Ext.ofCLiteralWith? (modeOf m) c.s
      match ic, res with
      | .long, .ok (b, fl) =>
        let fn := IEEEFloat.Flags.toNat fl
        if fn &&& 0x02 != 0 then r ← r.fail s!"[{c.tag}] {repr c.s} mode {m}: DE raised"
        let (fb, ff) := fault80 fault b.toBits.toNat fn
        pend := pend.push ⟨c.tag, c.s, m, strip c.s, fb, ff⟩
      | .dbl, .error (.wrongType .longDouble .double) => pure ()
      | .flt, .error (.wrongType .longDouble .float) => pure ()
      | .bad, .error (.syntax _) => pure ()
      | _, _ =>
        r ← r.fail s!"[{c.tag}] X87.Ext.ofCLiteralWith? {repr c.s} mode {m}: {showRes res}, independent recogniser {ic}"
    if ic == .long then
      -- the `double` and `float` entry points are unchanged on `l`/`L` constants
      if !exEq (ofCLiteral c.s) (.error .longDouble) ||
          !exEq (F64.ofCLiteral? c.s) (.error (.wrongType .double .longDouble)) ||
          !exEq (F32.ofCLiteral? c.s) (.error (.wrongType .float .longDouble)) then
        r ← r.fail s!"[{c.tag}] {repr c.s}: a double or float entry point does not reject the long double constant"
      let near := X87.Ext.ofCLiteralWith? .nearestEven c.s
      if !exEq (X87.Ext.ofCLiteral? c.s) near || !exEq (X87.Ext.ofSignedLiteral? c.s) near then
        r ← r.fail s!"[{c.tag}] {repr c.s}: X87.Ext.ofCLiteral? or X87.Ext.ofSignedLiteral? differs from ofCLiteralWith? .nearestEven"
      nLong := nLong + 1
      if signedEvery != 0 && nLong % signedEvery == 0 then
        let sg := if nLong % (2 * signedEvery) == 0 then "-" else "+"
        let s := sg ++ c.s
        match X87.Ext.ofSignedLiteral? s with
        | .ok (b, fl) =>
          let (fb, ff) := fault80 fault b.toBits.toNat (IEEEFloat.Flags.toNat fl)
          pend := pend.push ⟨s!"{c.tag}-signed", s, 'n', strip s, fb, ff⟩
        | .error e => r ← r.fail s!"[{c.tag}-signed] X87.Ext.ofSignedLiteral? {repr s}: {repr e}"
  flush r pend

/-! ## Case generators -/

/-- Decimal variants of `d · 10^x`: exact, ±1 in the last digit,
truncations (and the next value up) at lengths around the 64-bit
significand's 19.3 digits and beyond, and appended `0…01`.  The exact
expansions of values in the subnormal range and below `2^-1000` or so are
thousands of digits long (11 500 at most); unless `long` is set, those over
1500 digits are kept for one value in eight only (for time), the
truncations always (`littest x87 full` keeps all of them). -/
def decVariants (d : Nat) (x : Int) (long : Bool) : Gen (Array (Nat × Int)) := do
  let L := numDigits d
  let full := long || L ≤ 1500 || (← coin 8)
  let mut vs : Array (Nat × Int) := #[]
  if full then
    vs := vs.push (d, x) |>.push (d + 1, x)
    if d > 1 then vs := vs.push (d - 1, x)
  for n in [19, 20, 21, 22, 25, 30, 40, 100, 400, 1000, 3000] do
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

/-- Midpoint and representable-value cases at the x87 format, with an
`l`/`L` suffix; and one in four of the midpoint strings again without a
suffix and with `f`, which must give `wrongType`. -/
def genNearValues (count : Nat) (allLong : Bool) : Gen (Array Case) := do
  let f := F80f
  let mut out : Array Case := #[]
  let fixed := #[0, 1, 2, 3, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 16383 * 2 ^ 63, f.maxFinite - 1,
    f.maxFinite]
  for i in [0:count] do
    let b ← if i < fixed.size then pure fixed[i]! else randPattern80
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

/-- Grammar-valid random strings at the x87 ranges, with their known
class (mostly `l`/`L`, some without a suffix and with `f`/`F`). -/
def genValid : Gen (String × Cls) := do
  let hex ← coin 4
  let (sfx, cls) ← pick #[("L", Cls.long), ("L", .long), ("l", .long), ("l", .long), ("L", .long),
    ("", .dbl), ("f", .flt), ("F", .flt)]
  let len : Gen Nat := do
    match ← rand 8 with
    | 0 => return 1 + (← rand 60)
    | 1 => return 1 + (← rand 300)
    | 2 => return 15 + (← rand 10)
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
      | 2 => if hex then randInt (-16470) (-16370) else randInt (-4960) (-4920)
      | 3 => if hex then randInt 16370 16390 else randInt 4920 4940
      | _ => if hex then randInt (-16460) 16390 else randInt (-4960) 4940
    let x := if hex then t - 4 * ilen else t - ilen
    let letter ← if hex then pick #['p', 'P'] else pick #['e', 'E']
    expStr letter x
  let pre ← if hex then pick #["0x", "0X"] else pure ""
  return (pre ++ body ++ ex ++ sfx, cls)

/-! ## Hand-written cases -/

/-- Accepted `l`/`L` constants with extreme or boundary values at the x87
format (all four modes). -/
def extremes : Array String :=
  #[-- enormous written exponents
    "1e99999999999999L", "1e-99999999999999L", "1e999999999999999999999L", "0e99999999999999L",
    "0e-99999999999999L", "0.0e99999999999999999999999L", "0x1p99999999999999L",
    "0x1p-99999999999999L", "0x0p99999999999999L", "123456789012345678901234567890e-99999L",
    "1e-400L", "1e400L", "1e-5000L", "1e5000L", "1e-99999L", "1e99999L",
    -- the overflow threshold: largest finite (2 - 2^-63)·2^16383, midpoint (2 - 2^-64)·2^16383
    "1e4932L", "1e4933L", "1.18973149535723176502e4932L", "1.189731495357231765021e4932L",
    "1.18973149535723176505e4932L", "1.189731495357231765053e4932L",
    "1.189731495357231765054e4932L", "1.18973149535723176506e4932L", "1.1897314953572317651e4932L",
    "1.18973149535723176508575932662800702e4932L", "1.2e4932L",
    "0x1p16384L", "0x1p16383L", "0x1.fffffffffffffffep16383L", "0x1.ffffffffffffffffp16383L",
    "0x1.fffffffffffffffefp16383L", "0x1.fffffffffffffffe8p16383L", "0x1.ffffffffffffffff1p16383L",
    "0xf.fffffffffffffffp16380L", "0x.ffffffffffffffff8p16384L",
    -- the subnormal range: smallest subnormal 2^-16445, half of it 2^-16446
    "0x1p-16445L", "0x1p-16446L", "0x1p-16447L", "0x1.8p-16446L", "0x1.0000000000000001p-16446L",
    "0x1.8p-16445L", "0x1.4p-16445L", "0x1p-16444L", "0x3p-16446L",
    "3.6e-4951L", "3.64519953188247460252840593361941982e-4951L", "3.6451995318824746025e-4951L",
    "1.8225997659412373012e-4951L", "1.82259976594123730126e-4951L", "1.82259976594123730127e-4951L",
    "1e-4951L", "1e-4952L", "5.4e-4951L", "5.5e-4951L", "7.29e-4951L",
    "0." ++ zeros 4950 ++ "1L", "0." ++ zeros 4949 ++ "4L", "0." ++ zeros 4950 ++ "2L",
    "0x0.fffffffffffffffep-16382L", "0x0.ffffffffffffffffp-16382L", "0x0.0000000000000002p-16382L",
    -- tininess after rounding, just below the smallest normal 2^-16382
    "0x1p-16382L", "0x1.fffffffffffffffep-16383L", "0x1.ffffffffffffffffp-16383L",
    "0x1.fffffffffffffffe8p-16383L", "0x1.fffffffffffffffe7p-16383L", "0x1.ffffffffffffffff1p-16383L",
    "0x1.fffffffffffffffdp-16383L", "0x1.fffffffffffffffcp-16383L",
    "3.36210314311209350626e-4932L", "3.3621031431120935063e-4932L", "3.362103143112093506e-4932L",
    "3.36210314311209350626267781732175260e-4932L",
    -- 64-bit significand boundaries near 1 and 2^64
    "18446744073709551615.L", "18446744073709551616.L", "18446744073709551617.L",
    "18446744073709551618.L", "18446744073709551619.L", "36893488147419103231.L",
    "9223372036854775807.25L", "9223372036854775807.75L", "9223372036854775807.5L",
    "0x1.0000000000000001p0L", "0x1.00000000000000010000000000001p0L", "0x1.00000000000000008p0L",
    "0x1.00000000000000018p0L", "0x1.00000000000000030p0L",
    "1.0000000000000000000542101086242752217003726400434970855712890625L",
    "1.0000000000000000000542101086242752217003726400434970855712890624L",
    "1.0000000000000000000542101086242752217003726400434970855712890626L",
    "1.00000000000000011102230246251565404236316680908203125L", "0x1.00000000000008p0L",
    "0.99999999999999999997L", "0.999999999999999999973L", "0.99999999999999999998L",
    -- binary64 values and binary64 rounding traps (exact or nearly exact at x87)
    "1.7976931348623157e308L", "1.7976931348623158e308L", "4.9e-324L", "2.4703282292062327e-324L",
    "0x1p-1074L", "0x1p-1075L", "0x1p1024L", "2.2250738585072011e-308L",
    -- long strings of zeros
    "0." ++ zeros 5000 ++ "1e+5000L", "1" ++ zeros 5000 ++ "e-5000L", "0x" ++ zeros 300 ++ "1p0L",
    "0x0." ++ zeros 300 ++ "1p1200L", "9" ++ zeros 1000 ++ "e-5953L", "1" ++ zeros 400 ++ ".e-400L",
    "0." ++ zeros 330 ++ "1e+10L",
    -- typical constants and every form
    "0.1L", "1.0L", "1.l", ".5L", "0.L", "0.0L", "00.00e00L", "0x0p0L", "0x.8p1L", "0x1.p0L",
    "1e0L", "1E+0L", "0X1.8P-3L", "1e+0005L", "3.14159265358979323846264338327950288L",
    "2.71828182845904523536028747135266250L", "6.02214076e23L", "1e-5l", "123.456e-7l"]

/-- Bodies given every suffix. -/
def suffixBodies : Array String :=
  #["1.0", "0.1", "1e5000", "1e-4951", "0x1p-16446", "0x1.ffffffffffffffffp16383", ".5", "0x1p0",
    "1e99999999999999", "0e0"]

/-- Suffixes: valid (none, `f`, `F`, `l`, `L`) and invalid. -/
def suffixes : Array String :=
  #["", "f", "F", "l", "L", "ll", "LL", "lL", "Ll", "lf", "fl", "Lf", "fL", "d", "D", "q", "Q",
    "w", "W", "f128", "F80", "dl", "DL", "L ", " L", "L\n", "LLL", "u", "UL", "lu"]

/-- Inputs the x87 entry points must reject (with the class: `.bad` a
syntax error, `.dbl`/`.flt` the wrong-type error). -/
def rejects : Array (String × Cls) :=
  #[("1L", .bad), ("1l", .bad), ("0x1L", .bad), ("0x1.8L", .bad), ("0x1.8l", .bad), ("1e5000LL", .bad),
    ("1.0Ll", .bad), ("1.0lL", .bad), ("L", .bad), ("l", .bad), (".L", .bad), ("1eL", .bad),
    ("1e+L", .bad), ("0x1pL", .bad), ("infL", .bad), ("nanL", .bad), ("+1.0L", .bad),
    ("-1.0L", .bad), (" 1.0L", .bad), ("1.0 L", .bad), ("1.0L ", .bad), ("1.0Lf", .bad),
    ("0x1p0lf", .bad), ("1.0e5L5", .bad), ("1.0\x00L", .bad),
    ("1.0", .dbl), ("1e5000", .dbl), ("0x1p-16446", .dbl), ("1.0f", .flt), ("1e5000F", .flt),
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
  #["-1.5L", "+1.5L", "-0.0L", "+0.0L", "-0x0p0L", "-0x1p-16445L", "-0x1p-16446L", "-1e5000L",
    "-1e-5000L", "-0.1L", "+0x1.fffffffffffffffep16383L", "-1.18973149535723176502e4932L",
    "-1.18973149535723176506e4932L", "-3.6e-4951L", "-1e99999999999999L", "-1e-99999999999999L",
    "-0x1.fffffffffffffffe8p-16383L", "-18446744073709551617.L", "+.5l", "-0X1.8P-3l"]

/-- Signed inputs `X87.Ext.ofSignedLiteral?` must reject, with the class of the
error (`.dbl`/`.flt`: wrong type; `.bad`: syntax). -/
def signedRejects : Array (String × Cls) :=
  #[("--1.5L", .bad), ("- 1.5L", .bad), ("+-1.5L", .bad), ("-+1.5L", .bad), ("-", .bad), ("+", .bad),
    ("-L", .bad), ("-infL", .bad), ("-1L", .bad), (" -1.5L", .bad), ("-1.5L ", .bad), ("-1.5LL", .bad),
    ("-1.5lf", .bad), ("-1.5", .dbl), ("+1.5", .dbl), ("-1.5f", .flt), ("+1.5F", .flt),
    ("-0x1p0", .dbl)]

def runSigned (r0 : Report) (fault : FaultKind := .none) : IO Report := do
  let mut r := r0
  let mut pend : Array Pending := #[]
  for s in signedCases do
    r := r.check "l-signed"
    match X87.Ext.ofSignedLiteral? s with
    | .ok (b, fl) =>
      let (fb, ff) := fault80 fault b.toBits.toNat (IEEEFloat.Flags.toNat fl)
      pend := pend.push ⟨"l-signed", s, 'n', strip s, fb, ff⟩
    | .error e => r ← r.fail s!"[l-signed] X87.Ext.ofSignedLiteral? {repr s}: {repr e}"
    -- the `double` and `float` signed entry points are unchanged
    if !exEq (F64.ofSignedLiteral? s) (.error (.wrongType .double .longDouble)) ||
        !exEq (F32.ofSignedLiteral? s) (.error (.wrongType .float .longDouble)) then
      r ← r.fail s!"[l-signed] F64/F32.ofSignedLiteral? {repr s} is not wrongType"
  for (s, c) in signedRejects do
    r := r.check "l-signed-reject"
    let res := X87.Ext.ofSignedLiteral? s
    match c, res with
    | .dbl, .error (.wrongType .longDouble .double) => pure ()
    | .flt, .error (.wrongType .longDouble .float) => pure ()
    | .bad, .error (.syntax _) => pure ()
    | _, _ => r ← r.fail s!"[l-signed-reject] X87.Ext.ofSignedLiteral? {repr s}: {showRes res}, expected {c}"
  -- the typed entry points on the other types
  r := r.check "l-typed"
  for (s, want) in [("1.0", ParseError.wrongType .longDouble .double),
      ("1.0f", .wrongType .longDouble .float), ("1.0F", .wrongType .longDouble .float)] do
    if !exEq (X87.Ext.ofCLiteral? s) (.error want) then
      r ← r.fail s!"[l-typed] X87.Ext.ofCLiteral? {repr s}: {showRes (X87.Ext.ofCLiteral? s)}, expected {repr want}"
  for s in ["1.0l", "1.0L"] do
    if !exEq (F64.ofCLiteral? s) (.error (.wrongType .double .longDouble)) ||
        !exEq (F32.ofCLiteral? s) (.error (.wrongType .float .longDouble)) then
      r ← r.fail s!"[l-typed] F64/F32.ofCLiteral? {repr s} is not wrongType"
  flush r pend

/-! ## Specification against the public entry point -/

/-- `(m, e)` with `m · 10^e` near an x87 midpoint or value, or random. -/
def genSpecInput : Gen (Nat × Int) := do
  if ← coin 3 then
    let m := (← randDigits false (1 + (← rand 40))).toNat!
    return (m, ← randInt (-4980) 4950)
  else
    let b ← randPattern80
    let (n, k) ← if ← coin 2 then pure (midpoint F80f b) else
      let (m, q) := F80f.val b; pure (normOdd m q)
    let (d, x) := toDec n k
    let L := numDigits d
    let keep := 1 + (← rand 60)
    let (d, x) := if keep < L then (d / 10 ^ (L - keep), x + (L - keep : Nat)) else (d, x)
    let d := match ← rand 3 with
      | 0 => d + 1
      | 1 => d - 1
      | _ => d
    return (d, x)

/-- `(m, e)` with `m · 2^e` at or beside an x87 midpoint, or random. -/
def genSpecHexInput : Gen (Nat × Int) := do
  if ← coin 2 then
    return (← randBits (1 + (← rand 200)), ← randInt (-16600) 16450)
  else
    let (n, k) := midpoint F80f (← randPattern80)
    let j ← rand 10
    let d ← rand 3
    return (n * 16 ^ j + d - 1, k - 4 * j)

/-- `X87.Ext.ofCLiteralWith? rm` in all six modes on `m e x L` and the hex
`0x m p e L`, against `roundBits Format.x87` of the exact value. -/
def runSpec (r0 : Report) (count : Nat) (seed : UInt64) (fault : FaultKind := .none) : IO Report := do
  let mut r := r0
  let mut g := Rng.ofSeed (Rng.deriveSeed seed "spec-x87")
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
        let spec := roundBits Format.x87 rm q
        let want := ((X87.ofCanon spec.1).toNat, IEEEFloat.Flags.toNat spec.2)
        match X87.Ext.ofCLiteralWith? rm s with
        | .ok (b, fl) =>
          let got := fault80 fault b.toBits.toNat (IEEEFloat.Flags.toNat fl)
          if got != want then
            r ← r.fail s!"[{tag}] {repr s} {repr rm}: spec {toHex want.1 20} {toHex want.2 2}, X87.Ext.ofCLiteralWith? {toHex got.1 20} {toHex got.2 2}"
        | .error err => r ← r.fail s!"[{tag}] {repr s}: {repr err}"
  return r

/-! ## The x87 run -/

structure Sizes where
  near : Nat
  valid : Nat
  garbage : Nat
  spec : Nat

def quickSizes : Sizes := ⟨300, 20000, 20000, 100⟩
def fullSizes : Sizes := ⟨6000, 400000, 400000, 2000⟩

def genCases (seed : UInt64) (label : String) (g : Gen (Array Case)) : Array Case :=
  (g.run (Rng.ofSeed (Rng.deriveSeed seed label))).1

/-- `littest x87 [quick|full]`: exit status as for the other modes, and 77
with a `SKIP` line if `long double` is not the x87 format here. -/
def run (full : Bool) (seed : UInt64) (fault : FaultKind) : IO UInt32 := do
  let sz := if full then fullSizes else quickSizes
  IO.println s!"littest x87 {if full then "full" else "quick"} seed {seed} fault {fault.name}"
  unless ← oraclePath.pathExists do
    IO.eprintln s!"oracle {oraclePath} not found: run `make -C tests/literals`"
    return 3
  if let some why := ← oracleSkip? then
    IO.println (if why.startsWith "SKIP" then why else s!"SKIP {why}")
    return 77
  let t0 ← IO.monoMsNow
  let mut times : Array (String × Nat) := #[]
  let mut r := newReport
  r ← runCases r handCases fault
  r ← runSigned r fault
  let ta ← IO.monoMsNow
  times := times.push ("hand-written", ta - t0)
  r ← runCases r (genCases seed "near80" (genNearValues sz.near full)) fault
  let tb ← IO.monoMsNow
  times := times.push ("near midpoints and values", tb - ta)
  let valid := genCases seed "valid80" do
    let mut out : Array Case := #[]
    for _ in [0:sz.valid] do
      let (s, c) ← genValid
      let ms ← modesFor 4
      out := out.push { s, modes := ms, tag := "l-random-valid", expect := some c }
    return out
  r ← runCases r valid fault
  let tc ← IO.monoMsNow
  times := times.push ("random valid", tc - tb)
  let garbage := genCases seed "garbage80" do
    let mut out : Array Case := #[]
    for _ in [0:sz.garbage] do
      let s ← genGarbage
      let ms ← modesFor 8
      out := out.push { s, modes := ms, tag := "l-random-garbage" }
    return out
  r ← runCases r garbage fault
  let td ← IO.monoMsNow
  times := times.push ("random garbage", td - tc)
  r ← runSpec r sz.spec seed fault
  let t1 ← IO.monoMsNow
  times := times.push ("specification", t1 - td)
  IO.println s!"  {r.checks} checks in {t1 - t0} ms ({String.intercalate ", " (times.toList.map fun (n, t) => s!"{n} {t} ms")})"
  for (tag, n) in r.perTag.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"    {tag}: {n}"
  let fd := String.intercalate ", " ((flagNames.zip r.flagDiff).toList.map fun ((_, nm), n) => s!"{nm} {n}")
  IO.println s!"  flag disagreements with glibc strtold (bits equal): {fd} (all enforced)"
  for e in r.flagExamples do IO.println s!"    e.g. {e}"
  IO.println s!"TOTAL checked={r.checks} failures={r.failures} errors=0 fault={fault.name} seed={seed}"
  if r.checks == 0 then return 4
  if r.failures > 0 then
    IO.eprintln s!"FAIL: {r.failures} mismatches (seed {seed})"
    return 1
  IO.println "littest x87: all checks passed"
  return 0

end HardwareFloatTest.LitTestX87
