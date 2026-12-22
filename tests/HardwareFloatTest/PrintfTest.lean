/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import AArch64Float
import HardwareFloatTest.LitTest

open IEEEFloat

/-!
# `printf` conversions against glibc

Support code for `lake -d tests exe printtest printf` (`HardwareFloatTest.PrintTestMain`):
the conversions of `X86Float/C/Printf.lean` and `AArch64Float/C/Printf.lean`
against glibc's `snprintf`, run as a black box through
`tests/literals/printf_oracle.c` (built by `make -C tests/literals`), in the
four rounding modes.  The whole output string is compared.

* `d`: `formatDoubleWith` against `snprintf` of a `double`.
* `f`: `formatFloatWith` against `snprintf` of a `float` (promoted to
  `double`).
* `l` (x86-64 only): `X86Float.C.formatLongDoubleWith` against `%L…` on
  the x87 `long double`, every 80-bit class included (unnormals,
  pseudo-denormals, pseudo-infinities, pseudo-NaNs).  glibc's `%Le`,
  `%Lf` and `%Lg` of a pseudo-denormal with a nonzero fraction drop the
  integer bit, its `%La` does not; we print the value, and for those
  conversions glibc is given the equal canonical normal (`oracleQuery`).
* `q`: `AArch64Float.C.formatLongDoubleWith` against `%L…` where `long
  double` is binary128 (AArch64), and against `strfromf128` elsewhere,
  which accepts only `%[.precision]conv`: there only such specifications
  are sent.

The specifications are random: each flag with probability 1/4, no width or
one up to 40, no precision or one up to 30 (up to 45 for binary128), and
one of the eight conversions.  The values are random encodings of every
class, small dyadic rationals `m · 2^-k` (whose decimal expansions end, so
that a rounding position often falls on a tie), the values next to powers
of ten and the boundary encodings (zeros, the extreme subnormals and
normals, infinities, NaNs).

Faults (`--fault`): `ulp` (the encoding one higher), `mode` (directed
modes swapped), `width` (one more column), `case` (the conversion's case
flipped) and `zeronan` (an infinity or a NaN under the `0` flag padded
with zeros after the sign, as a finite number would be), applied to our
side before comparison.

One glibc behaviour is accepted (`altCarry`): under `%#g` and `%#G`, when
rounding to `P` significant digits carries the exponent from `P − 1` to
`P`, so that the exponential style is chosen, C11 7.21.6.1p8 prints `P − 1`
fraction digits (`1.00e+03` for `%#.3g` of `999.5`), and glibc prints none
(`1.e+03`), the text of `%#.0e`.  Exactly those cases accept that text,
computed by our side under the same fault, and are counted.

The oracle's probes must answer exactly, and on x86-64 the x87 `long
double` and `strfromf128`, on AArch64 the binary128 `long double`, must be
present; a `U` reply to a query counts as a malformed answer, since only
specifications the oracle supports are sent.
-/

namespace HardwareFloatTest.PrintfTest

open HardwareFloatTest.LitTest Printf

/-! ## Faults -/

inductive PFault where
  | none | ulp | mode | width | case | zeroNaN
deriving DecidableEq, Repr, Inhabited

def PFault.name : PFault → String
  | .none => "none" | .ulp => "ulp" | .mode => "mode" | .width => "width" | .case => "case"
  | .zeroNaN => "zeronan"

def PFault.all : List PFault := [.ulp, .mode, .width, .case, .zeroNaN]

def PFault.ofString? (s : String) : Option PFault := (PFault.none :: PFault.all).find? (·.name == s)

/-! ## Our side -/

/-- A query: type (`d f l q`), rounding mode (`n u d z`), bit pattern, specification. -/
structure Query where
  ty : Char
  mode : Char
  bits : Nat
  cs : ConvSpec
deriving Inhabited

def hexWidth : Char → Nat
  | 'd' => 16 | 'f' => 8 | 'l' => 20 | _ => 32

def widthBits : Char → Nat
  | 'd' => 64 | 'f' => 32 | 'l' => 80 | _ => 128

/-- Flip the case of the conversion. -/
def flipCase : Conv → Conv
  | .a => .A | .A => .a | .e => .E | .E => .e | .f => .F | .F => .f | .g => .G | .G => .g

/-- Whether a pattern is an infinity or a NaN of its type (for `zeronan`;
for `l` this includes the pseudo-infinities and pseudo-NaNs). -/
def isNonFinite (ty : Char) (b : Nat) : Bool :=
  match ty with
  | 'd' => b / 2 ^ 52 % 2 ^ 11 == 2 ^ 11 - 1
  | 'f' => b / 2 ^ 23 % 2 ^ 8 == 2 ^ 8 - 1
  | 'l' => b / 2 ^ 64 % 2 ^ 15 == 2 ^ 15 - 1
  | _ => b / 2 ^ 112 % 2 ^ 15 == 2 ^ 15 - 1

/-- Our text for a query, with the fault applied. -/
def ours (fault : PFault) (q : Query) : String :=
  let rm0 := modeOf q.mode
  let rm := if fault == .mode then rm0.swapDir else rm0
  let bits := if fault == .ulp then (q.bits + 1) % 2 ^ widthBits q.ty else q.bits
  let cs := match fault with
    | .width => { q.cs with width := q.cs.width + 1 }
    | .case => { q.cs with conv := flipCase q.cs.conv }
    | _ => q.cs
  let fmt (cs : ConvSpec) : String := match q.ty with
    | 'd' => X86Float.C.formatDoubleWith rm cs (F64.ofBits (BitVec.ofNat 64 bits))
    | 'f' => X86Float.C.formatFloatWith rm cs (F32.ofBits (BitVec.ofNat 32 bits))
    | 'l' => X86Float.C.formatLongDoubleWith rm cs (X86Float.X87.Ext.ofBits (BitVec.ofNat 80 bits))
    | _ => AArch64Float.C.formatLongDoubleWith rm cs (F128.ofBits (BitVec.ofNat 128 bits))
  if fault == .zeroNaN && isNonFinite q.ty q.bits && q.cs.zero && !q.cs.minus then
    -- pad an infinity or a NaN with zeros after the sign, as for a finite number
    let t := (fmt { cs with width := 0 }).toList
    let (sg, body) := match t with
      | c :: r => if c == '-' || c == '+' || c == ' ' then ([c], r) else ([], t)
      | [] => ([], [])
    String.ofList (sg ++ List.replicate (cs.width - t.length) '0' ++ body)
  else fmt cs

/-- On an AArch64 host, `d` and `f` through the AArch64 C view. -/
def oursA64 (q : Query) : String :=
  let rm := modeOf q.mode
  match q.ty with
  | 'd' => AArch64Float.C.formatDoubleWith rm q.cs (F64.ofBits (BitVec.ofNat 64 q.bits))
  | 'f' => AArch64Float.C.formatFloatWith rm q.cs (F32.ofBits (BitVec.ofNat 32 q.bits))
  | _ => ours .none q

/-- The number a query prints, as the C view reads it. -/
def numOf (q : Query) : Num :=
  match q.ty with
  | 'd' => Num.ofBits (f := Format.binary64) (BitVec.ofNat 64 q.bits)
  | 'f' => Num.ofBits (f := Format.binary32) (BitVec.ofNat 32 q.bits)
  | 'l' => X86Float.C.longDoubleNum (X86Float.X87.Ext.ofBits (BitVec.ofNat 80 q.bits))
  | _ => Num.ofBits (f := Format.binary128) (BitVec.ofNat 128 q.bits)

/-- Whether `q` is a `%#g` or `%#G` whose rounding to `P` significant
digits carries the decimal exponent from `P − 1` to `P`. -/
def altCarry (q : Query) : Bool :=
  q.cs.alt && (q.cs.conv == .g || q.cs.conv == .G) &&
  match numOf q with
  | .fin neg m e =>
    m != 0 &&
    (let N := shift2 m (max e 0)
     let D := 2 ^ (-e).toNat
     let P : Nat := match q.cs.prec with | some 0 => 1 | some p => p | none => 6
     floorLog10 N D == (P : Int) - 1 && (sciDigits (modeOf q.mode) neg N D (P - 1)).2 == (P : Int))
  | _ => false

/-- The text glibc prints in the `altCarry` cases: `%#.0e` (`%#.0E`). -/
def altCarrySpec (cs : ConvSpec) : ConvSpec :=
  { cs with conv := if cs.conv == .G then .E else .e, prec := some 0 }

/-! ## The oracle -/

def oraclePath : System.FilePath := "tests/.lake/literals/printf-oracle"

/-- An answer: `some (some s)` for `R s`, `some none` for `U`, `none` for
anything else. -/
def parseAnswer (l : String) : Option (Option String) :=
  if l.startsWith "R " then some (some (String.ofList (l.toList.drop 2)))
  else if l == "U" then some none
  else none

def runOracle (qs : Array Query) : IO (Array (Option (Option String))) := do
  let mut out := #[]
  let chunk := 5000
  let mut i := 0
  while i < qs.size do
    let part := qs.extract i (i + chunk)
    let input := String.join (part.toList.map fun q =>
      s!"{q.ty} {q.mode} {toHex q.bits (hexWidth q.ty)} {q.cs.render}\n")
    let r ← HardwareFloatTest.outputWithInput oraclePath.toString input
    if r.exitCode != 0 then
      throw <| IO.userError s!"oracle exited with {r.exitCode}: {r.stderr}"
    let lines := r.stdout.splitOn "\n"
    let lines := if lines.getLast? == some "" then lines.dropLast else lines
    if lines.length != part.size then
      throw <| IO.userError s!"oracle returned {lines.length} lines for {part.size} queries"
    for l in lines do out := out.push (parseAnswer l)
    i := i + chunk
  return out

/-- The oracle's reply to a probe of type `t`: one line, the exit status 0. -/
def probe (t : Char) : IO (Except String String) := do
  let r ← HardwareFloatTest.outputWithInput oraclePath.toString s!"P {t} 0 x\n"
  if r.exitCode != 0 then return .error s!"probe {t}: oracle exited with {r.exitCode}: {r.stderr}"
  match r.stdout.splitOn "\n" with
  | [l, ""] => return .ok l
  | _ => return .error s!"probe {t}: malformed reply {repr r.stdout}"

/-! ## Inputs -/

def randSpec (plainOnly : Bool) (maxPrec : Nat) : Gen ConvSpec := do
  let conv ← pick #[Conv.a, .A, .e, .E, .f, .F, .g, .G]
  let prec ← do if ← coin 3 then pure none else pure (some (← rand (maxPrec + 1)))
  if plainOnly then return { conv, prec }
  let minus ← coin 4
  let plus ← coin 4
  let space ← coin 4
  let alt ← coin 4
  let zero ← coin 4
  let width ← do if ← coin 2 then pure 0 else pure ((← rand 40) + 1)
  return { minus, plus, space, alt, zero, width, prec, conv }

/-- Layout of an IEEE interchange format: exponent bits, fraction bits. -/
def ieeeLayout : Char → Nat × Nat
  | 'd' => (11, 52) | 'f' => (8, 23) | _ => (15, 112)

/-- A random encoding of every class. -/
def randValue (ty : Char) : Gen Nat := do
  let sign := (← rand 2) * 2 ^ (widthBits ty - 1)
  if ty == 'l' then
    -- x87: biased exponent, integer bit, fraction
    let k ← rand 16
    let be ← if k == 0 then pure 0 else if k == 1 then pure (2 ^ 15 - 1) else rand (2 ^ 15)
    let j ← if k ≤ 1 then rand 2 else if ← coin 16 then pure 0 else pure 1
    let fr ← if ← coin 4 then pick #[0, 1, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 62 + 1] else randBits 63
    return sign + be * 2 ^ 64 + j * 2 ^ 63 + fr
  let (e, p) := ieeeLayout ty
  let k ← rand 16
  let be ← if k == 0 then pure 0 else if k == 1 then pure (2 ^ e - 1)
    else if k < 6 then pure (2 ^ (e - 1) - 1 + (← rand 140) - 70) else rand (2 ^ e)
  let be := min be (2 ^ e - 1)
  let fr ← if ← coin 4 then pick #[0, 1, 2 ^ (p - 1), 2 ^ p - 1, 2 ^ (p - 1) + 1, 3 * 2 ^ (p - 2)]
    else randBits p
  return sign + be * 2 ^ p + fr

/-- `m · 2^-k` (and its negation) encoded in `ty` when exact, else `none`. -/
def dyadic (ty : Char) (m k : Nat) (neg : Bool) : Option Nat :=
  if m = 0 then none else
  let n := Nat.log2 m
  let (e, p) := if ty == 'l' then (15, 63) else ieeeLayout ty
  let bias := 2 ^ (e - 1) - 1
  let be : Int := (n : Int) - k + bias
  if be < 1 || n > p then none else
  let fr := (m * 2 ^ (p - n)) % 2 ^ p
  let j := if ty == 'l' then 2 ^ 63 else 0
  let width := widthBits ty
  some ((if neg then 2 ^ (width - 1) else 0) + be.toNat * 2 ^ (if ty == 'l' then 64 else p) + j + fr)

/-- Small dyadic rationals: their decimal expansions end, so many rounding
positions are ties. -/
def randDyadic (ty : Char) : Gen Nat := do
  let m ← rand (2 ^ ((← rand 20) + 1))
  let k ← rand 24
  match dyadic ty (2 * m + 1) k (← coin 2) with
  | some b => return b
  | none => randValue ty

/-- Boundary encodings of a type. -/
def boundary (ty : Char) : Array Nat := Id.run do
  let w := widthBits ty
  let s := 2 ^ (w - 1)
  let base : List Nat :=
    if ty == 'l' then
      [0, 1, 2 ^ 62, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 + 2 ^ 63, 2 ^ 64 + 2 ^ 62, 2 ^ 64 - 1,
        (2 ^ 15 - 2) * 2 ^ 64 + 2 ^ 64 - 1, (2 ^ 15 - 1) * 2 ^ 64 + 2 ^ 63,
        (2 ^ 15 - 1) * 2 ^ 64 + 2 ^ 63 + 1, (2 ^ 15 - 1) * 2 ^ 64 + 3 * 2 ^ 62,
        (2 ^ 15 - 1) * 2 ^ 64, (2 ^ 15 - 1) * 2 ^ 64 + 1, 16383 * 2 ^ 64 + 2 ^ 64 - 1,
        16383 * 2 ^ 64 + 0xf800000000000000, 16383 * 2 ^ 64 + 2 ^ 62]
    else
      let (e, p) := ieeeLayout ty
      [0, 1, 2, 2 ^ p - 1, 2 ^ p, 2 ^ (p - 1), (2 ^ e - 2) * 2 ^ p + 2 ^ p - 1, (2 ^ e - 1) * 2 ^ p,
        (2 ^ e - 1) * 2 ^ p + 2 ^ (p - 1), (2 ^ e - 1) * 2 ^ p + 1,
        (2 ^ (e - 1) - 1) * 2 ^ p, (2 ^ (e - 1) - 1) * 2 ^ p + 2 ^ p - 1,
        (2 ^ (e - 1) - 1) * 2 ^ p + 2 ^ (p - 1)]
  return (base ++ base.map (· + s)).toArray

/-- A conversion chosen for a value; `%f` of a huge x87 or binary128
value is thousands of digits, so it is rarer there. -/
def queriesFor (ty : Char) (plainOnly : Bool) (b : Nat) : Gen Query := do
  let maxPrec := if ty == 'q' || ty == 'l' then 45 else 30
  let cs ← randSpec plainOnly maxPrec
  let mode ← pick #['n', 'u', 'd', 'z']
  return { ty, mode, bits := b, cs }

/-- The fixed specifications run on every boundary encoding. -/
def fixedSpecs (plainOnly : Bool) : List ConvSpec :=
  let convs := [Conv.a, .A, .e, .E, .f, .F, .g, .G]
  let plain := convs.flatMap fun c => [{ conv := c }, { conv := c, prec := some 0 }, { conv := c, prec := some 3 }]
  if plainOnly then plain else
  plain ++ convs.flatMap fun c =>
    [{ conv := c, width := 20, zero := true, plus := true }, { conv := c, width := 20, minus := true, space := true },
     { conv := c, alt := true, prec := some 0 }, { conv := c, alt := true }]

/-! ## Running -/

structure Report where
  checks : Nat := 0
  failures : Nat := 0
  errors : Nat := 0
  unsupported : Nat := 0
  altCarry : Nat := 0
  shown : Nat := 0

/-- Whether an 80-bit pattern is a pseudo-denormal (biased exponent 0,
integer bit set). -/
def isPseudoDenormal (b : Nat) : Bool := b / 2 ^ 64 % 2 ^ 15 == 0 && b / 2 ^ 63 % 2 == 1

/-- The query sent to glibc.  glibc's decimal conversions of a
pseudo-denormal with a nonzero fraction drop the integer bit (they print
the denormal with the same fraction), unlike its `%La`; for them the equal
canonical normal (biased exponent 1, same significand) is sent instead. -/
def oracleQuery (q : Query) : Query :=
  if q.ty == 'l' && isPseudoDenormal q.bits && !(q.cs.conv == .a || q.cs.conv == .A) then
    { q with bits := q.bits + 2 ^ 64 }
  else q

def runQueries (r0 : Report) (tag : String) (fault : PFault) (a64 : Bool) (qs : Array Query) :
    IO Report := do
  let t0 ← IO.monoMsNow
  let ans ← runOracle (qs.map oracleQuery)
  let t1 ← IO.monoMsNow
  let mut r := r0
  let mut checks := 0
  let mut fails := 0
  for i in [0:qs.size] do
    let q := qs[i]!
    match ans[i]! with
    | none => r := { r with errors := r.errors + 1 }
    | some none =>
      r := { r with unsupported := r.unsupported + 1, errors := r.errors + 1 }
      if r.shown < 12 then
        IO.println s!"  UNSUPPORTED {tag}: {q.ty} {q.mode} {toHex q.bits (hexWidth q.ty)} {q.cs.render}"
        r := { r with shown := r.shown + 1 }
    | some (some s) =>
      checks := checks + 1
      let ourText (q : Query) := if a64 && fault == .none then oursA64 q else ours fault q
      let o := ourText q
      if o != s && altCarry q && s == ourText { q with cs := altCarrySpec q.cs } then
        r := { r with altCarry := r.altCarry + 1 }
      else if o != s then
        fails := fails + 1
        if r.shown < 12 then
          IO.println s!"  MISMATCH {tag}: {q.ty} {q.mode} {toHex q.bits (hexWidth q.ty)} {q.cs.render}: ours \"{o}\", glibc \"{s}\""
          r := { r with shown := r.shown + 1 }
  let t2 ← IO.monoMsNow
  IO.println s!"  {tag}: {checks} checked, {fails} failures (glibc {t1 - t0} ms, ours {t2 - t1} ms)"
  return { r with checks := r.checks + checks, failures := r.failures + fails }

def isA64Host : Bool := System.Platform.target.startsWith "aarch64"

/-- Fixed queries: `%#g` at the carry from fixed to exponential style
(`999.5`, `999.25`, `99.5`, `999999.5`, `-999.5` and `0.00099995`, which
carries but stays fixed), in every mode. -/
def handQueries : Array Query := Id.run do
  let vals : List Nat := [0x408f3c0000000000, 0x408f3a0000000000, 0x4058e00000000000,
    0x412e847f00000000, 0xc08f3c0000000000, 0x3f506218230c7483]
  let specs : List String := ["%#.3g", "%#+12.3G", "%#-12.3g", "%#012.3g", "%#.2g", "%#g", "%#.4g",
    "%.3g", "%#.3e"]
  let mut out := #[]
  for b in vals do
    for sp in specs do
      for mode in ['n', 'u', 'd', 'z'] do
        out := out.push { ty := 'd', mode, bits := b, cs := (ConvSpec.parse? sp).get! }
  return out

def run (full : Bool) (seed : UInt64) (fault : PFault) : IO UInt32 := do
  let n := if full then 1000000 else 50000
  IO.println s!"printtest printf {if full then "full" else "quick"} seed {seed} fault {fault.name}"
  unless ← oraclePath.pathExists do
    IO.eprintln s!"oracle {oraclePath} not found: run `make -C tests/literals`"
    return 3
  let (lProbe, qProbe) ← match ← probe 'l', ← probe 'q' with
    | .ok l, .ok q => pure (l, q)
    | .error e, _ | _, .error e => IO.eprintln s!"FAIL: {e}"; return 3
  IO.println s!"  oracle: long double x87: {lProbe}; binary128: {qProbe}"
  let lOk := lProbe == "P ok"
  let qOk := qProbe == "P strtold" || qProbe == "P strfromf128"
  for (p, ok) in [(lProbe, lOk), (qProbe, qOk)] do
    unless ok || p.startsWith "SKIP " do
      IO.eprintln s!"FAIL: unexpected probe reply {repr p}"
      return 3
  -- the native `long double` of the host must be checked
  let isX86Host := System.Platform.target.startsWith "x86_64"
  if isX86Host && !(lOk && qProbe == "P strfromf128") then
    IO.eprintln s!"FAIL: on x86-64 the x87 long double and strfromf128 are required ({lProbe}; {qProbe})"
    return 3
  if isA64Host && qProbe != "P strtold" then
    IO.eprintln s!"FAIL: on AArch64 the binary128 long double is required ({qProbe})"
    return 3
  let mut types : List Char := ['d', 'f']
  if lOk then types := types ++ ['l']
  if qOk then types := types ++ ['q']
  let plainQ := qProbe == "P strfromf128"
  let mut r : Report := {}
  r ← runQueries r "d-hand" fault isA64Host handQueries
  for ty in types do
    let plainOnly := ty == 'q' && plainQ
    let g0 := Rng.ofSeed (Rng.deriveSeed seed s!"printf-{ty}")
    -- boundary encodings under every fixed specification and mode
    let bq := (boundary ty).toList.flatMap fun b => (fixedSpecs plainOnly).flatMap fun cs =>
      ['n', 'u', 'd', 'z'].map fun mode => ({ ty, mode, bits := b, cs } : Query)
    r ← runQueries r s!"{ty}-boundary" fault isA64Host bq.toArray
    let nty := if ty == 'l' || ty == 'q' then n / 2 else n
    let (qs, g1) := (do
      let mut qs : Array Query := #[]
      for _ in [0:nty] do
        let b ← randValue ty
        qs := qs.push (← queriesFor ty plainOnly b)
      return qs : Gen (Array Query)).run g0
    r ← runQueries r s!"{ty}-random" fault isA64Host qs
    let (qs, _) := (do
      let mut qs : Array Query := #[]
      for _ in [0:nty] do
        let b ← randDyadic ty
        qs := qs.push (← queriesFor ty plainOnly b)
      return qs : Gen (Array Query)).run g1
    r ← runQueries r s!"{ty}-dyadic" fault isA64Host qs
  IO.println s!"TOTAL checked={r.checks} failures={r.failures} errors={r.errors} fault={fault.name} seed={seed}"
  if r.altCarry > 0 then IO.println s!"  %#g carries printed by glibc as %#.0e (accepted): {r.altCarry}"
  if r.unsupported > 0 then IO.println s!"  unsupported by the oracle (counted as errors): {r.unsupported}"
  if r.errors > 0 then
    IO.eprintln s!"FAIL: {r.errors} malformed oracle answers"
    return 3
  if r.checks == 0 then return 4
  if r.failures > 0 then
    IO.eprintln s!"FAIL: {r.failures} mismatches (seed {seed})"
    return 1
  IO.println "printtest printf: all checks passed"
  return 0

end HardwareFloatTest.PrintfTest
