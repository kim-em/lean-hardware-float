import X86Float
import AArch64Float.Literal.API
import HardwareFloatTest.Rng
import HardwareFloatTest.Hex
import HardwareFloatTest.Fault
import HardwareFloatTest.Process
import Std.Data.HashMap

open IEEEFloat

/-!
# Literal-parsing tests against `strtod`/`strtof`

Support code for `lake -d tests exe littest` (`HardwareFloatTest.LitTestMain`):

* the interface to the C oracle `tests/literals/strtod_oracle.c`
  (built to `tests/.lake/literals/strtod-oracle`);
* an independent recogniser of C11 floating constants, used to check the
  parser's accept/reject decision and error class on every input;
* generators of hard cases (decimal and hexadecimal strings at and around
  midpoints and representable values), grammar-valid random strings and
  garbage strings;
* the AArch64 parsers (`AArch64Float.F64/F32.ofCLiteralWith?`,
  `ofSignedLiteral?`) against the x86 ones (`a64Expected`): the same bits
  and flags, except the underflow flag of tininess before rounding;
* the specification-versus-implementation cross-check (`ofDecimal` as
  `roundBits` on the exact rational against `LitConv.ofDecimalImpl`);
* fault injection (`--fault`): the variant is applied to every result of
  the library's conversion before it is compared;
* generators reused by the conversion timing of `lake -d tests exe litbench`.
-/

open X86Float

namespace HardwareFloatTest.LitTest

/-! ## Random generation -/

abbrev Gen := StateM Rng

def rand (n : Nat) : Gen Nat := modifyGet fun g => g.below n

/-- True with probability `1/k`. -/
def coin (k : Nat := 2) : Gen Bool := return (← rand k) == 0

def pick {α : Type} [Inhabited α] (xs : Array α) : Gen α := return xs[← rand xs.size]!

/-- A uniformly random integer in `[lo, hi]`. -/
def randInt (lo hi : Int) : Gen Int := do
  return lo + (← rand (hi - lo + 1).toNat)

/-- A random natural below `2^w` (any `w`). -/
def randBits (w : Nat) : Gen Nat := do
  let mut acc := 0
  let mut k := 0
  while k < w do
    let x ← modifyGet fun g => g.next
    acc := acc * 2 ^ 64 + x.toNat
    k := k + 64
  return acc % 2 ^ w

def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

def decDigitChar (d : Nat) : Char := Char.ofNat (48 + d)

def randDigits (hex : Bool) (n : Nat) : Gen String := do
  let mut cs : Array Char := #[]
  for _ in [0:n] do
    let d ← rand (if hex then 16 else 10)
    let c := if hex then hexDigit d else decDigitChar d
    cs := cs.push (if hex && (← coin 3) then c.toUpper else c)
  return String.ofList cs.toList

/-! ## Formats as bit layouts (test-side, independent of the library) -/

structure Fmt where
  ebits : Nat
  p : Nat
  /-- Oracle type letter: `d` (strtod) or `f` (strtof). -/
  ty : Char
deriving Inhabited

def F64f : Fmt := ⟨11, 53, 'd'⟩
def F32f : Fmt := ⟨8, 24, 'f'⟩

namespace Fmt
def fb (f : Fmt) : Nat := f.p - 1
def bias (f : Fmt) : Int := 2 ^ (f.ebits - 1) - 1
/-- Largest finite positive pattern. -/
def maxFinite (f : Fmt) : Nat := (2 ^ f.ebits - 1) * 2 ^ f.fb - 1
/-- Value `m · 2^q` of a positive pattern `b ≤ maxFinite + 1` (the pattern
`maxFinite + 1`, infinity, is read as `2^(emax+1)`). -/
def val (f : Fmt) (b : Nat) : Nat × Int :=
  let e := b / 2 ^ f.fb
  let fr := b % 2 ^ f.fb
  if e = 0 then (fr, 1 - f.bias - f.fb) else (fr + 2 ^ f.fb, (e : Int) - f.bias - f.fb)
/-- A random positive finite pattern, biased towards the edges. -/
def randPattern (f : Fmt) : Gen Nat := do
  match ← rand 10 with
  | 0 => return ← rand (2 ^ f.fb)                       -- subnormal
  | 1 => return 2 ^ f.fb + (← rand 4) - 2               -- around the smallest normal
  | 2 => return f.maxFinite - (← rand 4)                -- near overflow
  | 3 => return ← rand 8                                -- tiny subnormals
  | _ => return ← rand (f.maxFinite + 1)
end Fmt

/-- Strip factors of two: `n · 2^k` with `n` odd (or zero). -/
partial def normOdd (n : Nat) (k : Int) : Nat × Int :=
  if n = 0 then (0, 0) else if n % 2 = 0 then normOdd (n / 2) (k + 1) else (n, k)

/-- The midpoint of patterns `b` and `b + 1`, as `n · 2^k`. -/
def midpoint (f : Fmt) (b : Nat) : Nat × Int :=
  let (m1, q1) := f.val b
  let (m2, q2) := f.val (b + 1)
  let q := min q1 q2
  normOdd (m1 * 2 ^ (q1 - q).toNat + m2 * 2 ^ (q2 - q).toNat) (q - 1)

/-- `n · 2^k` as `d · 10^x`, exactly. -/
def toDec (n : Nat) (k : Int) : Nat × Int :=
  if k ≥ 0 then (n * 2 ^ k.toNat, 0) else (n * 5 ^ (-k).toNat, k)

/-- The decimal digits of `n`, exactly `w` of them with leading zeros if
`w ≠ 0` (then `n < 10^w`).  By halving, so that numbers of thousands of
digits (the exact expansions at the x87 format) convert quickly. -/
partial def decStrAux (n w : Nat) : String :=
  if (w == 0 && n < 10 ^ 18) || (w != 0 && w ≤ 18) then
    let s := toString n
    if w == 0 then s else zeros (w - s.length) ++ s
  else
    let k := (if w == 0 then n.log2 * 3 / 10 + 1 else w) / 2
    let p := 10 ^ k
    decStrAux (n / p) (if w == 0 then 0 else w - k) ++ decStrAux (n % p) k

/-- `toString n`, by halving. -/
def decStr (n : Nat) : String := decStrAux n 0

def numDigits (d : Nat) : Nat := (decStr d).length

/-! ## Rendering -/

def expStr (letter : Char) (x : Int) : Gen String := do
  let sign ← if x < 0 then pure "-" else do if ← coin 3 then pure "+" else pure ""
  let pad ← if ← coin 8 then pure (zeros (← rand 4)) else pure ""
  return s!"{letter}{sign}{pad}{x.natAbs}"

/-- A decimal C constant (no suffix) for `d · 10^x`, in a random style. -/
def renderDec (d : Nat) (x : Int) : Gen String := do
  let cs := (decStr d).toList
  let L := cs.length
  let letter ← if ← coin 4 then pure 'E' else pure 'e'
  let lead ← if ← coin 10 then pure (zeros (1 + (← rand 3))) else pure ""
  let sci : Gen String := do
    return s!"{lead}{String.ofList (cs.take 1)}.{String.ofList (cs.drop 1)}{← expStr letter (x + L - 1)}"
  match ← rand 4 with
  | 0 => sci
  | 1 => return s!"{lead}{String.ofList cs}{← expStr letter x}"
  | 2 =>
    if x < 0 ∧ (-x) ≤ 1200 then
      let t := (-x).toNat
      if t ≥ L then
        let z := if ← coin 2 then "0" else ""
        return s!"{z}.{zeros (t - L)}{String.ofList cs}"
      else
        return s!"{lead}{String.ofList (cs.take (L - t))}.{String.ofList (cs.drop (L - t))}"
    else if 0 ≤ x ∧ x ≤ 40 then
      return s!"{lead}{String.ofList cs}{zeros x.toNat}."
    else sci
  | _ => return s!"{lead}0.{String.ofList cs}{← expStr letter (x + L)}"

/-- A hexadecimal C constant (no suffix) for `n · 2^k`, in a random style. -/
def renderHex (n : Nat) (k : Int) : Gen String := do
  let hs0 := (toHex n).toList
  let hs := if ← coin 3 then hs0.map Char.toUpper else hs0
  let L := hs.length
  let x := if ← coin 3 then "X" else "x"
  let p ← if ← coin 3 then pure 'P' else pure 'p'
  match ← rand 4 with
  | 0 => return s!"0{x}{String.ofList hs}{← expStr p k}"
  | 1 => return s!"0{x}{String.ofList (hs.take 1)}.{String.ofList (hs.drop 1)}{← expStr p (k + 4 * (L - 1))}"
  | 2 => return s!"0{x}.{String.ofList hs}{← expStr p (k + 4 * L)}"
  | _ => return s!"0{x}{zeros (← rand 3)}{String.ofList hs}.{← expStr p k}"

/-! ## The independent recogniser -/

/-- Expected outcome class of an input. -/
inductive Cls where
  | dbl | flt | long | bad
deriving BEq, Repr, Inhabited

instance : ToString Cls := ⟨fun c => match c with
  | .dbl => "double" | .flt => "float" | .long => "longDouble" | .bad => "syntax"⟩

def isDecC (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isHexC (c : Char) : Bool := isDecC c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- C11 6.4.4.2, written independently of `IEEEFloat.Parse`. -/
def indep (s : String) : Cls :=
  let cs := s.toList
  let (hex, body) := match cs with
    | '0' :: c :: r => if c == 'x' || c == 'X' then (true, r) else (false, cs)
    | _ => (false, cs)
  let dig := if hex then isHexC else isDecC
  let ip := body.takeWhile dig
  let r := body.drop ip.length
  let (dot, fp, r) := match r with
    | '.' :: r' => let fp := r'.takeWhile dig; (true, fp, r'.drop fp.length)
    | _ => (false, [], r)
  if ip.isEmpty && fp.isEmpty then .bad else
  let isExpL (c : Char) : Bool := if hex then c == 'p' || c == 'P' else c == 'e' || c == 'E'
  -- `some (hasExp, rest)`, or `none` for a malformed exponent
  let ex : Option (Bool × List Char) := match r with
    | c :: r' =>
      if isExpL c then
        let r'' := match r' with
          | '+' :: t => t
          | '-' :: t => t
          | t => t
        let ds := r''.takeWhile isDecC
        if ds.isEmpty then none else some (true, r''.drop ds.length)
      else some (false, r)
    | [] => some (false, [])
  match ex with
  | none => .bad
  | some (hasExp, rest) =>
    if hex && !hasExp then .bad
    else if !hex && !dot && !hasExp then .bad
    else match rest with
      | [] => .dbl
      | [c] => if c == 'f' || c == 'F' then .flt else if c == 'l' || c == 'L' then .long else .bad
      | _ => .bad

/-! ## The oracle -/

def oraclePath : System.FilePath := "tests/.lake/literals/strtod-oracle"

structure Query where
  ty : Char
  mode : Char
  s : String
deriving Inhabited

structure Answer where
  bits : Nat
  consumed : Nat
  len : Nat
  flags : Nat
  erange : Bool
deriving Inhabited

def parseAnswer (line : String) : Option Answer :=
  match line.splitOn " " with
  | ["R", b, c, l, f, e] => do
    return ⟨← ofHex? b, ← c.toNat?, ← l.toNat?, ← ofHex? f, e == "1"⟩
  | _ => none

/-- Run queries through the oracle, in chunks. -/
def runOracle (qs : Array Query) : IO (Array Answer) := do
  let mut out : Array Answer := #[]
  let chunk := 20000
  let mut i := 0
  while i < qs.size do
    let part := qs.extract i (i + chunk)
    let input := String.join (part.toList.map fun q => s!"{q.ty} {q.mode} {q.s}\n")
    let r ← HardwareFloatTest.outputWithInput oraclePath.toString input
    if r.exitCode != 0 then
      throw <| IO.userError s!"oracle exited with {r.exitCode}: {r.stderr}"
    let lines := (r.stdout.splitOn "\n").filter (· ≠ "")
    if lines.length != part.size then
      throw <| IO.userError s!"oracle returned {lines.length} lines for {part.size} queries"
    for l in lines do
      match parseAnswer l with
      | some a => out := out.push a
      | none => throw <| IO.userError s!"bad oracle line: {l}"
    i := i + chunk
  return out

/-- Equality of `Except` results (`Except` has no `BEq` instance). -/
def exEq {ε α : Type} [DecidableEq ε] [DecidableEq α] : Except ε α → Except ε α → Bool
  | .ok a, .ok b => decide (a = b)
  | .error a, .error b => decide (a = b)
  | _, _ => false

/-! ## Rounding modes -/

def modeOf : Char → RoundingMode
  | 'u' => .up
  | 'd' => .down
  | 'z' => .towardZero
  | _ => .nearestEven

def allModes : List Char := ['n', 'u', 'd', 'z']

/-! ## Cases and the comparison pipeline -/

structure Case where
  s : String
  modes : List Char
  /-- Category, for reporting. -/
  tag : String
  /-- A hand-written or generator-known expected class, checked in
  addition to the independent recogniser. -/
  expect : Option Cls := none

/-- Our class for an input (from the nearest-mode conversion). -/
def oursCls (s : String) : Except String Cls :=
  match ofCLiteral s with
  | .ok (.double _ _) => .ok .dbl
  | .ok (.float _ _) => .ok .flt
  | .error .longDouble => .ok .long
  | .error (.syntax _) => .ok .bad
  | .error e => .error s!"unexpected error {repr e}"

/-- Flag bits as reported by the oracle: OE = 8, UE = 0x10, PE = 0x20. -/
def flagNat (fl : Flags) : Nat := (IEEEFloat.Flags.toNat fl)

/-- What the AArch64 parser must return on `s` when the x86 one returns
`(b, fl)`: the same bits and flags, with underflow also raised for an
inexact result of the smallest normal magnitude whose exact value is below
it (tininess before rounding).  No other result can come from a value
below `2^emin` without being tiny after rounding as well. -/
def a64Expected (f : Format) (s : String) (b : Bits f) (fl : Flags) : Bits f × Flags :=
  -- the exact value is only built for a result of the smallest normal magnitude
  let extra :=
    if fl.precision && !fl.overflow && b.bexp == 1 && b.frac == 0 then
      match parseSigned s with
      | .ok (_, l) => isTinyBefore f l.value
      | .error _ => false
    else false
  (b, { fl with underflow := fl.underflow || extra })

def a64Expected64 (s : String) (b : IEEEFloat.F64) (fl : Flags) : IEEEFloat.F64 × Flags :=
  let e := a64Expected F64.fmt s b.toBits fl; (.ofBits e.1, e.2)

def a64Expected32 (s : String) (b : IEEEFloat.F32) (fl : Flags) : IEEEFloat.F32 × Flags :=
  let e := a64Expected F32.fmt s b.toBits fl; (.ofBits e.1, e.2)

structure Report where
  checks : Nat := 0
  failures : Nat := 0
  printed : Nat := 0
  /-- Disagreements on overflow / underflow / inexact (counted, enforced
  only for the bits in `enforcedFlags`). -/
  flagDiff : Array Nat := #[0, 0, 0]
  flagExamples : Array String := #[]
  perTag : Std.HashMap String Nat := {}

/-- Flags compared against glibc and enforced (see tests/ORACLES.md). -/
def enforcedFlags : Nat := 0x08 ||| 0x10 ||| 0x20

def Report.fail (r : Report) (msg : String) : IO Report := do
  if r.printed < 40 then IO.eprintln s!"MISMATCH {msg}"
  return { r with failures := r.failures + 1, printed := r.printed + 1 }

def Report.check (r : Report) (tag : String) : Report :=
  { r with checks := r.checks + 1, perTag := r.perTag.insert tag (r.perTag.getD tag 0 + 1) }

/-- An accepted input waiting for the oracle. -/
structure Pending where
  c : Case
  mode : Char
  ty : Char
  bits : Nat
  flags : Nat

/-- The conversion result under test, with the fault variant `k` applied
(`ty` = `'d'` or `'f'`). -/
def faultLit (k : FaultKind) (ty : Char) (bits flags : Nat) : Nat × Nat :=
  k.applyBits (if ty == 'd' then .f64 else .f32) bits flags

/-- Run a batch of cases: class checks, typed-API checks, and the oracle. -/
def runCases (r0 : Report) (cases : Array Case) (fault : FaultKind := .none) : IO Report := do
  let mut r := r0
  let mut pend : Array Pending := #[]
  for c in cases do
    let ic := indep c.s
    match oursCls c.s with
    | .error msg => r ← r.fail s!"[{c.tag}] {repr c.s}: {msg}"
    | .ok oc =>
      r := r.check c.tag
      if oc != ic then
        r ← r.fail s!"[{c.tag}] class of {repr c.s}: parser {oc}, independent recogniser {ic}"
      if let some ex := c.expect then
        if oc != ex then r ← r.fail s!"[{c.tag}] class of {repr c.s}: parser {oc}, expected {ex}"
      if oc == .dbl || oc == .flt then
        for m in c.modes do
          let rm := modeOf m
          match ofCLiteralWith rm c.s with
          | .ok (.double b fl) =>
            if !exEq (F64.ofCLiteralWith? rm c.s) (.ok (b, fl)) then
              r ← r.fail s!"[{c.tag}] F64.ofCLiteralWith? disagrees with ofCLiteralWith on {repr c.s}"
            if !exEq (F32.ofCLiteralWith? rm c.s) (.error (.wrongType .float .double)) then
              r ← r.fail s!"[{c.tag}] F32.ofCLiteralWith? on double {repr c.s} is not wrongType"
            r := r.check "a64"
            if !exEq (AArch64Float.F64.ofCLiteralWith? rm c.s) (.ok (a64Expected64 c.s b fl)) then
              r ← r.fail s!"[{c.tag}] AArch64Float.F64.ofCLiteralWith? {repr c.s} mode {m}: {repr (AArch64Float.F64.ofCLiteralWith? rm c.s |>.toOption)}, x86 {repr (b, fl)}"
            if !exEq (AArch64Float.F32.ofCLiteralWith? rm c.s) (.error (.wrongType .float .double)) then
              r ← r.fail s!"[{c.tag}] AArch64Float.F32.ofCLiteralWith? on double {repr c.s} is not wrongType"
            let (fb, ff) := faultLit fault 'd' b.toBits.toNat (flagNat fl)
            pend := pend.push ⟨c, m, 'd', fb, ff⟩
          | .ok (.float b fl) =>
            if !exEq (F32.ofCLiteralWith? rm c.s) (.ok (b, fl)) then
              r ← r.fail s!"[{c.tag}] F32.ofCLiteralWith? disagrees with ofCLiteralWith on {repr c.s}"
            if !exEq (F64.ofCLiteralWith? rm c.s) (.error (.wrongType .double .float)) then
              r ← r.fail s!"[{c.tag}] F64.ofCLiteralWith? on float {repr c.s} is not wrongType"
            r := r.check "a64"
            if !exEq (AArch64Float.F32.ofCLiteralWith? rm c.s) (.ok (a64Expected32 c.s b fl)) then
              r ← r.fail s!"[{c.tag}] AArch64Float.F32.ofCLiteralWith? {repr c.s} mode {m}: {repr (AArch64Float.F32.ofCLiteralWith? rm c.s |>.toOption)}, x86 {repr (b, fl)}"
            if !exEq (AArch64Float.F64.ofCLiteralWith? rm c.s) (.error (.wrongType .double .float)) then
              r ← r.fail s!"[{c.tag}] AArch64Float.F64.ofCLiteralWith? on float {repr c.s} is not wrongType"
            let (fb, ff) := faultLit fault 'f' b.toBits.toNat (flagNat fl)
            pend := pend.push ⟨c, m, 'f', fb, ff⟩
          | .error e => r ← r.fail s!"[{c.tag}] {repr c.s} mode {m}: {repr e} (accepted in nearest)"
  let qs := pend.map fun p =>
    let s := if p.ty == 'f' then String.ofList (p.c.s.toList.dropLast) else p.c.s
    ({ ty := p.ty, mode := p.mode, s } : Query)
  let ans ← runOracle qs
  for h : i in [0:pend.size] do
    let p := pend[i]
    let a := ans[i]!
    let q := qs[i]!
    let w := if p.ty == 'd' then 16 else 8
    r := r.check s!"{p.c.tag}/oracle"
    if a.consumed != a.len then
      r ← r.fail s!"[{p.c.tag}] {repr p.c.s}: accepted, but str{if p.ty == 'd' then "tod" else "tof"} consumed {a.consumed} of {a.len} characters of {repr q.s}"
    else if a.bits != p.bits then
      r ← r.fail s!"[{p.c.tag}] {repr p.c.s} mode {p.mode}: ours {toHex p.bits w}, str{if p.ty == 'd' then "tod" else "tof"} {toHex a.bits w}"
    else
      let diff := (p.flags ^^^ a.flags) &&& 0x38
      if diff != 0 then
        let fd := r.flagDiff
        let fd := if diff &&& 8 != 0 then fd.modify 0 (· + 1) else fd
        let fd := if diff &&& 0x10 != 0 then fd.modify 1 (· + 1) else fd
        let fd := if diff &&& 0x20 != 0 then fd.modify 2 (· + 1) else fd
        let ex := if r.flagExamples.size < 12 then
            r.flagExamples.push s!"{repr p.c.s} mode {p.mode} bits {toHex p.bits w}: ours {toHex p.flags 2}, glibc {toHex a.flags 2}"
          else r.flagExamples
        r := { r with flagDiff := fd, flagExamples := ex }
        if diff &&& enforcedFlags != 0 then
          r ← r.fail s!"[{p.c.tag}] {repr p.c.s} mode {p.mode}: flags ours {toHex p.flags 2}, glibc {toHex a.flags 2} (bits {toHex p.bits w})"
  return r

/-! ## Case generators -/

/-- Directed modes for a random subset (one case in `k`). -/
def modesFor (k : Nat) : Gen (List Char) := do
  if ← coin k then return allModes else return ['n']

/-- Decimal variants of `d · 10^x`: exact, truncations, ±1 in the last
digit, and appended `0…01`. -/
def decVariants (d : Nat) (x : Int) : Gen (Array (Nat × Int)) := do
  let L := numDigits d
  let mut vs : Array (Nat × Int) := #[(d, x), (d + 1, x)]
  if d > 1 then vs := vs.push (d - 1, x)
  for n in [17, 20, 40, 100, 400, 800] do
    if n < L then
      let t := d / 10 ^ (L - n)
      vs := vs.push (t, x + (L - n : Nat))
      vs := vs.push (t + 1, x + (L - n : Nat))
  let j := 1 + (← rand 30)
  vs := vs.push (d * 10 ^ j + 1, x - j)
  if d > 0 then vs := vs.push (d * 10 ^ j - 1, x - j)
  return vs

/-- Midpoint and representable-value cases for format `f`. -/
def genNearValues (f : Fmt) (count : Nat) : Gen (Array Case) := do
  let mut out : Array Case := #[]
  let fixed := #[0, 1, 2 ^ f.fb - 1, 2 ^ f.fb, f.maxFinite - 1, f.maxFinite]
  for i in [0:count] do
    let b ← if i < fixed.size then pure fixed[i]! else f.randPattern
    -- midpoints
    let (n, k) := midpoint f b
    let (d, x) := toDec n k
    let ms ← modesFor 4
    for (d', x') in ← decVariants d x do
      if d' = 0 then continue
      let s ← renderDec d' x'
      let sfx ← if f.ty == 'f' then pick #["f", "F"] else pure ""
      out := out.push { s := s ++ sfx, modes := ms, tag := s!"{f.ty}-mid-dec", expect := if f.ty == 'f' then some .flt else some .dbl }
      -- the same digits for the other type, too
      if f.ty == 'f' then out := out.push { s, modes := ['n'], tag := "f-mid-dec-as-double", expect := some .dbl }
    -- representable values (boundaries for the directed modes)
    if b > 0 then
      let (m, q) := f.val b
      let (n, k) := normOdd m q
      let (d, x) := toDec n k
      let ms ← modesFor 2
      for (d', x') in ← decVariants d x do
        if d' = 0 then continue
        let s ← renderDec d' x'
        let sfx ← if f.ty == 'f' then pick #["f", "F"] else pure ""
        out := out.push { s := s ++ sfx, modes := ms, tag := s!"{f.ty}-exact-dec" }
    -- hexadecimal: the value, the midpoint, and extra trailing digits
    let (n, k) := midpoint f b
    let (m, q) := f.val b
    let j := 1 + (← rand 20)
    let hvs : Array (Nat × Int) := #[(n, k), (n * 16 ^ j + 1, k - 4 * j), (n * 16 ^ j - 1, k - 4 * j),
      (if m = 0 then 1 else m, q)]
    let ms ← modesFor 3
    for (n', k') in hvs do
      let s ← renderHex n' k'
      let sfx ← if f.ty == 'f' then pick #["f", "F"] else pure ""
      out := out.push { s := s ++ sfx, modes := ms, tag := s!"{f.ty}-hex" }
  return out

/-- Grammar-valid random strings, with their known class. -/
def genValid : Gen (String × Cls) := do
  let hex ← coin 4
  let (sfx, cls) ← pick #[("", Cls.dbl), ("", .dbl), ("", .dbl), ("f", .flt), ("F", .flt), ("l", .long), ("L", .long)]
  let isF := sfx == "f" || sfx == "F"
  let len : Gen Nat := do
    match ← rand 8 with
    | 0 => return 1 + (← rand 60)
    | 1 => return 1 + (← rand 300)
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
      | 0 => randInt (-10 ^ (1 + (← rand 13))) (10 ^ (1 + (← rand 13)))
      | 1 => randInt (-30) 30
      | _ =>
        if hex then (if isF then randInt (-160) 135 else randInt (-1090) 1035)
        else (if isF then randInt (-50) 42 else randInt (-335) 315)
    let x := if hex then t - 4 * ilen else t - ilen
    let letter ← if hex then pick #['p', 'P'] else pick #['e', 'E']
    expStr letter x
  let pre ← if hex then pick #["0x", "0X"] else pure ""
  return (pre ++ body ++ ex ++ sfx, cls)

/-- Garbage over a small alphabet. -/
def genGarbage : Gen String := do
  let alphabet := "0123456789.eEpPxX+-fFlLab".toList.toArray
  let n ← rand 11
  let mut cs : Array Char := #[]
  for _ in [0:n] do
    -- bias towards digits and the leading `0x`
    let c ← if ← coin 3 then pick "0123456789".toList.toArray else pick alphabet
    cs := cs.push c
  let s := String.ofList cs.toList
  if ← coin 4 then return "0x" ++ s else return s

/-! ## Hand-written cases -/

/-- Accepted inputs with extreme or boundary values (compared against
`strtod`/`strtof` in all four modes). -/
def extremes : Array String :=
  #["1e-400", "1e400", "1e999999999999", "1e-999999999999", "0e999999999", "0e-999999999",
    "0.0e99999999999999999999999", "0.e-99999999999999999999999", "4.9e-324", "5e-324",
    "2.4703282292062327e-324", "2.4703282292062328e-324",
    "2.4703282292062327208828439643411068618252990130716238221279284125033775364e-324",
    "2.4703282292062327208828439643411068618252990130716238221279284125033775363e-324",
    "1.7976931348623157e308", "1.7976931348623158e308", "1.797693134862315807e308",
    "1.7976931348623158079e308",
    "1.7976931348623158079372897140530341507993413271003782693617377898044496829276475094664e308",
    "1.7976931348623158079372897140530341507993413271003782693617377898044496829276475094663e308",
    "2.2250738585072011e-308", "2.2250738585072012e-308", "2.2250738585072014e-308",
    "2.2250738585072009e-308", "2.225073858507201136057409796709131975934819546351645648e-308",
    "0x1p-1075", "0x1p-1074", "0x1p-1076", "0x1.0000000000001p-1075", "0x1.8p-1075",
    "0x1p1024", "0x1p1023", "0x1.fffffffffffff8p1023", "0x1.fffffffffffff7ffffp1023",
    "0x1.fffffffffffffp1023", "0x.0000000000001p-1022", "0x1p-1022", "0x0.fffffffffffff8p-1022",
    "0x0.fffffffffffff7fffffp-1022",
    -- tininess after rounding: just below the smallest normal
    "0x1.fffffffffffffep-1023", "0x1.fffffffffffff8p-1023", "0x1.fffffffffffff7p-1023",
    "0x1.fffffffffffff9p-1023", "0x1.fffffffffffff1p-1023", "0x1.ffffffffffffffp-1023",
    "2.2250738585072013e-308", "0x1.ffffffp-127f", "0x1.fffffe8p-127f", "0x1.fffffe7p-127f", "0x1p-99999999999999", "0x1p99999999999999",
    "0x0p99999999999999",
    "0." ++ zeros 400 ++ "1e+400", "0." ++ zeros 5000 ++ "1e5000", "1" ++ zeros 5000 ++ "e-5000",
    "0." ++ zeros 330 ++ "1e+10", "0x" ++ zeros 300 ++ "1p0", "0x0." ++ zeros 300 ++ "1p1200",
    "1e-99999", "1e99999", "123456789012345678901234567890e-99999", "9e-325", "3e-324",
    "1" ++ zeros 400 ++ "e-400", "1" ++ zeros 400 ++ ".e-709", "9" ++ zeros 1000 ++ "e-1333",
    "0.1", "1.", ".5", "0.", "0.0", "00.00e00", "0x0p0", "0x.8p1", "0x1.p0", "1e0", "1E+0",
    "123456789012345678901234567890", "1.0e-05", "1e+0005",
    -- binary32 (strtof)
    "1e-46f", "1.4e-45f", "1.401298464324817e-45f", "7.006492321624085e-46f",
    "7.00649232162408535461864791644958065640130970938257885878534141944895541342930300743319094181060791015625e-46f",
    "7.00649232162408535461864791644958065640130970938257885878534141944895541342930300743319094181060791015624e-46f",
    "7.00649232162408535461864791644958065640130970938257885878534141944895541342930300743319094181060791015626e-46F",
    "3.4028234663852886e38f", "3.4028235677973366e38f", "3.40282356779733661637539395458142568448e38f",
    "3.40282356779733661637539395458142568447e38f", "3.40282356779733661637539395458142568449e38F",
    "0x1.fffffeP127f", "0x1.ffffffp127f", "0x1.fffffefffffffp127f", "0x1p-150f", "0x1p-149f",
    "0x1.000001p-150f", "0x1p128f", "1e39f", "1e-50F", "0x1.000001p0f", "0x1.000003p0F",
    "1.00000005960464477539062499f", "1.000000059604644775390625f", "1.00000005960464477539062501f",
    "1.17549435e-38f", "1.1754942e-38f", "1.17549428e-38f", "0.1f", "1e999999999999f",
    "1e-999999999999f", "0e0f", "0x0p0F",
    -- double rounding traps: binary32 midpoints that are not binary64 midpoints
    "1.0000000596046448f", "1.00000005960464478f", "0x1.0000010000000001p0f",
    "0x1.00000fffffffffffp0f", "0x1.0000010000000000000000001p0f"]

/-- Inputs the parser must reject, with the expected error class. -/
def rejects : Array (String × Cls) :=
  #[("1", .bad), ("0x1.0", .bad), ("1e", .bad), (".e1", .bad), ("+1.0", .bad), ("-1.0", .bad),
    ("1.0ff", .bad), ("0x1p", .bad), ("0x.p1", .bad), ("", .bad), (".", .bad), (" 1.0", .bad),
    ("1.0 ", .bad), ("1..0", .bad), ("1e+", .bad), ("1e-", .bad), ("0x", .bad), ("0X", .bad),
    ("inf", .bad), ("nan", .bad), ("INF", .bad), ("Infinity", .bad), ("NaN", .bad),
    ("1.0d", .bad), ("1,0", .bad), ("1e1.5", .bad), ("0x1.8e3", .bad), ("0x1g", .bad),
    ("0x1gp0", .bad), ("1.0fl", .bad), ("1.0lf", .bad), ("1.0LL", .bad), ("1.0ll", .bad),
    ("e1", .bad), ("E1", .bad), ("1e--1", .bad), ("1e+-1", .bad), ("0x1p+", .bad),
    ("0xp0", .bad), ("0x1pp0", .bad), ("1.0e5e5", .bad), ("0b1.0", .bad), ("00x1p0", .bad),
    ("0x1P-1f ", .bad), ("1f", .bad), ("1F", .bad), ("0x1f", .bad), ("0x1", .bad), ("1l", .bad),
    ("١.٠", .bad), ("1.0\t", .bad), ("\t1.0", .bad), ("0x1.0p1.0", .bad), ("1.0e", .bad),
    ("1.0e+f", .bad), ("1.0ef", .bad), ("0x1pf", .bad), ("1.0p1", .bad), ("1e0x1", .bad),
    ("0x1e1", .bad), ("1.0_0", .bad), ("1'000.0", .bad), ("1.0f16", .bad), ("1.0df", .bad),
    ("1.0dd", .bad), ("1.0DL", .bad), ("1.0e1f1", .bad), ("0x1p1p1", .bad), ("1.0.", .bad),
    (".1.", .bad), ("0x.", .bad), ("0x.p", .bad), ("x1p0", .bad), ("0x1p0x", .bad),
    ("1.0\n", .bad), ("１.０", .bad),
    ("1.0l", .long), ("1.0L", .long), ("1e5L", .long), ("0x1p0l", .long), (".5L", .long),
    ("1.l", .long), ("0X1.8P-3L", .long), ("1e999999999999l", .long)]

/-! ## Signed literals -/

/-- `ofSignedLiteral?` against `strtod`/`strtof` (which accept a sign). -/
def signedCases : Array String :=
  #["-1.5", "+1.5", "-0.0", "+0.0", "-0x1p-1074", "-1e400", "-1e-400", "-4.9e-324", "-0.1",
    "+0x1.fffffffffffffp1023", "-1.7976931348623158e308"]

def signedRejects : Array String :=
  #["--1.5", "- 1.5", "+-1.5", "-+1.5", "-", "+", "-inf", "-1", " -1.5", "-1.5 ", "-1.5f", "-1.5l"]

def runSigned (r0 : Report) (fault : FaultKind := .none) : IO Report := do
  let mut r := r0
  let mut qs : Array Query := #[]
  let mut ours : Array (String × Char × Nat) := #[]
  for s in signedCases do
    r := r.check "a64-signed"
    match F64.ofSignedLiteral? s, AArch64Float.F64.ofSignedLiteral? s with
    | .ok (b, fl), a => if !exEq a (.ok (a64Expected64 s b fl)) then
        r ← r.fail s!"[a64-signed] AArch64Float.F64.ofSignedLiteral? {repr s}: {repr a.toOption}, x86 {repr (b, fl)}"
    | .error e, a => if !exEq a (.error e) then
        r ← r.fail s!"[a64-signed] AArch64Float.F64.ofSignedLiteral? {repr s} accepted"
    match AArch64Float.F32.ofSignedLiteral? (s ++ "f"), F32.ofSignedLiteral? (s ++ "f") with
    | a, .ok (b, fl) => if !exEq a (.ok (a64Expected32 (s ++ "f") b fl)) then
        r ← r.fail s!"[a64-signed] AArch64Float.F32.ofSignedLiteral? {repr (s ++ "f")}: {repr a.toOption}, x86 {repr (b, fl)}"
    | a, .error e => if !exEq a (.error e) then
        r ← r.fail s!"[a64-signed] AArch64Float.F32.ofSignedLiteral? {repr (s ++ "f")} accepted"
    match F64.ofSignedLiteral? s with
    | .ok (b, fl) =>
      qs := qs.push ⟨'d', 'n', s⟩; ours := ours.push (s, 'd', (faultLit fault 'd' b.toBits.toNat (IEEEFloat.Flags.toNat fl)).1)
    | .error e => r ← r.fail s!"[signed] F64.ofSignedLiteral? {repr s}: {repr e}"
    let sf := s ++ "f"
    match F32.ofSignedLiteral? sf with
    | .ok (b, fl) =>
      qs := qs.push ⟨'f', 'n', s⟩; ours := ours.push (sf, 'f', (faultLit fault 'f' b.toBits.toNat (IEEEFloat.Flags.toNat fl)).1)
    | .error e => r ← r.fail s!"[signed] F32.ofSignedLiteral? {repr sf}: {repr e}"
  let ans ← runOracle qs
  for h : i in [0:ours.size] do
    let (s, ty, b) := ours[i]
    let a := ans[i]!
    r := r.check "signed"
    if a.consumed != a.len || a.bits != b then
      r ← r.fail s!"[signed] {repr s}: ours {toHex b}, oracle {toHex a.bits} (consumed {a.consumed}/{a.len})"
  for s in signedRejects do
    r := r.check "signed-reject"
    let wantF64Wrong := s == "-1.5f" || s == "-1.5l"
    match F64.ofSignedLiteral? s with
    | .ok _ => r ← r.fail s!"[signed] F64.ofSignedLiteral? accepted {repr s}"
    | .error (.wrongType _ _) =>
      if !wantF64Wrong then r ← r.fail s!"[signed] F64.ofSignedLiteral? {repr s}: unexpected wrongType"
    | .error _ =>
      if wantF64Wrong then
        r ← r.fail s!"[signed] F64.ofSignedLiteral? {repr s}: expected wrongType"
  -- typed entry points on the other type
  r := r.check "typed"
  if !exEq (F64.ofCLiteral? "1.0f") (.error (.wrongType .double .float)) then
    r ← r.fail "[typed] F64.ofCLiteral? \"1.0f\" is not wrongType .double .float"
  if !exEq (F32.ofCLiteral? "1.0") (.error (.wrongType .float .double)) then
    r ← r.fail "[typed] F32.ofCLiteral? \"1.0\" is not wrongType .float .double"
  if !exEq (F64.ofCLiteral? "1.0l") (.error (.wrongType .double .longDouble)) then
    r ← r.fail "[typed] F64.ofCLiteral? \"1.0l\" is not wrongType .double .longDouble"
  if !exEq (F32.ofCLiteral? "1.0L") (.error (.wrongType .float .longDouble)) then
    r ← r.fail "[typed] F32.ofCLiteral? \"1.0L\" is not wrongType .float .longDouble"
  -- tininess: just below 2^-1022, rounding up to it; tiny before rounding only
  r := r.check "a64-tiny"
  let s := "0x1.fffffffffffff8p-1023"
  if !exEq (F64.ofCLiteral? s) (.ok (.ofBits 0x0010000000000000#64, { precision := true })) ||
      !exEq (AArch64Float.F64.ofCLiteral? s)
        (.ok (.ofBits 0x0010000000000000#64, { precision := true, underflow := true })) then
    r ← r.fail s!"[a64-tiny] {repr s}: x86 {repr (F64.ofCLiteral? s).toOption}, A64 {repr (AArch64Float.F64.ofCLiteral? s).toOption}"
  for (s, want64, want32) in [("1.0f", some CType.float, none), ("1.0", none, some CType.double),
      ("1.0L", some .longDouble, some .longDouble), ("-1.5l", some .longDouble, some .longDouble)] do
    r := r.check "a64-typed"
    if let some got := want64 then
      if !exEq (AArch64Float.F64.ofSignedLiteral? s) (.error (.wrongType .double got)) then
        r ← r.fail s!"[a64-typed] AArch64Float.F64.ofSignedLiteral? {repr s} is not wrongType .double {repr got}"
    if let some got := want32 then
      if !exEq (AArch64Float.F32.ofSignedLiteral? s) (.error (.wrongType .float got)) then
        r ← r.fail s!"[a64-typed] AArch64Float.F32.ofSignedLiteral? {repr s} is not wrongType .float {repr got}"
  return r

/-! ## Specification against implementation -/

def specModes : List RoundingMode := [.nearestEven, .nearestAway, .up, .down, .towardZero, .odd]

/-- `(m, e)` pairs: random, and near midpoints / representable values. -/
def genSpecInput (f : Fmt) : Gen (Nat × Int) := do
  if ← coin 2 then
    let nd := 1 + (← rand 60)
    let m ← randDigits false nd
    let m := m.toNat!
    let e ← randInt (-400) 400
    return (m, e)
  else
    let b ← f.randPattern
    let (n, k) ← if ← coin 2 then pure (midpoint f b) else
      let (m, q) := f.val b; pure (normOdd m q)
    let (d, x) := toDec n k
    let L := numDigits d
    let keep := 1 + (← rand 60)
    let (d, x) := if keep < L then (d / 10 ^ (L - keep), x + (L - keep : Nat)) else (d, x)
    let d := match ← rand 3 with
      | 0 => d + 1
      | 1 => d - 1
      | _ => d
    if x.natAbs > 400 then return (d, x.sign * 400) else return (d, x)

def genSpecHexInput (f : Fmt) : Gen (Nat × Int) := do
  if ← coin 2 then
    let m ← randBits (1 + (← rand 240))
    let e ← randInt (-1300) 1100
    return (m, e)
  else
    let b ← f.randPattern
    let (n, k) := midpoint f b
    let j ← rand 10
    let d ← rand 3
    return (n * 16 ^ j + d - 1, k - 4 * j)

/-- `faultLit` on a `Bits f × Flags` result of `LitConv`. -/
def faultImpl (k : FaultKind) (fmt : Format) (r : Bits fmt × Flags) : Bits fmt × Flags :=
  if k == .none then r else
  let (b, fl) := faultLit k (if fmt.width == 64 then 'd' else 'f') r.1.toNat (IEEEFloat.Flags.toNat r.2)
  (BitVec.ofNat _ b, Flags.ofNat fl)

/-- Inputs in (and just around) the Clinger fast path's range. -/
def genClingerInput (f : Fmt) : Gen (Nat × Int) := do
  let (pb, emax) := if f.p == 53 then (53, 22) else (24, 10)
  let m ← randBits (1 + (← rand (pb + 1)))
  let e ← randInt (-(emax + 1 : Nat)) (emax + 1 : Nat)
  return (m, e)

/-- A digit list for `m`, padded with `pad` digits (all zero, or random with
a random tail) so that the digit converters fold; returns the digits and the
exponent adjustment. -/
def padDigits (hex : Bool) (m : Nat) : Gen (List Char × Nat) := do
  let base := if hex then 16 else 10
  let pad ← if ← coin 2 then pure 0 else rand 1200
  let tail ← if ← coin 3 then pure (String.ofList (List.replicate pad '0')) else randDigits hex pad
  let lead := String.ofList (List.replicate (← rand 3) '0')
  return ((lead ++ String.ofList (Nat.toDigits base m) ++ tail).toList, pad)

def runSpecVsImpl (r0 : Report) (count : Nat) (seed : UInt64) (fault : FaultKind := .none) :
    IO Report := do
  let mut r := r0
  for (fm, fmt, nm) in [(F64f, Format.binary64, "binary64"), (F32f, Format.binary32, "binary32")] do
    let mut g := Rng.ofSeed (Rng.deriveSeed seed s!"spec-{nm}")
    for _ in [0:count] do
      let ((m, e), g') := (genSpecInput fm).run g
      let ((hm, he), g'') := (genSpecHexInput fm).run g'
      let ((cm, ce), g3) := (genClingerInput fm).run g''
      let ((ds, dpad), g4) := (padDigits false m).run g3
      let ((hs, hpad), g5) := (padDigits true hm).run g4
      g := g5
      for rm in specModes do
        -- the Clinger fast path (and the exact fallback) against the specification
        r := r.check s!"spec-vs-fast-{nm}"
        let spec := roundBits fmt rm ((cm : Rat) * (10 : Rat) ^ ce)
        let fast := faultImpl fault fmt (LitConv.ofDecimalFast fmt rm cm ce)
        if spec != fast then
          r ← r.fail s!"[spec-vs-fast {nm}] m={cm} e={ce} {repr rm}: spec {toHex spec.1.toNat} {repr spec.2}, fast {toHex fast.1.toNat} {repr fast.2}"
        -- the bounded digit converters against the specification
        r := r.check s!"spec-vs-digits-{nm}"
        let dm := Grammar.numeral 10 ds
        let de := e - (dpad : Int)
        let spec := roundBits fmt rm ((dm : Rat) * (10 : Rat) ^ de)
        let impl := faultImpl fault fmt (LitConv.decDigits fmt rm ds de)
        if spec != impl then
          r ← r.fail s!"[spec-vs-digits {nm}] ds={String.ofList ds} e={de} {repr rm}: spec {toHex spec.1.toNat} {repr spec.2}, impl {toHex impl.1.toNat} {repr impl.2}"
        r := r.check s!"spec-vs-digits-hex-{nm}"
        let hdm := Grammar.numeral 16 hs
        let hde := he - 4 * (hpad : Int)
        let spec := roundBits fmt rm ((hdm : Rat) * (2 : Rat) ^ hde)
        let impl := faultImpl fault fmt (LitConv.hexDigits fmt rm hs hde)
        if spec != impl then
          r ← r.fail s!"[spec-vs-digits hex {nm}] ds={String.ofList hs} e={hde} {repr rm}: spec {toHex spec.1.toNat} {repr spec.2}, impl {toHex impl.1.toNat} {repr impl.2}"
        r := r.check s!"spec-vs-impl-{nm}"
        let spec := roundBits fmt rm ((m : Rat) * (10 : Rat) ^ e)
        let impl := LitConv.ofDecimalImpl fmt rm m e
        let impl := faultImpl fault fmt impl
        if spec != impl then
          r ← r.fail s!"[spec-vs-impl {nm}] m={m} e={e} {repr rm}: spec {toHex spec.1.toNat} {repr spec.2}, impl {toHex impl.1.toNat} {repr impl.2}"
        r := r.check s!"spec-vs-impl-hex-{nm}"
        let spec := roundBits fmt rm ((hm : Rat) * (2 : Rat) ^ he)
        let impl := LitConv.ofHexImpl fmt rm hm he
        let impl := faultImpl fault fmt impl
        if spec != impl then
          r ← r.fail s!"[spec-vs-impl hex {nm}] m={hm} e={he} {repr rm}: spec {toHex spec.1.toNat} {repr spec.2}, impl {toHex impl.1.toNat} {repr impl.2}"
  return r

end HardwareFloatTest.LitTest
