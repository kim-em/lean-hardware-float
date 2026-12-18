/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import HardwareFloatTest.X87Tiny

open IEEEFloat

/-!
# Exhaustive tests of the x87 arithmetic and comparisons on tiny formats (block `x87-tiny-arith`)

The generic reference forms (`X86Float/X87/Ref/Arith.lean`:
`arithRegX`, `fsqrtX`, `fmaX`, `arithMemX`, `fcomX`, `fucomX`, `fcomiX`,
`fucomiX`, `ftstX`) on the explicit-integer-bit forms of tiny formats,
against a model written here from the rules of docs/SPEC.md §23 and §25
(Intel SDM Vol. 1 §4.8.3.5 and its NaN table, §4.9.2, §8.2.2, and the
instruction pages), on the field reading of `HardwareFloatTest.X87Tiny`:

* an operand is read from its fields: an unnormal, pseudo-infinity or
  pseudo-NaN is unsupported; a pseudo-denormal has the value of the
  fields (`J` included) and, like a canonical denormal, is a *denormal
  operand*;
* an unsupported operand gives the QNaN floating-point indefinite with
  invalid alone; then NaN operands give the NaN of largest rank (quiet
  before signalling, then the larger fraction, then the positive sign),
  quieted, with invalid iff some operand is signalling, and nothing else;
* otherwise the IEEE 754-2019 special cases and the exact result rounded
  once by `X87Tiny.roundTo` (square roots by searching the precision-`p`
  grid, so with no rational shortcut); the denormal flag is raised for a
  denormal operand unless the result raised invalid or divide-by-zero;
* `C1` is set when the result is inexact and larger in magnitude than the
  exact result (an infinity counts), for a square root when its square
  exceeds the operand;
* comparisons give `C3 C2 C0` = `000` greater, `001` less, `100` equal,
  `111` unordered, invalid for any NaN (`fcom`, `fcomi`, `ftst`) or a
  signalling NaN (`fucom`, `fucomi`) and for an unsupported operand, the
  denormal flag for a denormal operand when no operand is a NaN.

Every pattern pair of each explicit format is run through the six
two-operand forms (`ST(0), ST(i)` order: destination first), `fsqrt` and the
five comparisons, in the four rounding modes of the rounding control.
`fma` runs on every triple of `⟨3, 3⟩` whose addend is one of a fixed set
of 24 patterns (one or more of each class, both signs), and on random
triples of the other formats, in the four modes.  The memory forms run with
every pattern of the IEEE format `⟨2, 3⟩` widened into the explicit `⟨3, 3⟩`
(a signalling NaN stays signalling, a subnormal is marked).

`--fault ulp|nan|flag|zerosign` perturbs the reference's results.  The run
prints how many model outcomes raise each flag, so that a vacuous model
shows.
-/

namespace HardwareFloatTest.X87TinyArith

open X86Float X87 X87Tiny

/-! ## The model -/

/-- An operand as the model reads it. -/
inductive Opnd where
  | unsupported
  | nan (s : Bool) (frac : Nat)
  | inf (s : Bool)
  /-- A finite value of sign `s` (for zeros); `den`: a denormal operand. -/
  | fin (s : Bool) (q : Rat) (den : Bool)
deriving Inhabited

def readOp (X : Fmt) (n : Nat) : Opnd :=
  let x := readX X n
  match clsX X x with
  | .unnormal | .pseudoInfinity | .pseudoNaN => .unsupported
  | .canonical .qnan | .canonical .snan => .nan x.s x.frac
  | .canonical .infinite => .inf x.s
  | .pseudoDenormal => .fin x.s ((valueX X x).getD 0) true
  | .canonical .subnormal => .fin x.s ((valueX X x).getD 0) true
  | _ => .fin x.s ((valueX X x).getD 0) false

/-- A memory operand: a pattern of the IEEE format `D` widened exactly into
`X` (a NaN's fraction moved to the top, its quiet bit kept as it is). -/
def readMem (D X : Fmt) (n : Nat) : Opnd :=
  let a := readI D n
  if a.bexp = D.maxE then
    if a.frac = 0 then .inf a.s else .nan a.s (a.frac * 2 ^ (X.fb - D.fb))
  else
    let sig := (if a.bexp = 0 then 0 else 2 ^ D.fb) + a.frac
    .fin a.s (finiteValue D a.s a.bexp sig) (a.bexp == 0 && a.frac != 0)

def Opnd.isNaN : Opnd → Bool | .nan .. => true | _ => false
def Opnd.isSNaN (X : Fmt) : Opnd → Bool | .nan _ f => !isQuietFrac X f | _ => false
def Opnd.den : Opnd → Bool | .fin _ _ d => d | _ => false
def Opnd.isUnsupported : Opnd → Bool | .unsupported => true | _ => false

/-- An outcome: the explicit result pattern, the flags, `C1`. -/
abbrev Out := Nat × Flags × Bool

def infR (X : Fmt) (s : Bool) : R := ⟨s, X.maxE, 2 ^ X.fb⟩
def zeroR (s : Bool) : R := ⟨s, 0, 0⟩

def indefiniteOut (X : Fmt) : Out := ((defaultNaN X).explicit X, { invalid := true }, false)

/-- The NaN rule over the operands: the NaN of largest rank, quieted. -/
def nanOut (X : Fmt) (ops : List Opnd) : Option Out :=
  let nans := ops.filterMap fun | .nan s f => some (s, f) | _ => none
  let rank (n : Bool × Nat) : Nat :=
    (if isQuietFrac X n.2 then 1 else 0) * 2 ^ (X.fb + 2) + n.2 * 2 + (if n.1 then 0 else 1)
  match nans with
  | [] => none
  | n :: ns =>
    let w := ns.foldl (fun w c => if rank c > rank w then c else w) n
    some ((⟨w.1, X.maxE, 2 ^ X.fb + (w.2 ||| 2 ^ (X.fb - 1))⟩ : R).explicit X,
      { invalid := ops.any (·.isSNaN X) }, false)

def rabs (q : Rat) : Rat := if q < 0 then -q else q

/-- A rounded result of the exact value `q` with `C1`. -/
def rounded (X : Fmt) (rm : RoundingMode) (zs : Bool) (q : Rat) : R × Flags × Bool :=
  let (r, fl) := roundTo X rm zs q
  let up := if r.bexp = X.maxE then true else rabs q < rabs (finiteValue X r.s r.bexp r.sig)
  (r, fl, fl.precision && up)

/-- Add the denormal flag of denormal operands, unless invalid or
divide-by-zero was raised. -/
def withDen (X : Fmt) (den : Bool) (r : R × Flags × Bool) : Out :=
  let fl := r.2.1
  (r.1.explicit X, if den && !fl.invalid && !fl.divByZero then { fl with denormal := true } else fl,
    r.2.2)

def invalidR (X : Fmt) : R × Flags × Bool := (defaultNaN X, { invalid := true }, false)
def exactR (r : R) : R × Flags × Bool := (r, {}, false)

def negOp : Opnd → Opnd
  | .inf s => .inf !s
  | .fin s q d => .fin (!s) (-q) d
  | o => o

def addCore (X : Fmt) (rm : RoundingMode) : Opnd → Opnd → R × Flags × Bool
  | .inf s, .inf t => if s == t then exactR (infR X s) else invalidR X
  | .inf s, _ => exactR (infR X s)
  | _, .inf t => exactR (infR X t)
  | .fin s p _, .fin t q _ =>
    rounded X rm (if p == 0 && q == 0 && s == t then s else rm == .down) (p + q)
  | _, _ => invalidR X

def sgn : Opnd → Bool | .inf s => s | .fin s .. => s | .nan s _ => s | .unsupported => false

def mulCore (X : Fmt) (rm : RoundingMode) (a b : Opnd) : R × Flags × Bool :=
  let s := sgn a != sgn b
  match a, b with
  | .inf _, .fin _ q _ => if q == 0 then invalidR X else exactR (infR X s)
  | .fin _ p _, .inf _ => if p == 0 then invalidR X else exactR (infR X s)
  | .inf _, .inf _ => exactR (infR X s)
  | .fin _ p _, .fin _ q _ => rounded X rm s (p * q)
  | _, _ => invalidR X

def divCore (X : Fmt) (rm : RoundingMode) (a b : Opnd) : R × Flags × Bool :=
  let s := sgn a != sgn b
  match a, b with
  | .inf _, .inf _ => invalidR X
  | .inf _, .fin .. => exactR (infR X s)
  | .fin .., .inf _ => exactR (zeroR s)
  | .fin _ p _, .fin _ q _ =>
    if q == 0 then (if p == 0 then invalidR X else (infR X s, { divByZero := true }, false))
    else rounded X rm s (p / q)
  | _, _ => invalidR X

/-- The square root of `x > 0` at precision `p` with quantum exponent at
least `kmin`: the grid point chosen by the rounding mode, by squares. -/
def sqrtGrid (X : Fmt) (rm : RoundingMode) (x : Rat) (kmin : Int) : Rat × Bool :=
  let k := (flog2 x).fdiv 2
  let u := q2 (max (k - X.fb) kmin)
  -- the largest multiple `m · u` with `(m · u)² ≤ x`
  let m := Id.run do
    let mut m : Nat := 0
    while ((m + 1 : Nat) : Rat) * u * (((m + 1 : Nat) : Rat) * u) ≤ x do m := m + 1
    return m
  let lo := (m : Rat) * u
  let hi := ((m + 1 : Nat) : Rat) * u
  if lo * lo == x then (lo, true) else
  let mid := (lo + hi) / 2
  let up := match rm with
    | .up => true
    | .nearestEven | .nearestAway => x > mid * mid
    | _ => false
  (if up then hi else lo, false)

/-- The fields of a positive grid value `v` of `X` (no overflow). -/
def encodePos (X : Fmt) (v : Rat) : R :=
  if v == 0 then ⟨false, 0, 0⟩ else
  let k := flog2 v
  if k < X.emin then ⟨false, 0, (v / q2 (X.emin - X.fb)).floor.toNat⟩
  else ⟨false, (k + X.bias).toNat, (v / q2 (k - X.fb)).floor.toNat⟩

def sqrtCore (X : Fmt) (rm : RoundingMode) : Opnd → R × Flags × Bool
  | .inf s => if s then invalidR X else exactR (infR X false)
  | .fin s x _ =>
    if x == 0 then exactR (zeroR s) else if s then invalidR X else
    let (v, ex) := sqrtGrid X rm x (X.emin - X.fb)
    let (vU, _) := sqrtGrid X rm x (-1000)
    let fl : Flags := { precision := !ex, underflow := !ex && decide (vU < q2 X.emin) }
    (encodePos X v, fl, !ex && decide (x < v * v))
  | _ => invalidR X

def fmaCore (X : Fmt) (rm : RoundingMode) (a b c : Opnd) : R × Flags × Bool :=
  let isZ : Opnd → Bool := fun | .fin _ q _ => q == 0 | _ => false
  let isI : Opnd → Bool := fun | .inf _ => true | _ => false
  let ps := sgn a != sgn b
  if (isZ a && isI b) || (isI a && isZ b) then invalidR X
  else if isI a || isI b then
    if isI c && sgn c != ps then invalidR X else exactR (infR X ps)
  else if isI c then exactR (infR X (sgn c))
  else match a, b, c with
    | .fin _ p _, .fin _ q _, .fin sz r _ =>
      rounded X rm (if p * q == 0 && r == 0 && ps == sz then ps else rm == .down) (p * q + r)
    | _, _, _ => invalidR X

def twoOp (X : Fmt) (core : Opnd → Opnd → R × Flags × Bool) (a b : Opnd) : Out :=
  if a.isUnsupported || b.isUnsupported then indefiniteOut X else
  match nanOut X [a, b] with
  | some o => o
  | none => withDen X (a.den || b.den) (core a b)

def arithModel (X : Fmt) (op : ArithOp) (rm : RoundingMode) (a b : Opnd) : Out :=
  match op with
  | .add => twoOp X (addCore X rm) a b
  | .sub => twoOp X (fun a b => addCore X rm a (negOp b)) a b
  | .subr => twoOp X (fun a b => addCore X rm b (negOp a)) a b
  | .mul => twoOp X (mulCore X rm) a b
  | .div => twoOp X (divCore X rm) a b
  | .divr => twoOp X (fun a b => divCore X rm b a) a b

def sqrtModel (X : Fmt) (rm : RoundingMode) (a : Opnd) : Out :=
  if a.isUnsupported then indefiniteOut X else
  match nanOut X [a] with
  | some o => o
  | none => withDen X a.den (sqrtCore X rm a)

def fmaModel (X : Fmt) (rm : RoundingMode) (a b c : Opnd) : Out :=
  if a.isUnsupported || b.isUnsupported || c.isUnsupported then indefiniteOut X else
  match nanOut X [a, b, c] with
  | some o => o
  | none => withDen X (a.den || b.den || c.den) (fmaCore X rm a b c)

/-- A comparison outcome: the codes `C3 C2 C0` and the flags. -/
def cmpModel (X : Fmt) (anyNaN : Bool) (a b : Opnd) : (Bool × Bool × Bool) × Flags :=
  if a.isUnsupported || b.isUnsupported then ((true, true, true), { invalid := true }) else
  if a.isNaN || b.isNaN then
    ((true, true, true), { invalid := if anyNaN then true else a.isSNaN X || b.isSNaN X })
  else
    let key : Opnd → Rat := fun
      | .inf s => if s then -(X.maxF + 1) else X.maxF + 1
      | .fin _ q _ => q
      | _ => 0
    let codes := if key a < key b then (false, false, true)
      else if key b < key a then (false, false, false) else (true, false, false)
    (codes, { denormal := a.den || b.den })

/-! ## The reference side -/

def xb (X : Fmt) (n : Nat) : XBits X.fmt := BitVec.ofNat _ n

def outOf {f : Format} (r : XBits f × Status) : Out := (r.1.toNat, r.2.flags, r.2.c1)

def cmpOf (r : CmpOutcome) : (Bool × Bool × Bool) × Flags :=
  (r.codes.getD (false, false, false), r.status.flags)

/-- A fault applied to an outcome of format `X`. -/
def perturb (fault : FaultKind) (X : Fmt) (r : Out) : Out :=
  let f := readX X r.1
  let finite := f.bexp != X.maxE
  let zero := finite && f.bexp == 0 && f.frac == 0 && !f.j
  match fault with
  | .ulp => if finite && !zero then (r.1 ^^^ 1, r.2) else r
  | .flag => (r.1, { r.2.1 with precision := !r.2.1.precision }, r.2.2)
  | .zeroSign => if zero then (r.1 ^^^ 2 ^ (X.e + X.p), r.2) else r
  | .nanPayload => if !finite && f.frac != 0 then (r.1 ^^^ 1, r.2) else r
  | _ => r

def showOut (r : Out) : String :=
  s!"0x{toHex r.1 2} [{showFlags r.2.1}]{if r.2.2 then " C1" else ""}"

def ops : List ArithOp := [.add, .sub, .subr, .mul, .div, .divr]

def opName : ArithOp → String
  | .add => "fadd" | .sub => "fsub" | .subr => "fsubr" | .mul => "fmul" | .div => "fdiv"
  | .divr => "fdivr"

/-- The fixed addends of the `⟨3, 3⟩` `fma` sweep: both signs of zero, a
denormal, a pseudo-denormal, normals, the largest finite, infinity, quiet
and signalling NaNs, and the three unsupported classes. -/
def fmaAddends33 : List Nat :=
  let X : Fmt := ⟨3, 3⟩
  let pat (s : Bool) (be : Nat) (j : Bool) (fr : Nat) : Nat :=
    (if s then 2 ^ (X.e + X.p) else 0) + be * 2 ^ X.p + (if j then 2 ^ X.fb else 0) + fr
  [pat false 0 false 0, pat true 0 false 0, pat false 0 false 1, pat true 0 false 3,
   pat false 0 true 1, pat true 0 true 0, pat false 1 true 0, pat true 1 true 3,
   pat false 3 true 0, pat true 3 true 2, pat false 4 true 1, pat true 5 true 0,
   pat false 6 true 3, pat true 6 true 3, pat false 7 true 0, pat true 7 true 0,
   pat false 7 true 2, pat true 7 true 3, pat false 7 true 1, pat true 7 true 1,
   pat false 3 false 2, pat false 7 false 0, pat true 7 false 1, pat false 6 false 0]

/-! ## Checks -/

structure Acc where
  checked : Nat := 0
  failures : Nat := 0
  reported : Nat := 0
  /-- Model outcomes raising IE DE ZE OE UE PE, and with `C1`. -/
  seen : Array Nat := #[0, 0, 0, 0, 0, 0, 0]

def Acc.record (acc : Acc) (maxReport : Nat) (what : String) (exp got : String) (ok : Bool)
    (fl : Flags) (c1 : Bool) : IO Acc := do
  let bump (a : Array Nat) (i : Nat) (b : Bool) := if b then a.modify i (· + 1) else a
  let seen := bump (bump (bump (bump (bump (bump (bump acc.seen 0 fl.invalid) 1 fl.denormal) 2
    fl.divByZero) 3 fl.overflow) 4 fl.underflow) 5 fl.precision) 6 c1
  let mut acc := { acc with checked := acc.checked + 1, seen }
  if !ok then
    acc := { acc with failures := acc.failures + 1 }
    if acc.reported < maxReport then
      IO.println s!"MISMATCH {what}: expected {exp}, got {got}"
      acc := { acc with reported := acc.reported + 1 }
  return acc

def explicitFormats : List Fmt := [⟨3, 3⟩, ⟨3, 4⟩, ⟨4, 3⟩, ⟨2, 3⟩]

def checkOut (acc : Acc) (maxReport : Nat) (what : String) (exp got : Out) : IO Acc :=
  acc.record maxReport what (showOut exp) (showOut got) (exp == got) exp.2.1 exp.2.2

def showCmp (r : (Bool × Bool × Bool) × Flags) : String :=
  let b (v : Bool) := if v then "1" else "0"
  s!"{b r.1.1}{b r.1.2.1}{b r.1.2.2} [{showFlags r.2}]"

def checkCmp (acc : Acc) (maxReport : Nat) (what : String)
    (exp got : (Bool × Bool × Bool) × Flags) : IO Acc :=
  acc.record maxReport what (showCmp exp) (showCmp got) (exp == got) exp.2 false

/-- A small deterministic generator (xorshift). -/
def nextRand (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def check (fault : FaultKind) (maxReport : Nat := 20) : IO (Nat × Nat) := do
  IO.println "x87 arithmetic and comparisons on tiny explicit-bit formats"
  let mut acc : Acc := {}
  for X in explicitFormats do
    let N := 2 ^ (X.e + X.p + 1)
    let c0 := acc.checked
    let f0 := acc.failures
    let rd : Array Opnd := (Array.range N).map (readOp X)
    for rm in x87Modes do
      for na in List.range N do
        let x := xb X na
        let a := rd[na]!
        let got := perturb fault X (outOf (Ref.fsqrtX rm x))
        acc ← checkOut acc maxReport s!"fsqrt {X} {modeName rm} 0x{toHex na 2}" (sqrtModel X rm a) got
        for nb in List.range N do
          let y := xb X nb
          let b := rd[nb]!
          for op in ops do
            let got := perturb fault X (outOf (Ref.arithRegX op rm x y))
            acc ← checkOut acc maxReport
              s!"{opName op} {X} {modeName rm} 0x{toHex na 2} 0x{toHex nb 2}" (arithModel X op rm a b) got
    for na in List.range N do
      let x := xb X na
      let a := rd[na]!
      acc ← checkCmp acc maxReport s!"ftst {X} 0x{toHex na 2}"
        (cmpModel X true a (.fin false 0 false)) (cmpOf (Ref.ftstX x))
      for nb in List.range N do
        let y := xb X nb
        let b := rd[nb]!
        let w := s!"{X} 0x{toHex na 2} 0x{toHex nb 2}"
        acc ← checkCmp acc maxReport s!"fcom {w}" (cmpModel X true a b) (cmpOf (Ref.fcomX x y))
        acc ← checkCmp acc maxReport s!"fucom {w}" (cmpModel X false a b) (cmpOf (Ref.fucomX x y))
        acc ← checkCmp acc maxReport s!"fcomi {w}" (cmpModel X true a b) (cmpOf (Ref.fcomiX x y))
        acc ← checkCmp acc maxReport s!"fucomi {w}" (cmpModel X false a b) (cmpOf (Ref.fucomiX x y))
        let p := (Ref.cmpPredWithX false .lt x y).1
        let ord := cmpModel X false a b
        acc ← acc.record maxReport s!"cmpPred lt {w}" (toString (ord.1 == (false, false, true)))
          (toString p) ((ord.1 == (false, false, true)) == p) {} false
    IO.println s!"  arithmetic, fsqrt, comparisons {X}: {acc.checked - c0} checked, \
      {acc.failures - f0} failures"
  -- fma: every triple of ⟨3, 3⟩ with the fixed addends; random triples elsewhere
  let c0 := acc.checked
  let f0 := acc.failures
  let X33 : Fmt := ⟨3, 3⟩
  let rd33 : Array Opnd := (Array.range 128).map (readOp X33)
  for rm in x87Modes do
    for nc in fmaAddends33 do
      for na in List.range 128 do
        for nb in List.range 128 do
          let got := perturb fault X33 (outOf (Ref.fmaX rm (xb X33 na) (xb X33 nb) (xb X33 nc)))
          acc ← checkOut acc maxReport
            s!"fma {X33} {modeName rm} 0x{toHex na 2} 0x{toHex nb 2} 0x{toHex nc 2}"
            (fmaModel X33 rm rd33[na]! rd33[nb]! rd33[nc]!) got
  let mut seed : UInt64 := 0x9E3779B97F4A7C15
  for X in [(⟨3, 4⟩ : Fmt), ⟨4, 3⟩, ⟨2, 3⟩] do
    let N := 2 ^ (X.e + X.p + 1)
    for rm in x87Modes do
      for _ in List.range 20000 do
        seed := nextRand seed
        let na := (seed % N.toUInt64).toNat
        let nb := (seed / 1024 % N.toUInt64).toNat
        let nc := (seed / 1048576 % N.toUInt64).toNat
        let got := perturb fault X (outOf (Ref.fmaX rm (xb X na) (xb X nb) (xb X nc)))
        acc ← checkOut acc maxReport
          s!"fma {X} {modeName rm} 0x{toHex na 2} 0x{toHex nb 2} 0x{toHex nc 2}"
          (fmaModel X rm (readOp X na) (readOp X nb) (readOp X nc)) got
  IO.println s!"  fma: {acc.checked - c0} checked, {acc.failures - f0} failures"
  -- memory forms: ⟨2, 3⟩ memory operands into ⟨3, 3⟩ registers
  let c0 := acc.checked
  let f0 := acc.failures
  let D : Fmt := ⟨2, 3⟩
  for rm in x87Modes do
    for na in List.range 128 do
      for nm in List.range (2 ^ (D.e + D.p)) do
        let m : Bits D.fmt := BitVec.ofNat _ nm
        let mo := readMem D X33 nm
        for op in ops do
          let got := perturb fault X33 (outOf (Ref.arithMemX op rm D.fmt (xb X33 na) m))
          acc ← checkOut acc maxReport
            s!"{opName op} m{D} {modeName rm} 0x{toHex na 2} 0x{toHex nm 2}"
            (arithModel X33 op rm rd33[na]! mo) got
        if rm == .nearestEven then
          acc ← checkCmp acc maxReport s!"fcom m{D} 0x{toHex na 2} 0x{toHex nm 2}"
            (cmpModel X33 true rd33[na]! mo) (cmpOf (Ref.fcomMemX D.fmt (xb X33 na) m))
  IO.println s!"  memory forms {D}->{X33}: {acc.checked - c0} checked, {acc.failures - f0} failures"
  let s := acc.seen
  IO.println s!"  model outcomes raising IE {s[0]!}, DE {s[1]!}, ZE {s[2]!}, OE {s[3]!}, \
    UE {s[4]!}, PE {s[5]!}, with C1 {s[6]!}"
  return (acc.checked, acc.failures)

end HardwareFloatTest.X87TinyArith
