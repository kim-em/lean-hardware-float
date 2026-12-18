/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.TinyOracle

open IEEEFloat

/-!
# Brute-force oracle for tiny formats under the A64 rules

An oracle for the A64 instructions of `AArch64Float.Spec` on tiny formats,
written independently of the specification and of `aarch64Policy`,
directly from the Arm ARM pseudocode (DDI 0487: `FPUnpackBase`,
`FPProcessNaNs`/`FPProcessNaNs3`, `FPRoundBase`, `FPAdd` … `FPMulAdd`,
`FPMin`/`FPMax`/`FPMinNum`/`FPMaxNum`, `FPCompare`, `FPConvert`,
`FPToFixed`, `FixedToFP`) as summarised in PLAN.md *Specification →
AArch64*.  It shares with the x86 oracle (`HardwareFloatTest.TinyOracle`) only
the format arithmetic, the enumerated value sets and `roundIn` (choosing a
neighbour in an enumerated set), none of which use the library.

A tiny format is a non-half format, so `FZ` controls its flushing.  The
FPCR settings modelled are `RMode` (the rounding mode `rm`), `FZ`, `DN` and
`UFE` (trap enables otherwise ignored: these are untrapped outcomes).
Flags are encoded in FPSR bit order (`IOC 1, DZC 2, OFC 4, UFC 8, IXC 16,
IDC 128`).
-/

namespace HardwareFloatTest.Tiny.A64

open IEEEFloat (RoundingMode)

def IOC : Nat := 0x01
def DZC : Nat := 0x02
def OFC : Nat := 0x04
def UFC : Nat := 0x08
def IXC : Nat := 0x10
def IDC : Nat := 0x80

/-- The modelled FPCR fields (besides `RMode`). -/
structure Ctl where
  fz : Bool := false
  dn : Bool := false
  ufe : Bool := false
deriving Repr, Inhabited

section
variable (T : Tables) (c : Ctl) (rm : RoundingMode)

/-- The A64 default NaN: sign 0, quiet bit, payload 0. -/
def dNaN : Nat := T.t.enc false T.t.topExp T.t.quietBit

/-- `FPUnpack` with flush-to-zero: the operand as used, and `IDC`. -/
def unpack (a : Nat) : Nat × Nat :=
  if c.fz && T.t.isSub a then (T.t.zero (T.t.sgn a), IDC) else (a, 0)

/-- Unpack a list of operands. -/
def unpackAll (ops : List Nat) : List Nat × Nat :=
  ops.foldr (fun a (acc, fl) => let (a', g) := unpack T c a; (a' :: acc, fl ||| g)) ([], 0)

/-- `FPProcessNaN` of the chosen NaN. -/
def procNaN (a : Nat) : Nat := if c.dn then dNaN T else T.t.quiet a

/-- `FPProcessNaNs` over operands in search order: the first signalling NaN,
else the first quiet one. -/
def nanSel (ops : List Nat) : Option Res :=
  match ops.find? T.t.isSNaN with
  | some n => some ⟨procNaN T c n, IOC⟩
  | none => (ops.find? T.t.isNaN).map fun n => ⟨procNaN T c n, 0⟩

/-- `FPRoundBase` of `q ≠ 0`: tininess before rounding (`|q| < 2^emin`); with
`FZ` a tiny `q` is flushed to the zero of its sign with `UFC` only;
otherwise overflow (judged in the unbounded set `U`) gives the directed
result with `OFC IXC`; else the nearest by direction in `V`, `IXC` if
inexact, `UFC` if tiny and (inexact or `UFE`). -/
def rnd (q : Rat) : Except String Res := do
  let t := T.t
  let pos := 0 < q
  let tiny := rabs q < T.minNormal
  if c.fz && tiny then return ⟨t.zero (!pos), UFC⟩
  if rabs q < T.uLo || T.uHi < rabs q then throw s!"rnd: {q} outside the range of U"
  let rU ← roundIn T.U rm q
  if T.maxF < rabs rU.q then
    let bits := match rm with
      | .nearestEven | .nearestAway => t.inf (!pos)
      | .towardZero | .odd => t.maxBits (!pos)
      | .up => if pos then t.inf false else t.maxBits true
      | .down => if pos then t.maxBits false else t.inf true
    return ⟨bits, OFC ||| IXC⟩
  let r ← roundIn T.V rm q
  let inexact := r.q != q
  let bits := if r.q == 0 then t.zero (!pos) else r.bits
  return ⟨bits, flagIf inexact IXC ||| flagIf (tiny && (inexact || c.ufe)) UFC⟩

/-- An exact result `q` (zero sign `zs` if `q = 0`). -/
def exact (q : Rat) (zs : Bool) : Except String Res :=
  if q == 0 then return ⟨T.t.zero zs, 0⟩ else rnd T c rm q

def invalid : Res := ⟨dNaN T, IOC⟩

def orFlags (r : Except String Res) (fl : Nat) : Except String Res :=
  r.map fun r => { r with flags := r.flags ||| fl }

/-- `FPAdd` of unpacked non-NaN operands. -/
def addCore (a b : Nat) : Except String Res :=
  let t := T.t
  if t.isInf a && t.isInf b && t.sgn a != t.sgn b then return invalid T
  else if (t.isInf a && !t.sgn a) || (t.isInf b && !t.sgn b) then return ⟨t.inf false, 0⟩
  else if t.isInf a || t.isInf b then return ⟨t.inf true, 0⟩
  else if t.isZero a && t.isZero b && t.sgn a == t.sgn b then return ⟨t.zero (t.sgn a), 0⟩
  else
    let q := t.val a + t.val b
    if q == 0 then return ⟨t.zero (rm == .down), 0⟩ else rnd T c rm q

/-- A two-operand instruction: unpack, NaN processing, then `k`. -/
def two (a b : Nat) (k : Nat → Nat → Except String Res) : Except String Res :=
  let (ops, g) := unpackAll T c [a, b]
  match ops with
  | [x, y] => orFlags (match nanSel T c [x, y] with | some r => return r | none => k x y) g
  | _ => throw "two"

def add (a b : Nat) : Except String Res := two T c a b (addCore T c rm)

/-- `FPSub`: NaN processing on the operands as given, then `a + (−b)`. -/
def sub (a b : Nat) : Except String Res := two T c a b fun x y => addCore T c rm x (T.t.flipSign y)

def mul (a b : Nat) : Except String Res := two T c a b fun x y =>
  let t := T.t
  let s := t.sgn x != t.sgn y
  if (t.isInf x && t.isZero y) || (t.isZero x && t.isInf y) then return invalid T
  else if t.isInf x || t.isInf y then return ⟨t.inf s, 0⟩
  else if t.isZero x || t.isZero y then return ⟨t.zero s, 0⟩
  else rnd T c rm (t.val x * t.val y)

def div (a b : Nat) : Except String Res := two T c a b fun x y =>
  let t := T.t
  let s := t.sgn x != t.sgn y
  if (t.isInf x && t.isInf y) || (t.isZero x && t.isZero y) then return invalid T
  else if t.isInf x then return ⟨t.inf s, 0⟩
  else if t.isZero y then return ⟨t.inf s, DZC⟩
  else if t.isZero x || t.isInf y then return ⟨t.zero s, 0⟩
  else rnd T c rm (t.val x / t.val y)

/-- `fnmul`: the product, then the sign flipped. -/
def nmul (a b : Nat) : Except String Res :=
  (mul T c rm a b).map fun r => { r with bits := T.t.flipSign r.bits.toNat }

/-- `FPSqrt`. -/
def sqrt (a : Nat) : Except String Res := do
  let t := T.t
  let (x, g) := unpack T c a
  orFlags (do
    if let some r := nanSel T c [x] then return r
    if t.isZero x then return ⟨x, 0⟩
    if t.sgn x then return invalid T
    if t.isInf x then return ⟨x, 0⟩
    let v := t.val x
    let tiny := v < T.minNormal * T.minNormal
    if c.fz && tiny then return ⟨t.zero false, UFC⟩
    let (r, ex) ← sqrtIn rm T.V v
    return ⟨r.bits, flagIf (!ex) IXC ||| flagIf (tiny && (!ex || c.ufe)) UFC⟩) g

/-- `FPMulAdd(addend, op1, op2)`: `addend + op1 · op2`. -/
def mulAdd (addend op1 op2 : Nat) : Except String Res := do
  let t := T.t
  let (ops, g) := unpackAll T c [addend, op1, op2]
  let [z, x, y] := ops | throw "mulAdd"
  orFlags (do
    let zeroInf := (t.isZero x && t.isInf y) || (t.isInf x && t.isZero y)
    if let some r := nanSel T c [z, x, y] then
      -- a quiet NaN addend with 0 × ∞: the default NaN, invalid
      if t.isNaN z && !t.isSNaN z && zeroInf then return invalid T
      return r
    let sP := t.sgn x != t.sgn y
    let infP := t.isInf x || t.isInf y
    let zeroP := t.isZero x || t.isZero y
    if zeroInf || (t.isInf z && infP && t.sgn z != sP) then return invalid T
    if (t.isInf z && !t.sgn z) || (infP && !sP) then return ⟨t.inf false, 0⟩
    if (t.isInf z && t.sgn z) || (infP && sP) then return ⟨t.inf true, 0⟩
    if t.isZero z && zeroP && t.sgn z == sP then return ⟨t.zero sP, 0⟩
    let q := t.val z + t.val x * t.val y
    if q == 0 then return ⟨t.zero (rm == .down), 0⟩
    rnd T c rm q) g

/-- `fmadd n m a`, `fmsub`, `fnmadd`, `fnmsub`: sign changes first. -/
def fmadd (n m a : Nat) := mulAdd T c rm a n m
def fmsub (n m a : Nat) := mulAdd T c rm a (T.t.flipSign n) m
def fnmadd (n m a : Nat) := mulAdd T c rm (T.t.flipSign a) (T.t.flipSign n) m
def fnmsub (n m a : Nat) := mulAdd T c rm (T.t.flipSign a) n m

/-- Order key of a non-NaN encoding (`±∞` beyond every finite value). -/
def key (a : Nat) : Rat :=
  if T.t.isInf a then (if T.t.sgn a then -(T.maxF + 1) else T.maxF + 1) else T.t.val a

/-- `FPMin` (`isMax = false`) or `FPMax`. -/
def minMax (isMax : Bool) (a b : Nat) : Except String Res := two T c a b fun x y =>
  let t := T.t
  let firstWins := if isMax then key T x > key T y else key T x < key T y
  let r := if firstWins then x else y
  if t.isInf r then return ⟨r, 0⟩
  else if t.isZero r then
    return ⟨t.zero (if isMax then t.sgn x && t.sgn y else t.sgn x || t.sgn y), 0⟩
  else rnd T c rm (t.val r)

/-- `FPMinNum`/`FPMaxNum`: a lone quiet NaN becomes `+∞` (min) or `−∞` (max). -/
def minMaxNum (isMax : Bool) (a b : Nat) : Except String Res :=
  let t := T.t
  let q (x : Nat) := t.isNaN x && !t.isSNaN x
  let a' := if q a && !q b then t.inf isMax else a
  let b' := if !q a && q b then t.inf isMax else b
  minMax T c rm isMax a' b'

/-- `FPCompare`: `NZCV` and flags. -/
def compare (signal : Bool) (a b : Nat) : Res :=
  let t := T.t
  let (ops, g) := unpackAll T c [a, b]
  match ops with
  | [x, y] =>
    if t.isNaN x || t.isNaN y then
      ⟨0b0011, flagIf (t.isSNaN x || t.isSNaN y || signal) IOC ||| g⟩
    else
      let kx := key T x
      let ky := key T y
      ⟨if kx == ky then 0b0110 else if kx < ky then 0b1000 else 0b0010, g⟩
  | _ => default

/-- `FPToFixed` to a `w`-bit integer, rounding in `rm'` (the instruction's
mode): `RoundDown`, then an increment by direction; saturate; a NaN is 0;
invalid when saturated (or NaN), otherwise inexact when rounding changed
the value.  Results are reported as `w`-bit patterns. -/
def toFixed (rm' : RoundingMode) (signed : Bool) (w : Nat) (a : Nat) : Res :=
  let t := T.t
  let (x, g) := unpack T c a
  let lo : Int := if signed then -(2 ^ (w - 1) : Nat) else 0
  let hi : Int := if signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1
  let pat (n : Int) : Int := n % (2 ^ w : Nat)
  if t.isNaN x then ⟨0, IOC ||| g⟩
  else if t.isInf x then ⟨pat (if t.sgn x then lo else hi), IOC ||| g⟩
  else
    let v := t.val x
    -- RoundDown by counting
    let fl : Int := Id.run do
      let mut k : Int := 0
      while ((k + 1 : Int) : Rat) ≤ v do k := k + 1
      while v < (k : Rat) do k := k - 1
      return k
    let err := v - fl
    let up := match rm' with
      | .nearestEven => err > 1/2 || (err == 1/2 && fl % 2 != 0)
      | .nearestAway => err > 1/2 || (err == 1/2 && fl ≥ 0)
      | .up => err != 0
      | .down => false
      | .towardZero | .odd => err != 0 && fl < 0
    let n := if up then fl + 1 else fl
    if n < lo then ⟨pat lo, IOC ||| g⟩
    else if hi < n then ⟨pat hi, IOC ||| g⟩
    else ⟨pat n, flagIf (err != 0) IXC ||| g⟩

/-- `FixedToFP` of an integer. -/
def ofInt (n : Int) : Except String Res := exact T c rm n false

end

/-- `FPConvert` from `S` to `D` (no AHP: tiny formats are not half): unpack
with `FZ`; a NaN is quieted with its payload shifted (or the default NaN
under `DN`), invalid iff signalling; infinities and zeros keep their sign;
a finite value is rounded to `D`. -/
def convert (S : TFmt) (D : Tables) (c : Ctl) (rm : RoundingMode) (a : Nat) : Except String Res :=
  let d := D.t
  let (a, g) := if c.fz && S.isSub a then (S.zero (S.sgn a), IDC) else (a, 0)
  orFlags (
    if S.isNaN a then
      let m := S.frac a
      let m' := if S.fb ≤ d.fb then m * 2 ^ (d.fb - S.fb) else m / 2 ^ (S.fb - d.fb)
      let bits := if c.dn then dNaN D else d.enc (S.sgn a) d.topExp (m' ||| d.quietBit)
      return ⟨bits, flagIf (S.isSNaN a) IOC⟩
    else if S.isInf a then return ⟨d.inf (S.sgn a), 0⟩
    else if S.isZero a then return ⟨d.zero (S.sgn a), 0⟩
    else rnd D c rm (S.val a)) g

end HardwareFloatTest.Tiny.A64
