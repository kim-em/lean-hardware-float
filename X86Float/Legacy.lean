/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Policy

@[expose] public section

/-!
# The x86-64 specification as it stood before the core was split out

Verbatim copies, under `X86Float.Legacy`, of the pre-split definitions of
every x86 specification operation whose definition changed when the
operations became generic in a `Policy` (`IEEEFloat.Spec.Generic`):
`add sub mul div sqrt fma fmadd132 fmadd213 fmadd231 convert ofInt cvtt`,
calling the live helpers (`NaN.propagate`, `Spec.finite`, …), so that the
x86 proofs that reason by the pre-split case split can rewrite with
`Spec.add_eq_legacy` and the rest and continue as before.

`X86Float.Legacy.Frozen` has a second copy of the same operations calling
frozen copies of every behaviour-sensitive helper, so that it shares no
helper with the live x86 policy or the generic operations:

* the x86 NaN rules: `quiet`, `defaultNaN`, `propagate`, `invalid`,
  `convertNaN` (pre-split `NaN.quiet`, `NaN.default`, `NaN.propagate`,
  `NaN.invalid`, `NaN.convert`), and `intIndefinite`;
* rounding: `log2`, `roundToInt`, `quantumExp`, `maxQuantumExp`,
  `maxFinite`, `overflowValue`, `isTiny`, `round`, `roundBits` (pre-split
  `Rat'.log2`, `roundToInt`, `Format.quantumExp`, `Format.maxQuantumExp`,
  `Value.maxFinite`, `overflowValue`, `isTiny`, `round`, `roundBits`);
* the operation helpers: `sumZeroSign`, `finite`, `denormalFlag`, `inf`,
  `zero`, `sqrtCandidates`, `sqrtChoose`, `sqrtPos`, `truncate`, `toInt?`
  (pre-split `Spec.*`).

* the encoding layer (milestone 19, copied before `decode` was rebuilt on
  Lean core's `UnpackedFloat`): the format parameters (`Format.fracBits`,
  `width`, `bias`, `maxBExp`, `emax`, `emin`), `Bits`, the `Bits` field
  accessors and predicates, the `Value` functions, `Value.rat`, `decode`
  and `encode`, under their live names inside `Frozen`.

What remains shared are the types: `Format`, `Value`, `Flags`,
`RoundingMode` and `FpClass`.  `tests/lean/X86FloatTest/FrozenCheck.lean`
(run by `scripts/audit.sh`) checks that every definition the frozen copies
reach outside `Legacy.Frozen`, and every frozen copy of the encoding layer,
has the type and value it had at the pre-split revision
(`tests/frozen-foundation.txt`).

`X86Float/Spec/Ops.lean` proves each current operation, the generic
operation at `x86Policy`, equal to both copies for every format, rounding
mode and operand (`Spec.add_eq_legacy`, `Spec.add_eq_frozen` and the rest).
The `_eq_frozen` equations pin the historical result bits and flags: a
change to a live helper (say `Spec.intIndefinite` or `NaN.propagate`) that
changes behaviour breaks them.  Nothing else should use this module.
-/

namespace X86Float

namespace Legacy

section Live

open IEEEFloat.Spec (finite denormalFlag inf zero sumZeroSign sqrtPos toInt?)
open Spec (intIndefinite)

variable (f : Format) (rm : RoundingMode)

/-! ## Arithmetic -/

/-- Addition (`addss`/`addsd`). -/
def add (a b : Bits f) : Bits f × Flags :=
  match NaN.propagate [a, b] with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s == t then (inf f s, {}) else NaN.invalid f
    | .inf s, _ => (inf f s, denormalFlag f [b])
    | _, .inf t => (inf f t, denormalFlag f [a])
    | x, y =>
      let (r, fl) := finite f rm (x.rat + y.rat) (sumZeroSign f rm x y)
      (r, fl ||| denormalFlag f [a, b])

/-- Subtraction (`subss`/`subsd`): `a - b`. -/
def sub (a b : Bits f) : Bits f × Flags :=
  match NaN.propagate [a, b] with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s != t then (inf f s, {}) else NaN.invalid f
    | .inf s, _ => (inf f s, denormalFlag f [b])
    | _, .inf t => (inf f (!t), denormalFlag f [a])
    | x, y =>
      let y' : Value f := match y with | .finite s be m => .finite (!s) be m | v => v
      let (r, fl) := finite f rm (x.rat - y.rat) (sumZeroSign f rm x y')
      (r, fl ||| denormalFlag f [a, b])

/-- Multiplication (`mulss`/`mulsd`). -/
def mul (a b : Bits f) : Bits f × Flags :=
  match NaN.propagate [a, b] with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, y => if y.isZero then NaN.invalid f else (inf f s, denormalFlag f [b])
    | x, .inf _ => if x.isZero then NaN.invalid f else (inf f s, denormalFlag f [a])
    | x, y =>
      let (r, fl) := finite f rm (x.rat * y.rat) s
      (r, fl ||| denormalFlag f [a, b])

/-- Division (`divss`/`divsd`): `a / b`. -/
def div (a b : Bits f) : Bits f × Flags :=
  match NaN.propagate [a, b] with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, .inf _ => NaN.invalid f
    | .inf _, _ => (inf f s, denormalFlag f [b])
    | _, .inf _ => (zero f s, denormalFlag f [a])
    | x, y =>
      if y.isZero then
        if x.isZero then NaN.invalid f else (inf f s, { divByZero := true })
      else
        let (r, fl) := finite f rm (x.rat / y.rat) s
        (r, fl ||| denormalFlag f [a, b])
/-- Square root (`sqrtss`/`sqrtsd`). -/
def sqrt (a : Bits f) : Bits f × Flags :=
  match NaN.propagate [a] with
  | some r => r
  | none =>
    match decode a with
    | .inf false => (inf f false, {})
    | .inf true => NaN.invalid f
    | x =>
      if x.isZero then (a, {})            -- √(±0) = ±0
      else if x.sign then NaN.invalid f   -- negative nonzero
      else let (r, fl) := sqrtPos f rm x.rat; (r, fl ||| denormalFlag f [a])

/-- Fused multiply-add `x * y + z` with a single rounding.  NaN priority is
`x`, then `y`, then `z`.  If any operand is a NaN the result is the
propagated NaN, and invalid is raised only for a signalling NaN: in
particular `0 × ∞ + qNaN` returns `z` with no invalid flag (Intel SDM
Vol. 1 §14.5.2, Table 14-17; AMD Zen 4 agrees).  `0 × ∞` with a non-NaN
addend is invalid with the default NaN. -/
def fma (x y z : Bits f) : Bits f × Flags :=
  let vx := decode x
  let vy := decode y
  let vz := decode z
  let zeroInf := (vx.isZero && vy.isInf) || (vx.isInf && vy.isZero)
  match NaN.propagate [x, y, z] with
  | some r => r
  | none =>
    if zeroInf then NaN.invalid f else
    let ps := vx.sign != vy.sign
    if vx.isInf || vy.isInf then
      -- the product is an infinity of sign ps
      if vz.isInf && vz.sign != ps then NaN.invalid f
      else (inf f ps, denormalFlag f [x, y, z])
    else if vz.isInf then (inf f vz.sign, denormalFlag f [x, y, z])
    else
      let p := vx.rat * vy.rat
      -- the sign of an exact zero: as for a sum of the (signed) product and z
      let zs := if p = 0 && vz.isZero && ps == vz.sign then ps else rm == .down
      let (r, fl) := finite f rm (p + vz.rat) zs
      (r, fl ||| denormalFlag f [x, y, z])

/-- `vfmadd132`: `dest = dest * src3 + src2`; Intel operands `(a, b, c)`
are the destination, second and third source. -/
def fmadd132 (a b c : Bits f) : Bits f × Flags := fma f rm a c b
/-- `vfmadd213`: `dest = src2 * dest + src3`. -/
def fmadd213 (a b c : Bits f) : Bits f × Flags := fma f rm b a c
/-- `vfmadd231`: `dest = src2 * src3 + dest`. -/
def fmadd231 (a b c : Bits f) : Bits f × Flags := fma f rm b c a


/-- Conversion between formats (`cvtss2sd`, `cvtsd2ss`, and generically):
NaNs by `NaN.convert`, infinities and zeros keep their sign, finite values
are rounded. -/
def convert (src dst : Format) (rm : RoundingMode) (a : Bits src) : Bits dst × Flags :=
  match decode a with
  | .nan _ _ => NaN.convert src dst a
  | .inf s => (encode (Value.inf s), {})
  | x =>
    let (r, fl) := finite dst rm x.rat x.sign
    (r, fl ||| { denormal := x.isSubnormal })

/-- Integer to float (`cvtsi2ss`/`cvtsi2sd` and the unsigned sequences):
round the integer; zero gives `+0`. -/
def ofInt (n : Int) : Bits f × Flags := finite f rm n false

/-- `cvttss2si`/`cvttsd2si` at width `w`: truncate; a NaN, an infinity or an
out-of-range input gives the integer indefinite value and raises invalid.
Inexact truncation raises precision.  (No denormal flag.) -/
def cvtt (w : Nat) (a : Bits f) : BitVec w × Flags :=
  match toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => (intIndefinite w, { invalid := true })
  | some t => (BitVec.ofInt w t, { precision := ((t : Rat) != (decode a).rat) })


end Live

/-! ## Frozen copies, sharing no helper with the live specification -/

namespace Frozen

/-! ## Frozen encoding layer (pre-split `X86Float/Format.lean`, `X86Float/Spec/Value.lean`)

Verbatim copies of the format parameters, the `Bits` field accessors and
predicates, the `Value` functions, `decode` and `encode` that the frozen
operations use, so that they share no function with the live encoding
layer (milestone 19 rebuilt `decode` on Lean core's `UnpackedFloat`).
`Frozen.Format`, `Frozen.Value` are the shared types under a local name, so
that dot notation in the frozen code finds these copies; the types
themselves (`Format`, `Value`, `Flags`, `RoundingMode`, `FpClass`) are
still shared, and `FrozenCheck` checks them and these copies against the
pre-split snapshot. -/

/-- The shared `Format` type, under a name whose namespace holds the frozen helpers. -/
abbrev Format := IEEEFloat.Format
/-- The shared `Value` type, under a name whose namespace holds the frozen helpers. -/
abbrev Value (f : Format) := IEEEFloat.Value f

namespace Format

/-- Pre-split `Format.fracBits`. -/
def fracBits (f : Format) : Nat := f.p - 1

/-- Pre-split `Format.width`. -/
def width (f : Format) : Nat := 1 + f.e + f.fracBits

/-- Pre-split `Format.bias`. -/
def bias (f : Format) : Nat := 2 ^ (f.e - 1) - 1

/-- Pre-split `Format.maxBExp`. -/
def maxBExp (f : Format) : Nat := 2 ^ f.e - 1

/-- Pre-split `Format.emax`. -/
def emax (f : Format) : Int := f.bias

/-- Pre-split `Format.emin`. -/
def emin (f : Format) : Int := 1 - (f.bias : Int)

end Format

/-- Pre-split `Bits`. -/
abbrev Bits (f : Format) := BitVec f.width

namespace Bits

variable {f : Format}

/-- Pre-split `Bits.sign`. -/
def sign (b : Bits f) : Bool := b.toNat / 2 ^ (f.e + f.fracBits) % 2 == 1

/-- Pre-split `Bits.bexp`. -/
def bexp (b : Bits f) : Nat := b.toNat / 2 ^ f.fracBits % 2 ^ f.e

/-- Pre-split `Bits.frac`. -/
def frac (b : Bits f) : Nat := b.toNat % 2 ^ f.fracBits

/-- Pre-split `Bits.ofFields`. -/
def ofFields (s : Bool) (be m : Nat) : Bits f :=
  BitVec.ofNat f.width ((if s then 2 ^ (f.e + f.fracBits) else 0) + be * 2 ^ f.fracBits + m)

end Bits

namespace Value

variable {f : Format}

/-- Pre-split `Value.Valid`. -/
def Valid : Value f → Prop
  | .finite _ be m => be < f.maxBExp ∧ m < 2 ^ f.fracBits
  | .inf _ => True
  | .nan _ m => 0 < m ∧ m < 2 ^ f.fracBits

/-- Pre-split `Value.sign`. -/
def sign : Value f → Bool
  | .finite s _ _ => s
  | .inf s => s
  | .nan s _ => s

/-- Pre-split `Value.quietBit`. -/
def quietBit (f : Format) : Nat := 2 ^ (f.fracBits - 1)

/-- Pre-split `Value.cls`. -/
def cls : Value f → FpClass
  | .finite _ be m => if be = 0 then (if m = 0 then .zero else .subnormal) else .normal
  | .inf _ => .infinite
  | .nan _ m => if m / quietBit f % 2 = 1 then .qnan else .snan

def isNaN (v : Value f) : Bool := match v with | .nan _ _ => true | _ => false
def isSNaN (v : Value f) : Bool := v.cls == .snan
def isQNaN (v : Value f) : Bool := v.cls == .qnan
def isInf (v : Value f) : Bool := match v with | .inf _ => true | _ => false
def isFinite (v : Value f) : Bool := match v with | .finite _ _ _ => true | _ => false
def isZero (v : Value f) : Bool := v.cls == .zero
def isSubnormal (v : Value f) : Bool := v.cls == .subnormal

/-- Pre-split `Value.sig`. -/
def sig : Value f → Nat
  | .finite _ be m => if be = 0 then m else 2 ^ f.fracBits + m
  | _ => 0

/-- Pre-split `Value.qexp`. -/
def qexp : Value f → Int
  | .finite _ be _ => ((max be 1 : Nat) : Int) - f.bias - f.fracBits
  | _ => 0

/-- Pre-split `Value.signRat`. -/
def signRat (s : Bool) : Rat := if s then -1 else 1

/-- Pre-split `Value.toRat?`. -/
def toRat? (v : Value f) : Option Rat :=
  match v with
  | .finite s _ _ => some (signRat s * v.sig * (2 : Rat) ^ v.qexp)
  | _ => none

/-- Pre-split `Value.zero`. -/
def zero (s : Bool) : Value f := .finite s 0 0

/-- Pre-split `Value.rat`. -/
def rat (v : Value f) : Rat := (v.toRat?).getD 0

end Value

/-- Pre-split `decode`. -/
def decode {f : Format} (b : Bits f) : Value f :=
  if b.bexp = f.maxBExp then
    (if b.frac = 0 then .inf b.sign else .nan b.sign b.frac)
  else .finite b.sign b.bexp b.frac

/-- Pre-split `encode`. -/
def encode {f : Format} : Value f → Bits f
  | .finite s be m => Bits.ofFields s be m
  | .inf s => Bits.ofFields s f.maxBExp 0
  | .nan s m => Bits.ofFields s f.maxBExp m

namespace Bits

variable {f : Format}

def isNaN (b : Bits f) : Bool := (decode b).isNaN
def isSNaN (b : Bits f) : Bool := (decode b).isSNaN
def isSubnormal (b : Bits f) : Bool := (decode b).isSubnormal

end Bits

/-! ## Frozen helpers: the x86 NaN rules -/

section
variable {f : Format}

/-- The quieted version of a NaN encoding (pre-split `NaN.quiet`). -/
def quiet (a : Bits f) : Bits f := a ||| BitVec.ofNat f.width (2 ^ (f.fracBits - 1))

/-- The default NaN: sign 1, quiet bit, payload 0 (pre-split `NaN.default`). -/
def defaultNaN (f : Format) : Bits f := encode (.nan true (2 ^ (f.fracBits - 1)))

/-- Arithmetic NaN propagation (pre-split `NaN.propagate`). -/
def propagate (ops : List (Bits f)) : Option (Bits f × Flags) :=
  match ops.find? Bits.isNaN with
  | none => none
  | some n => some (quiet n, { invalid := ops.any Bits.isSNaN })

/-- An invalid operation (pre-split `NaN.invalid`). -/
def invalid (f : Format) : Bits f × Flags := (defaultNaN f, { invalid := true })

/-- A NaN converted between formats (pre-split `NaN.convert`). -/
def convertNaN (src dst : Format) (a : Bits src) : Bits dst × Flags :=
  let m := a.frac
  let m' := if src.fracBits ≤ dst.fracBits then m * 2 ^ (dst.fracBits - src.fracBits)
    else m / 2 ^ (src.fracBits - dst.fracBits)
  (encode (.nan a.sign (m' ||| 2 ^ (dst.fracBits - 1))), { invalid := a.isSNaN })

/-- The `w`-bit integer indefinite value `0x80…0` (pre-split `Spec.intIndefinite`). -/
def intIndefinite (w : Nat) : BitVec w := BitVec.ofNat w (2 ^ (w - 1))

end

/-! ## Frozen helpers: rounding (pre-split `X86Float/Spec/Round.lean`)

Verbatim, except that `Format.quantumExp`/`maxQuantumExp` and `Rat'.log2`
are called by their frozen names, and `Value.maxFinite` is frozen as
`maxFinite`. -/

section

/-- `⌊log₂ a⌋` for `a > 0` (pre-split `Rat'.log2`). -/
def log2 (a : Rat) : Int :=
  let k : Int := (Nat.log2 a.num.toNat : Int) - (Nat.log2 a.den : Int)
  if (2 : Rat) ^ k ≤ a then k else k - 1

/-- Round a nonnegative rational to an integer in direction `rm` (pre-split
`roundToInt`). -/
def roundToInt (rm : RoundingMode) (neg : Bool) (x : Rat) : Nat :=
  let t := x.floor.toNat
  let r := x - t
  match rm with
  | .nearestEven =>
    if r < 1/2 then t else if 1/2 < r then t + 1 else if t % 2 = 0 then t else t + 1
  | .nearestAway => if r < 1/2 then t else t + 1
  | .towardZero => t
  | .up => if r = 0 || neg then t else t + 1
  | .down => if r = 0 || !neg then t else t + 1
  | .odd => if r = 0 || t % 2 = 1 then t else t + 1

/-- Pre-split `Format.quantumExp`. -/
def quantumExp (f : Format) (E : Int) : Int := max E f.emin - f.fracBits

/-- Pre-split `Format.maxQuantumExp`. -/
def maxQuantumExp (f : Format) : Int := f.emax - f.fracBits

/-- Pre-split `Value.maxFinite`. -/
def maxFinite (f : Format) (s : Bool) : Value f := .finite s (f.maxBExp - 1) (2 ^ f.fracBits - 1)

/-- The result of an overflow, by direction (pre-split `overflowValue`). -/
def overflowValue (f : Format) (rm : RoundingMode) (neg : Bool) : Value f :=
  match rm with
  | .nearestEven | .nearestAway => .inf neg
  | .towardZero | .odd => maxFinite f neg
  | .up => if neg then maxFinite f true else .inf false
  | .down => if neg then .inf true else maxFinite f false

/-- Tininess after rounding (pre-split `isTiny`). -/
def isTiny (f : Format) (rm : RoundingMode) (q : Rat) : Bool :=
  let neg := decide (q < 0)
  let a := if neg then -q else q
  let Qu := log2 a - f.fracBits
  let mu := roundToInt rm neg (a / (2 : Rat) ^ Qu)
  decide ((mu : Rat) * (2 : Rat) ^ Qu < (2 : Rat) ^ f.emin)

/-- Round a rational to format `f` (pre-split `round`). -/
def round (f : Format) (rm : RoundingMode) (q : Rat) : Value f × Flags :=
  if q = 0 then (Value.zero false, {}) else
  let neg := decide (q < 0)
  let a := if neg then -q else q
  let Q := quantumExp f (log2 a)
  let m := roundToInt rm neg (a / (2 : Rat) ^ Q)
  let inexact := decide ((m : Rat) * (2 : Rat) ^ Q ≠ a)
  -- a carry out of the top bit moves to the next binade
  let (m, Q) := if m = 2 ^ f.p then (2 ^ f.fracBits, Q + 1) else (m, Q)
  if maxQuantumExp f < Q then
    (overflowValue f rm neg, { overflow := true, precision := true })
  else
    let fl : Flags := { precision := inexact, underflow := inexact && isTiny f rm q }
    if m < 2 ^ f.fracBits then
      -- zero or subnormal: the quantum is the subnormal quantum
      (.finite neg 0 m, fl)
    else
      (.finite neg (Q - (f.emin - f.fracBits) + 1).toNat (m - 2 ^ f.fracBits), fl)

/-- Round, then encode (pre-split `roundBits`). -/
def roundBits (f : Format) (rm : RoundingMode) (q : Rat) : Bits f × Flags :=
  let (v, fl) := round f rm q
  (encode v, fl)

end

/-! ## Frozen helpers: the operations (pre-split `Spec.*`) -/

section
variable (f : Format) (rm : RoundingMode)

def sumZeroSign (x y : Value f) : Bool :=
  if x.isZero && y.isZero && x.sign == y.sign then x.sign else rm == .down

def finite (q : Rat) (zs : Bool) : Bits f × Flags :=
  if q = 0 then (encode (Value.zero zs), {}) else roundBits f rm q

def denormalFlag (ops : List (Bits f)) : Flags := { denormal := ops.any Bits.isSubnormal }

def inf (s : Bool) : Bits f := encode (Value.inf s)
def zero (s : Bool) : Bits f := encode (Value.zero s)

def sqrtCandidates (x : Rat) (Q : Int) : Rat × Rat × Nat :=
  let m := Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat
  (m * (2 : Rat) ^ Q, (m + 1) * (2 : Rat) ^ Q, m)

def sqrtChoose (x : Rat) (Q : Int) : Rat × Bool :=
  let (lo, hi, m) := sqrtCandidates x Q
  let exact := lo * lo = x
  let r := if exact then lo else
    match rm with
    | .nearestEven | .nearestAway => if x < ((lo + hi) / 2) * ((lo + hi) / 2) then lo else hi
    | .towardZero | .down => lo
    | .up => hi
    | .odd => if m % 2 = 1 then lo else hi
  (r, exact)

def sqrtPos (x : Rat) : Bits f × Flags :=
  let E := Int.fdiv (log2 x) 2
  let (r, exact) := sqrtChoose rm x (quantumExp f E)
  let tiny := decide ((sqrtChoose rm x (E - f.fracBits)).1 < (2 : Rat) ^ f.emin)
  ((roundBits f rm r).1, { precision := !exact, underflow := !exact && tiny })

def truncate (v : Value f) : Int := if v.sign then -((-v.rat).floor) else v.rat.floor

def toInt? (lo hi : Int) (a : Bits f) : Option Int :=
  match decode a with
  | .finite .. => let t := truncate f (decode a); if lo ≤ t ∧ t ≤ hi then some t else none
  | _ => none

end

variable (f : Format) (rm : RoundingMode)

/-! ## Arithmetic -/

/-- Addition (`addss`/`addsd`). -/
def add (a b : Bits f) : Bits f × Flags :=
  match propagate [a, b] with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s == t then (inf f s, {}) else invalid f
    | .inf s, _ => (inf f s, denormalFlag f [b])
    | _, .inf t => (inf f t, denormalFlag f [a])
    | x, y =>
      let (r, fl) := finite f rm (x.rat + y.rat) (sumZeroSign f rm x y)
      (r, fl ||| denormalFlag f [a, b])

/-- Subtraction (`subss`/`subsd`): `a - b`. -/
def sub (a b : Bits f) : Bits f × Flags :=
  match propagate [a, b] with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s != t then (inf f s, {}) else invalid f
    | .inf s, _ => (inf f s, denormalFlag f [b])
    | _, .inf t => (inf f (!t), denormalFlag f [a])
    | x, y =>
      let y' : Value f := match y with | .finite s be m => .finite (!s) be m | v => v
      let (r, fl) := finite f rm (x.rat - y.rat) (sumZeroSign f rm x y')
      (r, fl ||| denormalFlag f [a, b])

/-- Multiplication (`mulss`/`mulsd`). -/
def mul (a b : Bits f) : Bits f × Flags :=
  match propagate [a, b] with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, y => if y.isZero then invalid f else (inf f s, denormalFlag f [b])
    | x, .inf _ => if x.isZero then invalid f else (inf f s, denormalFlag f [a])
    | x, y =>
      let (r, fl) := finite f rm (x.rat * y.rat) s
      (r, fl ||| denormalFlag f [a, b])

/-- Division (`divss`/`divsd`): `a / b`. -/
def div (a b : Bits f) : Bits f × Flags :=
  match propagate [a, b] with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, .inf _ => invalid f
    | .inf _, _ => (inf f s, denormalFlag f [b])
    | _, .inf _ => (zero f s, denormalFlag f [a])
    | x, y =>
      if y.isZero then
        if x.isZero then invalid f else (inf f s, { divByZero := true })
      else
        let (r, fl) := finite f rm (x.rat / y.rat) s
        (r, fl ||| denormalFlag f [a, b])
/-- Square root (`sqrtss`/`sqrtsd`). -/
def sqrt (a : Bits f) : Bits f × Flags :=
  match propagate [a] with
  | some r => r
  | none =>
    match decode a with
    | .inf false => (inf f false, {})
    | .inf true => invalid f
    | x =>
      if x.isZero then (a, {})            -- √(±0) = ±0
      else if x.sign then invalid f   -- negative nonzero
      else let (r, fl) := sqrtPos f rm x.rat; (r, fl ||| denormalFlag f [a])

/-- Fused multiply-add `x * y + z` with a single rounding.  NaN priority is
`x`, then `y`, then `z`.  If any operand is a NaN the result is the
propagated NaN, and invalid is raised only for a signalling NaN: in
particular `0 × ∞ + qNaN` returns `z` with no invalid flag (Intel SDM
Vol. 1 §14.5.2, Table 14-17; AMD Zen 4 agrees).  `0 × ∞` with a non-NaN
addend is invalid with the default NaN. -/
def fma (x y z : Bits f) : Bits f × Flags :=
  let vx := decode x
  let vy := decode y
  let vz := decode z
  let zeroInf := (vx.isZero && vy.isInf) || (vx.isInf && vy.isZero)
  match propagate [x, y, z] with
  | some r => r
  | none =>
    if zeroInf then invalid f else
    let ps := vx.sign != vy.sign
    if vx.isInf || vy.isInf then
      -- the product is an infinity of sign ps
      if vz.isInf && vz.sign != ps then invalid f
      else (inf f ps, denormalFlag f [x, y, z])
    else if vz.isInf then (inf f vz.sign, denormalFlag f [x, y, z])
    else
      let p := vx.rat * vy.rat
      -- the sign of an exact zero: as for a sum of the (signed) product and z
      let zs := if p = 0 && vz.isZero && ps == vz.sign then ps else rm == .down
      let (r, fl) := finite f rm (p + vz.rat) zs
      (r, fl ||| denormalFlag f [x, y, z])

/-- `vfmadd132`: `dest = dest * src3 + src2`; Intel operands `(a, b, c)`
are the destination, second and third source. -/
def fmadd132 (a b c : Bits f) : Bits f × Flags := fma f rm a c b
/-- `vfmadd213`: `dest = src2 * dest + src3`. -/
def fmadd213 (a b c : Bits f) : Bits f × Flags := fma f rm b a c
/-- `vfmadd231`: `dest = src2 * src3 + dest`. -/
def fmadd231 (a b c : Bits f) : Bits f × Flags := fma f rm b c a


/-- Conversion between formats (`cvtss2sd`, `cvtsd2ss`, and generically):
NaNs by `NaN.convert`, infinities and zeros keep their sign, finite values
are rounded. -/
def convert (src dst : Format) (rm : RoundingMode) (a : Bits src) : Bits dst × Flags :=
  match decode a with
  | .nan _ _ => convertNaN src dst a
  | .inf s => (encode (Value.inf s), {})
  | x =>
    let (r, fl) := finite dst rm x.rat x.sign
    (r, fl ||| { denormal := x.isSubnormal })

/-- Integer to float (`cvtsi2ss`/`cvtsi2sd` and the unsigned sequences):
round the integer; zero gives `+0`. -/
def ofInt (n : Int) : Bits f × Flags := finite f rm n false

/-- `cvttss2si`/`cvttsd2si` at width `w`: truncate; a NaN, an infinity or an
out-of-range input gives the integer indefinite value and raises invalid.
Inexact truncation raises precision.  (No denormal flag.) -/
def cvtt (w : Nat) (a : Bits f) : BitVec w × Flags :=
  match toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => (intIndefinite w, { invalid := true })
  | some t => (BitVec.ofInt w t, { precision := ((t : Rat) != (decode a).rat) })

end Frozen

end Legacy

end X86Float
