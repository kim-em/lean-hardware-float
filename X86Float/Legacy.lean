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
* the operation helpers: `sumZeroSign`, `finite`, `denormalFlag`, `inf`,
  `zero`, `sqrtCandidates`, `sqrtChoose`, `sqrtPos`, `truncate`, `toInt?`
  (pre-split `Spec.*`).

What remains shared is the IEEE 754 foundation that the policy work did not
touch: formats, `Value`, `decode`/`encode` and the `Bits` predicates,
`Value.rat`, `round`/`roundBits`/`roundToInt`, `Rat'.log2` and
`Format.quantumExp` (the declaration-list comparison of milestone 10 checks
that those definitions are unchanged from the pre-split revision).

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
  let E := Int.fdiv (Rat'.log2 x) 2
  let (r, exact) := sqrtChoose rm x (f.quantumExp E)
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
