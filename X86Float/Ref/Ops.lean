/-
Copyright (c) 2026 the lean-x86-float contributors. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float.Ref.Round
import X86Float.Spec.Ops

/-!
# Reference implementation of the operations

The same case split on operand classes as the specification
(`X86Float.Spec`), with every finite computation done in exact `Int`/`Nat`
arithmetic: decode, compute the exact result as `±n/d · 2^k`, round with
`Ref.round`, encode.  Generic in the format and the rounding mode, and
slow.  Proved equal to the specification in `X86Float/Ref/Correct.lean`.
-/

namespace X86Float
namespace Ref

variable (f : Format) (rm : RoundingMode)

open Spec (inf zero denormalFlag)

/-- A finite value as a signed integer significand and exponent. -/
def sint (v : Value f) : Int := if v.sign then -(v.sig : Int) else v.sig

/-- Round the exact value `s · 2^k` (`s : Int`); an exact zero gets sign `zs`. -/
def finiteInt (s : Int) (k : Int) (zs : Bool) : Bits f × Flags :=
  if s = 0 then (encode (Value.zero zs), {}) else roundBits f rm (s < 0) s.natAbs 1 k

/-- Exact sum of two finite values, as `(s, k)` with value `s · 2^k`. -/
def sumExact (x y : Value f) : Int × Int :=
  let k := min x.qexp y.qexp
  (sint f x * 2 ^ (x.qexp - k).toNat + sint f y * 2 ^ (y.qexp - k).toNat, k)

def add (a b : Bits f) : Bits f × Flags :=
  match NaN.propagate [a, b] with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s == t then (inf f s, {}) else NaN.invalid f
    | .inf s, _ => (inf f s, denormalFlag f [b])
    | _, .inf t => (inf f t, denormalFlag f [a])
    | x, y =>
      let (s, k) := sumExact f x y
      let (r, fl) := finiteInt f rm s k (Spec.sumZeroSign f rm x y)
      (r, fl ||| denormalFlag f [a, b])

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
      let (s, k) := sumExact f x y'
      let (r, fl) := finiteInt f rm s k (Spec.sumZeroSign f rm x y')
      (r, fl ||| denormalFlag f [a, b])

def mul (a b : Bits f) : Bits f × Flags :=
  match NaN.propagate [a, b] with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, y => if y.isZero then NaN.invalid f else (inf f s, denormalFlag f [b])
    | x, .inf _ => if x.isZero then NaN.invalid f else (inf f s, denormalFlag f [a])
    | x, y =>
      let p := x.sig * y.sig
      let (r, fl) := if p = 0 then (encode (Value.zero s), {})
        else roundBits f rm s p 1 (x.qexp + y.qexp)
      (r, fl ||| denormalFlag f [a, b])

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
        let (r, fl) := if x.sig = 0 then (encode (Value.zero s), {})
          else roundBits f rm s x.sig y.sig (x.qexp - y.qexp)
        (r, fl ||| denormalFlag f [a, b])

/-- The square root of `sig · 2^qexp`, rounded to a multiple of `2^Q` by
direction: `m = isqrt ⌊x / 4^Q⌋`; nearest compares `x / 4^Q` with
`(m + 1/2)²`, i.e. `4N` with `(2m+1)² D`.  Returns the multiple and
exactness. -/
def sqrtChoose (sig : Nat) (qexp Q : Int) : Nat × Bool :=
  let (N, D) := scale sig 1 (qexp - 2 * Q)
  let m := Nat.sqrt (N / D)
  let exact := m * m * D = N
  let r := if exact then m else
    match rm with
    | .nearestEven | .nearestAway => if 4 * N < (2 * m + 1) * (2 * m + 1) * D then m else m + 1
    | .towardZero | .down => m
    | .up => m + 1
    | .odd => if m % 2 = 1 then m else m + 1
  (r, exact)

/-- Square root of the positive value `sig · 2^qexp` (see `Spec.sqrtPos`). -/
def sqrtPos (sig : Nat) (qexp : Int) : Bits f × Flags :=
  let E := Int.fdiv (log2 sig 1 qexp) 2
  let Q := f.quantumExp E
  let (r, exact) := sqrtChoose rm sig qexp Q
  let Qu := E - f.fracBits
  let tiny := Qu < f.emin && (sqrtChoose rm sig qexp Qu).1 < 2 ^ (f.emin - Qu).toNat
  ((roundBits f rm false r 1 Q).1, { precision := !exact, underflow := !exact && tiny })

def sqrt (a : Bits f) : Bits f × Flags :=
  match NaN.propagate [a] with
  | some r => r
  | none =>
    match decode a with
    | .inf false => (inf f false, {})
    | .inf true => NaN.invalid f
    | x =>
      if x.isZero then (a, {})
      else if x.sign then NaN.invalid f
      else let (r, fl) := sqrtPos f rm x.sig x.qexp; (r, fl ||| denormalFlag f [a])

def fma (x y z : Bits f) : Bits f × Flags :=
  let vx := decode x
  let vy := decode y
  let vz := decode z
  let zeroInf := (vx.isZero && vy.isInf) || (vx.isInf && vy.isZero)
  match NaN.propagate [x, y, z] with
  | some (r, fl) =>
    if zeroInf && vz.isQNaN && Spec.fmaZeroInfQNaNInvalid then (r, { fl with invalid := true })
    else (r, fl)
  | none =>
    if zeroInf then NaN.invalid f else
    let ps := vx.sign != vy.sign
    if vx.isInf || vy.isInf then
      if vz.isInf && vz.sign != ps then NaN.invalid f
      else (inf f ps, denormalFlag f [x, y, z])
    else if vz.isInf then (inf f vz.sign, denormalFlag f [x, y, z])
    else
      let p : Int := (if ps then -1 else 1) * ((vx.sig * vy.sig : Nat) : Int)
      let kp := vx.qexp + vy.qexp
      let k := min kp vz.qexp
      let s := p * 2 ^ (kp - k).toNat + sint f vz * 2 ^ (vz.qexp - k).toNat
      let zs := if p = 0 && vz.isZero && ps == vz.sign then ps else rm == .down
      let (r, fl) := finiteInt f rm s k zs
      (r, fl ||| denormalFlag f [x, y, z])

/-- `vfmadd132` with Intel operands `(a, b, c)` (as `Spec.fmadd132`). -/
def fmadd132 (a b c : Bits f) : Bits f × Flags := fma f rm a c b
/-- `vfmadd213` (as `Spec.fmadd213`). -/
def fmadd213 (a b c : Bits f) : Bits f × Flags := fma f rm b a c
/-- `vfmadd231` (as `Spec.fmadd231`). -/
def fmadd231 (a b c : Bits f) : Bits f × Flags := fma f rm b c a

def convert (src dst : Format) (rm : RoundingMode) (a : Bits src) : Bits dst × Flags :=
  match decode a with
  | .nan _ _ => NaN.convert src dst a
  | .inf s => (encode (Value.inf s), {})
  | x =>
    let (r, fl) := if x.sig = 0 then (encode (Value.zero x.sign), {})
      else roundBits dst rm x.sign x.sig 1 x.qexp
    (r, fl ||| { denormal := x.isSubnormal })

def ofInt (n : Int) : Bits f × Flags := finiteInt f rm n 0 false

/-- Truncation toward zero of a finite value, in integer arithmetic. -/
def truncate (v : Value f) : Int :=
  let t : Nat := if 0 ≤ v.qexp then v.sig * 2 ^ v.qexp.toNat else v.sig / 2 ^ (-v.qexp).toNat
  if v.sign then -(t : Int) else t

def toInt? (lo hi : Int) (a : Bits f) : Option Int :=
  match decode a with
  | .finite .. => let t := truncate f (decode a); if lo ≤ t ∧ t ≤ hi then some t else none
  | _ => none

def cvtt (w : Nat) (a : Bits f) : BitVec w × Flags :=
  let v := decode a
  match toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => (Spec.intIndefinite w, { invalid := true })
  | some t =>
    let exact := 0 ≤ v.qexp || v.sig % 2 ^ (-v.qexp).toNat = 0
    (BitVec.ofInt w t, { precision := !exact })

/-- Comparison in integer arithmetic: compare `sint x · 2^(ex-k)` with
`sint y · 2^(ey-k)`. -/
def cmp (a b : Bits f) : Spec.Cmp :=
  let x := decode a
  let y := decode b
  if x.isNaN || y.isNaN then .unordered else
  let key (v : Value f) : Int := match v with | .inf s => if s then -1 else 1 | _ => 0
  if key x < key y then .lt else if key y < key x then .gt
  else if x.isInf then .eq else
  let k := min x.qexp y.qexp
  let sx := sint f x * 2 ^ (x.qexp - k).toNat
  let sy := sint f y * 2 ^ (y.qexp - k).toNat
  if sx < sy then .lt else if sy < sx then .gt else .eq

def ucomi (a b : Bits f) : Spec.Cmp × Flags :=
  (cmp f a b, { invalid := a.isSNaN || b.isSNaN, denormal := Spec.cmpDenormal f a b })
def comi (a b : Bits f) : Spec.Cmp × Flags :=
  (cmp f a b, { invalid := a.isNaN || b.isNaN, denormal := Spec.cmpDenormal f a b })

def min (a b : Bits f) : Bits f × Flags :=
  (if cmp f a b == .lt then a else b, { invalid := a.isNaN || b.isNaN, denormal := Spec.cmpDenormal f a b })
def max (a b : Bits f) : Bits f × Flags :=
  (if cmp f a b == .gt then a else b, { invalid := a.isNaN || b.isNaN, denormal := Spec.cmpDenormal f a b })

end Ref
end X86Float
