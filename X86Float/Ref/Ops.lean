/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Ref.Basic
public import IEEEFloat.Ref.Round
public import IEEEFloat.Ref.Generic
public import IEEEFloat.Spec.Round
public import X86Float.Spec.Ops

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Ref.Basic`; this module has the x86-specific rest. -/

/-!
# Reference implementation of the operations

The arithmetic operations and conversions are the generic reference
implementation (`IEEEFloat.Ref`) at `x86Policy`: the specification's case
split on operand classes, with every finite computation done in exact
`Int`/`Nat` arithmetic.  Generic in the format and the rounding mode, and
slow.  Proved equal to the specification in `X86Float/Ref/Correct.lean`.

`IEEEFloat.Ref` has operations of the same names (`add`, …, `ofInt`), which
take a policy: with both `IEEEFloat.Ref` and `X86Float.Ref` open, a bare
`add` is ambiguous, so qualify these names.
-/

namespace X86Float
namespace Ref
open IEEEFloat.Ref

variable (f : Format) (rm : RoundingMode)

open Spec (inf zero denormalFlag)

/-- Addition: the generic reference at `x86Policy`. -/
def add (a b : Bits f) : Bits f × Flags := IEEEFloat.Ref.add x86Policy f rm a b
/-- Subtraction `a - b`: the generic reference at `x86Policy`. -/
def sub (a b : Bits f) : Bits f × Flags := IEEEFloat.Ref.sub x86Policy f rm a b
/-- Multiplication: the generic reference at `x86Policy`. -/
def mul (a b : Bits f) : Bits f × Flags := IEEEFloat.Ref.mul x86Policy f rm a b
/-- Division `a / b`: the generic reference at `x86Policy`. -/
def div (a b : Bits f) : Bits f × Flags := IEEEFloat.Ref.div x86Policy f rm a b
/-- Square root: the generic reference at `x86Policy`. -/
def sqrt (a : Bits f) : Bits f × Flags := IEEEFloat.Ref.sqrt x86Policy f rm a
/-- Fused multiply-add `x * y + z`: the generic reference at `x86Policy`. -/
def fma (x y z : Bits f) : Bits f × Flags := IEEEFloat.Ref.fma x86Policy f rm x y z

/-- `vfmadd132` with Intel operands `(a, b, c)` (as `Spec.fmadd132`). -/
def fmadd132 (a b c : Bits f) : Bits f × Flags := fma f rm a c b
/-- `vfmadd213` (as `Spec.fmadd213`). -/
def fmadd213 (a b c : Bits f) : Bits f × Flags := fma f rm b a c
/-- `vfmadd231` (as `Spec.fmadd231`). -/
def fmadd231 (a b c : Bits f) : Bits f × Flags := fma f rm b c a

/-- Conversion between formats: the generic reference at `x86Policy`. -/
def convert (src dst : Format) (rm : RoundingMode) (a : Bits src) : Bits dst × Flags :=
  IEEEFloat.Ref.convert x86Policy rm src dst a

/-- Integer to float: the generic reference at `x86Policy`. -/
def ofInt (n : Int) : Bits f × Flags := IEEEFloat.Ref.ofInt x86Policy f rm n

/-! ## The operations unfolded at `x86Policy`

The generic reference at `x86Policy` as the case split with the x86 NaN
rules, `Ref.finiteInt`, `Ref.roundBits` and `Ref.sqrtPos`, by definitional
unfolding. -/

theorem add_eq_cases (a b : Bits f) : add f rm a b =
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
        (r, fl ||| denormalFlag f [a, b]) := rfl

theorem sub_eq_cases (a b : Bits f) : sub f rm a b =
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
        (r, fl ||| denormalFlag f [a, b]) := rfl

theorem mul_eq_cases (a b : Bits f) : mul f rm a b =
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
        (r, fl ||| denormalFlag f [a, b]) := rfl

theorem div_eq_cases (a b : Bits f) : div f rm a b =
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
          (r, fl ||| denormalFlag f [a, b]) := rfl

theorem sqrt_eq_cases (a : Bits f) : sqrt f rm a =
    match NaN.propagate [a] with
    | some r => r
    | none =>
      match decode a with
      | .inf false => (inf f false, {})
      | .inf true => NaN.invalid f
      | x =>
        if x.isZero then (a, {})
        else if x.sign then NaN.invalid f
        else let (r, fl) := sqrtPos f rm x.sig x.qexp; (r, fl ||| denormalFlag f [a]) := rfl

theorem fma_eq_cases (x y z : Bits f) : fma f rm x y z =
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
        (r, fl ||| denormalFlag f [x, y, z]) := rfl

theorem convert_eq_cases (src dst : Format) (rm : RoundingMode) (a : Bits src) :
    convert src dst rm a =
    match decode a with
    | .nan _ _ => NaN.convert src dst a
    | .inf s => (encode (Value.inf s), {})
    | x =>
      let (r, fl) := if x.sig = 0 then (encode (Value.zero x.sign), {})
        else roundBits dst rm x.sign x.sig 1 x.qexp
      (r, fl ||| { denormal := x.isSubnormal }) := rfl

theorem ofInt_eq_finiteInt (n : Int) : ofInt f rm n = finiteInt f rm n 0 false := rfl

def cvtt (w : Nat) (a : Bits f) : BitVec w × Flags :=
  let v := decode a
  match toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => (Spec.intIndefinite w, { invalid := true })
  | some t =>
    let exact := 0 ≤ v.qexp || v.sig % 2 ^ (-v.qexp).toNat = 0
    (BitVec.ofInt w t, { precision := !exact })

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
