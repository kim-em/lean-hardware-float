/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Ref.Basic
public import X86Float.Ref.Round
public import X86Float.Spec.Ops

@[expose] public section

/-! The pre-split module `X86Float.Ref.Ops`: its architecture-neutral content is in `IEEEFloat.Ref.Basic`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Ref.sint.eq_1
  have := @IEEEFloat.Ref.sumExact.eq_1
  have := @IEEEFloat.Ref.cmp.eq_1
  have := @IEEEFloat.Ref.finiteInt.eq_1
  have := @IEEEFloat.Ref.sqrtChoose.eq_1
  have := @IEEEFloat.Ref.sqrtPos.eq_1
  have := @IEEEFloat.Ref.toInt?.eq_1
  have := @IEEEFloat.Ref.truncate.eq_1
  trivial
namespace X86Float.Ref
export IEEEFloat.Ref (cmp finiteInt sint sqrtChoose sqrtPos sumExact toInt? truncate)
export IEEEFloat.Ref (sint.eq_1 sumExact.eq_1 cmp.eq_1 finiteInt.eq_1 sqrtChoose.eq_1 sqrtPos.eq_1 toInt?.eq_1 truncate.eq_1)
end X86Float.Ref
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.Ref.cmp.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 b_2 : IEEEFloat.Bits b_0),   @Eq.{1} IEEEFloat.Spec.Cmp (IEEEFloat.Ref.cmp b_0 b_1 b_2) (IEEEFloat.Ref.cmp b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Ref.cmp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Ref.finiteInt.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 b_3 : Int) (b_4 : Bool),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.Ref.finiteInt b_0 b_1 b_2 b_3 b_4)     (IEEEFloat.Ref.finiteInt b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Ref.finiteInt); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Ref.sint.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Int (IEEEFloat.Ref.sint b_0 b_1) (IEEEFloat.Ref.sint b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Ref.sint); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Ref.sqrtChoose.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.RoundingMode) (b_1 : Nat) (b_2 b_3 : Int),   @Eq.{1} (Prod.{0, 0} Nat Bool) (IEEEFloat.Ref.sqrtChoose b_0 b_1 b_2 b_3) (IEEEFloat.Ref.sqrtChoose b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Ref.sqrtChoose); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Ref.sqrtPos.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Nat) (b_3 : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.Ref.sqrtPos b_0 b_1 b_2 b_3)     (IEEEFloat.Ref.sqrtPos b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Ref.sqrtPos); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Ref.sumExact.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 b_2 : IEEEFloat.Value b_0),   @Eq.{1} (Prod.{0, 0} Int Int) (IEEEFloat.Ref.sumExact b_0 b_1 b_2) (IEEEFloat.Ref.sumExact b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Ref.sumExact); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Ref.toInt?.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 b_2 : Int) (b_3 : IEEEFloat.Bits b_0),   @Eq.{1} (Option.{0} Int) (IEEEFloat.Ref.toInt? b_0 b_1 b_2 b_3) (IEEEFloat.Ref.toInt? b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Ref.toInt?); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Ref.truncate.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Int (IEEEFloat.Ref.truncate b_0 b_1) (IEEEFloat.Ref.truncate b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Ref.truncate); exact @h) := by intros; rfl
-- END GENERATED ALIASES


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
