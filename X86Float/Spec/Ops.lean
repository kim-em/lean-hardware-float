/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Basic
public import X86Float.Spec.NaN
public import X86Float.Policy

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Spec.Basic`; this module has the x86-specific rest. -/

namespace X86Float.Spec
open IEEEFloat.Spec

/-- The RFLAGS bits set by `ucomis*`/`comis*`: ZF (`0x40`), PF (`0x04`),
CF (`0x01`); OF, SF and AF are cleared. -/
def Cmp.rflags : Cmp → Nat
  | .unordered => 0x45
  | .gt => 0x00
  | .lt => 0x01
  | .eq => 0x40

end X86Float.Spec

/-!
# Specification of the operations

Each operation is an explicit case split on the classes of its operands,
then `round` of the exact rational result.  Results are bits; every
operation also returns the flags it raises with all exceptions masked and
neither DAZ nor FTZ (the environment layer adds those).

Exception priority (Intel SDM Vol. 1 §4.9.2), highest first:
1. invalid caused by a signalling NaN operand;
2. a quiet NaN operand (not an exception, but it suppresses the rest);
3. any other invalid operation, or divide-by-zero;
4. denormal operand;
5. overflow and underflow (with precision);
6. precision.
Only the denormal-operand condition lets lower-priority conditions be
reported as well, so the denormal flag is raised exactly when no condition
of priority 1–3 applies and some operand is subnormal.

Operand order: `add a b` is `addsd` with `a` in the destination register
(the first source) and `b` the second source; similarly for the others.
-/

namespace X86Float

namespace Spec
open IEEEFloat.Spec

variable (f : Format) (rm : RoundingMode)

/-! ## Arithmetic -/

/-- Addition (`addss`/`addsd`). -/
def add (a b : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.add x86Policy f rm a b

/-- Subtraction (`subss`/`subsd`): `a - b`. -/
def sub (a b : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.sub x86Policy f rm a b

/-- Multiplication (`mulss`/`mulsd`). -/
def mul (a b : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.mul x86Policy f rm a b

/-- Division (`divss`/`divsd`): `a / b`. -/
def div (a b : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.div x86Policy f rm a b
/-- Square root (`sqrtss`/`sqrtsd`). -/
def sqrt (a : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.sqrt x86Policy f rm a

/-- Fused multiply-add `x * y + z` with a single rounding.  NaN priority is
`x`, then `y`, then `z`.  If any operand is a NaN the result is the
propagated NaN, and invalid is raised only for a signalling NaN: in
particular `0 × ∞ + qNaN` returns `z` with no invalid flag (Intel SDM
Vol. 1 §14.5.2, Table 14-17; AMD Zen 4 agrees).  `0 × ∞` with a non-NaN
addend is invalid with the default NaN. -/
def fma (x y z : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.fma x86Policy f rm x y z

/-- `vfmadd132`: `dest = dest * src3 + src2`; Intel operands `(a, b, c)`
are the destination, second and third source. -/
def fmadd132 (a b c : Bits f) : Bits f × Flags := fma f rm a c b
/-- `vfmadd213`: `dest = src2 * dest + src3`. -/
def fmadd213 (a b c : Bits f) : Bits f × Flags := fma f rm b a c
/-- `vfmadd231`: `dest = src2 * src3 + dest`. -/
def fmadd231 (a b c : Bits f) : Bits f × Flags := fma f rm b c a
/-- The denormal flag of a comparison: no NaN operand and some subnormal. -/
def cmpDenormal (a b : Bits f) : Bool :=
  !(a.isNaN || b.isNaN) && (a.isSubnormal || b.isSubnormal)

/-- `ucomiss`/`ucomisd`: invalid only for a signalling NaN. -/
def ucomi (a b : Bits f) : Cmp × Flags :=
  (cmp f a b, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b })

/-- `comiss`/`comisd`: invalid for any NaN. -/
def comi (a b : Bits f) : Cmp × Flags :=
  (cmp f a b, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })

/-- IEEE `compareQuietEqual`. -/
def eq (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .eq, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b })
/-- IEEE `compareSignalingLess`. -/
def lt (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .lt, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })
/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .lt || cmp f a b == .eq,
    { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })
/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .unordered, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b })

/-! ## min and max -/

/-- `minss`/`minsd`: `a < b ? a : b`.  When either operand is a NaN, or
both are zeros, the second operand is returned unchanged.  Invalid for any
NaN operand. -/
def min (a b : Bits f) : Bits f × Flags :=
  let r := if cmp f a b == .lt then a else b
  (r, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })

/-- `maxss`/`maxsd`: `a > b ? a : b`, otherwise the second operand. -/
def max (a b : Bits f) : Bits f × Flags :=
  let r := if cmp f a b == .gt then a else b
  (r, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })

/-! ## Conversions -/

/-- Conversion between formats (`cvtss2sd`, `cvtsd2ss`, and generically):
NaNs by `NaN.convert`, infinities and zeros keep their sign, finite values
are rounded. -/
def convert (src dst : Format) (rm : RoundingMode) (a : Bits src) : Bits dst × Flags :=
  IEEEFloat.Spec.convert x86Policy rm src dst a

/-- Integer to float (`cvtsi2ss`/`cvtsi2sd` and the unsigned sequences):
round the integer; zero gives `+0`. -/
def ofInt (n : Int) : Bits f × Flags := IEEEFloat.Spec.ofInt x86Policy f rm n

/-- `cvttss2si`/`cvttsd2si` at width `w`: truncate; a NaN, an infinity or an
out-of-range input gives the integer indefinite value and raises invalid.
Inexact truncation raises precision.  (No denormal flag.) -/
def cvtt (w : Nat) (a : Bits f) : BitVec w × Flags :=
  IEEEFloat.Spec.toInt x86Policy f .towardZero true w a

/-! ## The comparisons are the generic ones at `x86Policy`

`ucomi`/`comi` are `IEEEFloat.Spec.compare` at `x86Policy` (quiet and
signalling), and `eq`, `lt`, `le`, `unordered` the generic IEEE
predicates, by definition; the RFLAGS encoding (`Cmp.rflags`) and
`min`/`max` (which return an operand) are x86's. -/

section
variable (f : Format)
theorem ucomi_eq_generic (a b : Bits f) : ucomi f a b = IEEEFloat.Spec.compare x86Policy f false a b := rfl
theorem comi_eq_generic (a b : Bits f) : comi f a b = IEEEFloat.Spec.compare x86Policy f true a b := rfl
theorem eq_eq_generic (a b : Bits f) : eq f a b = IEEEFloat.Spec.eq x86Policy f a b := rfl
theorem lt_eq_generic (a b : Bits f) : lt f a b = IEEEFloat.Spec.lt x86Policy f a b := rfl
theorem le_eq_generic (a b : Bits f) : le f a b = IEEEFloat.Spec.le x86Policy f a b := rfl
theorem unordered_eq_generic (a b : Bits f) :
    unordered f a b = IEEEFloat.Spec.unordered x86Policy f a b := rfl
end

/-! ## The operations unfolded at `x86Policy`

Each operation is the generic one at `x86Policy`, which has no input or
output flushing, raises the denormal flag and rounds with tininess after
rounding.  These equations state it as the case split with the x86 NaN
rules (`NaN.propagate`, `NaN.invalid`, `NaN.convert`), `Spec.finite`,
`Spec.sqrtPos` and `Spec.toInt?`, all by definitional unfolding. -/

section
open IEEEFloat.Spec (finite denormalFlag inf zero sumZeroSign sqrtPos toInt?)

theorem add_eq_cases (a b : Bits f) : add f rm a b =
    match NaN.propagate [a, b] with
    | some r => r
    | none =>
      match decode a, decode b with
      | .inf s, .inf t => if s == t then (inf f s, {}) else NaN.invalid f
      | .inf s, _ => (inf f s, denormalFlag f [b])
      | _, .inf t => (inf f t, denormalFlag f [a])
      | x, y =>
        let (r, fl) := finite f rm (x.rat + y.rat) (sumZeroSign f rm x y)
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
        let (r, fl) := finite f rm (x.rat - y.rat) (sumZeroSign f rm x y')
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
        let (r, fl) := finite f rm (x.rat * y.rat) s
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
          let (r, fl) := finite f rm (x.rat / y.rat) s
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
        else let (r, fl) := sqrtPos f rm x.rat; (r, fl ||| denormalFlag f [a]) := rfl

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
        let p := vx.rat * vy.rat
        let zs := if p = 0 && vz.isZero && ps == vz.sign then ps else rm == .down
        let (r, fl) := finite f rm (p + vz.rat) zs
        (r, fl ||| denormalFlag f [x, y, z]) := rfl

theorem convert_eq_cases (src dst : Format) (a : Bits src) : convert src dst rm a =
    match decode a with
    | .nan _ _ => NaN.convert src dst a
    | .inf s => (encode (Value.inf s), {})
    | x =>
      let (r, fl) := finite dst rm x.rat x.sign
      (r, fl ||| { denormal := x.isSubnormal }) := rfl

/-- Integer to float is `finite` of the integer, `+0` for zero. -/
theorem ofInt_eq_finite (n : Int) : ofInt f rm n = finite f rm n false := rfl

theorem cvtt_eq_toInt? (w : Nat) (a : Bits f) : cvtt f w a =
    match toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
    | none => (intIndefinite w, { invalid := true })
    | some t => (BitVec.ofInt w t, { precision := ((t : Rat) != (decode a).rat) }) := rfl

end

end Spec

end X86Float
