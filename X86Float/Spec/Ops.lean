/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Basic
public import X86Float.Spec.NaN
public import X86Float.Legacy

@[expose] public section

/-! The pre-split module `X86Float.Spec.Ops`: its architecture-neutral content is in `IEEEFloat.Spec.Basic`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Spec
export IEEEFloat.Spec (Cmp abs cmp denormalFlag finite inf instDecidableEqCmp instInhabitedCmp)
export IEEEFloat.Spec (instReprCmp neg sqrtCandidates sqrtChoose sqrtPos sumZeroSign toInt? truncate)
export IEEEFloat.Spec (zero)
end X86Float.Spec
namespace X86Float.Spec.Cmp
export IEEEFloat.Spec.Cmp (casesOn ctorElim ctorElimType ctorIdx eq gt lt noConfusion)
export IEEEFloat.Spec.Cmp (noConfusionType ofNat ofNat_ctorIdx rec recOn unordered)
end X86Float.Spec.Cmp
namespace X86Float.Spec.Cmp.eq
export IEEEFloat.Spec.Cmp.eq (elim sizeOf_spec)
end X86Float.Spec.Cmp.eq
namespace X86Float.Spec.Cmp.gt
export IEEEFloat.Spec.Cmp.gt (elim sizeOf_spec)
end X86Float.Spec.Cmp.gt
namespace X86Float.Spec.Cmp.lt
export IEEEFloat.Spec.Cmp.lt (elim sizeOf_spec)
end X86Float.Spec.Cmp.lt
namespace X86Float.Spec.Cmp.unordered
export IEEEFloat.Spec.Cmp.unordered (elim sizeOf_spec)
end X86Float.Spec.Cmp.unordered
namespace X86Float.Spec.instInhabitedCmp
export IEEEFloat.Spec.instInhabitedCmp (default)
end X86Float.Spec.instInhabitedCmp
namespace X86Float.Spec.instReprCmp
export IEEEFloat.Spec.instReprCmp (repr)
end X86Float.Spec.instReprCmp
namespace X86Float.Value
export IEEEFloat.Value (rat)
end X86Float.Value
-- END GENERATED ALIASES

namespace X86Float.Spec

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

/-! ## The x86 instance is the pre-split specification

Each operation above is the generic operation at `x86Policy`; each is equal,
by definitional unfolding, to its pre-split definition in
`X86Float.Legacy`, for every format, rounding mode and operand, bits and
flags. -/

theorem add_eq_legacy (a b : Bits f) : add f rm a b = Legacy.add f rm a b := rfl
theorem sub_eq_legacy (a b : Bits f) : sub f rm a b = Legacy.sub f rm a b := rfl
theorem mul_eq_legacy (a b : Bits f) : mul f rm a b = Legacy.mul f rm a b := rfl
theorem div_eq_legacy (a b : Bits f) : div f rm a b = Legacy.div f rm a b := rfl
theorem sqrt_eq_legacy (a : Bits f) : sqrt f rm a = Legacy.sqrt f rm a := rfl
theorem fma_eq_legacy (x y z : Bits f) : fma f rm x y z = Legacy.fma f rm x y z := rfl
theorem fmadd132_eq_legacy (a b c : Bits f) : fmadd132 f rm a b c = Legacy.fmadd132 f rm a b c := rfl
theorem fmadd213_eq_legacy (a b c : Bits f) : fmadd213 f rm a b c = Legacy.fmadd213 f rm a b c := rfl
theorem fmadd231_eq_legacy (a b c : Bits f) : fmadd231 f rm a b c = Legacy.fmadd231 f rm a b c := rfl
theorem convert_eq_legacy (src dst : Format) (a : Bits src) :
    convert src dst rm a = Legacy.convert src dst rm a := rfl
theorem ofInt_eq_legacy (n : Int) : ofInt f rm n = Legacy.ofInt f rm n := rfl
theorem cvtt_eq_legacy (w : Nat) (a : Bits f) : cvtt f w a = Legacy.cvtt f w a := rfl

/-! The same, against the copies in `X86Float.Legacy.Frozen`, which share no
helper (NaN rules, integer indefinite, `finite`, `sqrtPos`, `toInt?`, …)
with the live specification: these pin the pre-split result bits and flags
even if a live helper changes. -/

theorem add_eq_frozen (a b : Bits f) : add f rm a b = Legacy.Frozen.add f rm a b := rfl
theorem sub_eq_frozen (a b : Bits f) : sub f rm a b = Legacy.Frozen.sub f rm a b := rfl
theorem mul_eq_frozen (a b : Bits f) : mul f rm a b = Legacy.Frozen.mul f rm a b := rfl
theorem div_eq_frozen (a b : Bits f) : div f rm a b = Legacy.Frozen.div f rm a b := rfl
theorem sqrt_eq_frozen (a : Bits f) : sqrt f rm a = Legacy.Frozen.sqrt f rm a := rfl
theorem fma_eq_frozen (x y z : Bits f) : fma f rm x y z = Legacy.Frozen.fma f rm x y z := rfl
theorem fmadd132_eq_frozen (a b c : Bits f) :
    fmadd132 f rm a b c = Legacy.Frozen.fmadd132 f rm a b c := rfl
theorem fmadd213_eq_frozen (a b c : Bits f) :
    fmadd213 f rm a b c = Legacy.Frozen.fmadd213 f rm a b c := rfl
theorem fmadd231_eq_frozen (a b c : Bits f) :
    fmadd231 f rm a b c = Legacy.Frozen.fmadd231 f rm a b c := rfl
theorem convert_eq_frozen (src dst : Format) (a : Bits src) :
    convert src dst rm a = Legacy.Frozen.convert src dst rm a := rfl
theorem ofInt_eq_frozen (n : Int) : ofInt f rm n = Legacy.Frozen.ofInt f rm n := rfl
theorem cvtt_eq_frozen (w : Nat) (a : Bits f) : cvtt f w a = Legacy.Frozen.cvtt f w a := rfl

end Spec

end X86Float

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Spec.Cmp
export X86Float.Spec.Cmp (rflags)
end IEEEFloat.Spec.Cmp
-- END GENERATED METHOD ALIASES
