/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Basic
public import X86Float.Spec.NaN
public import X86Float.Legacy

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

-- The pre-split equation lemma of `ofInt`.
private theorem realizeOfIntEqn : True := by
  have := @ofInt.eq_1
  trivial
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

end Spec

/-! Milestone 19 rebuilt `decode` on core's `UnpackedFloat`; the frozen
`decode` is the field reading, which is `IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields`.  The frozen helpers that
decode are rewritten to the live ones, and the rest is definitional. -/

namespace Legacy

theorem frozen_decode_eq : @Frozen.decode = @IEEEFloat.decode := by
  funext f b; rw [IEEEFloat.decode_eq_decodeFields]; rfl

theorem frozen_isNaN_eq : @Frozen.Bits.isNaN = @IEEEFloat.Bits.isNaN := by
  funext f b; show Frozen.Value.isNaN (Frozen.decode b) = _; rw [frozen_decode_eq]; rfl
theorem frozen_isSNaN_eq : @Frozen.Bits.isSNaN = @IEEEFloat.Bits.isSNaN := by
  funext f b; show Frozen.Value.isSNaN (Frozen.decode b) = _; rw [frozen_decode_eq]; rfl
theorem frozen_isSubnormal_eq : @Frozen.Bits.isSubnormal = @IEEEFloat.Bits.isSubnormal := by
  funext f b; show Frozen.Value.isSubnormal (Frozen.decode b) = _; rw [frozen_decode_eq]; rfl

theorem frozen_encode_eq : @Frozen.encode = @IEEEFloat.encode := by
  funext f v; rw [IEEEFloat.encode_eq_encodeFields]; cases v <;> rfl
theorem frozen_defaultNaN_eq : @Frozen.defaultNaN = @NaN.default := by
  funext f; unfold Frozen.defaultNaN; rw [frozen_encode_eq]; rfl
theorem frozen_invalid_eq : @Frozen.invalid = @NaN.invalid := by
  funext f; unfold Frozen.invalid; rw [frozen_defaultNaN_eq]; rfl
theorem frozen_roundBits_eq : @Frozen.roundBits = @IEEEFloat.roundBits := by
  funext f rm q; unfold Frozen.roundBits; rw [frozen_encode_eq]; rfl
theorem frozen_sqrtPos_eq : @Frozen.sqrtPos = @IEEEFloat.Spec.sqrtPos := by
  funext f rm x; unfold Frozen.sqrtPos; rw [frozen_roundBits_eq]; rfl
theorem frozen_finite_eq : @Frozen.finite = @IEEEFloat.Spec.finite := by
  funext f rm q zs; unfold Frozen.finite; rw [frozen_encode_eq, frozen_roundBits_eq]; rfl
theorem frozen_inf_eq : @Frozen.inf = @IEEEFloat.Spec.inf := by
  funext f s; unfold Frozen.inf; rw [frozen_encode_eq]; rfl
theorem frozen_zero_eq : @Frozen.zero = @IEEEFloat.Spec.zero := by
  funext f s; unfold Frozen.zero; rw [frozen_encode_eq]; rfl

theorem frozen_propagate_eq : @Frozen.propagate = @NaN.propagate := by
  funext f ops; unfold Frozen.propagate; rw [frozen_isNaN_eq, frozen_isSNaN_eq]; rfl
theorem frozen_denormalFlag_eq : @Frozen.denormalFlag = @IEEEFloat.Spec.denormalFlag := by
  funext f ops; unfold Frozen.denormalFlag; rw [frozen_isSubnormal_eq]; rfl
theorem frozen_convertNaN_eq : @Frozen.convertNaN = @NaN.convert := by
  funext src dst a; unfold Frozen.convertNaN; rw [frozen_isSNaN_eq, frozen_encode_eq]; rfl
theorem frozen_toInt?_eq : @Frozen.toInt? = @IEEEFloat.Spec.toInt? := by
  funext f lo hi a; unfold Frozen.toInt?; rw [frozen_decode_eq]; rfl

end Legacy

namespace Spec
open IEEEFloat.Spec

variable (f : Format) (rm : RoundingMode)

/-- Unfold a frozen operation, rewrite its decoding helpers to the live ones,
and close by definitional unfolding. -/
local macro "frozen_eq" op:ident : tactic =>
  `(tactic| (unfold $op
             (try rw [Legacy.frozen_propagate_eq]); (try rw [Legacy.frozen_decode_eq])
             (try rw [Legacy.frozen_denormalFlag_eq]); (try rw [Legacy.frozen_convertNaN_eq])
             (try rw [Legacy.frozen_toInt?_eq]); (try rw [Legacy.frozen_finite_eq])
             (try rw [Legacy.frozen_roundBits_eq]); (try rw [Legacy.frozen_inf_eq])
             (try rw [Legacy.frozen_zero_eq]); (try rw [Legacy.frozen_invalid_eq])
             (try rw [Legacy.frozen_sqrtPos_eq])
             (try rw [Legacy.frozen_encode_eq]); rfl))

theorem add_eq_frozen (a b : Bits f) : add f rm a b = Legacy.Frozen.add f rm a b := by
  frozen_eq Legacy.Frozen.add
theorem sub_eq_frozen (a b : Bits f) : sub f rm a b = Legacy.Frozen.sub f rm a b := by
  frozen_eq Legacy.Frozen.sub
theorem mul_eq_frozen (a b : Bits f) : mul f rm a b = Legacy.Frozen.mul f rm a b := by
  frozen_eq Legacy.Frozen.mul
theorem div_eq_frozen (a b : Bits f) : div f rm a b = Legacy.Frozen.div f rm a b := by
  frozen_eq Legacy.Frozen.div
theorem sqrt_eq_frozen (a : Bits f) : sqrt f rm a = Legacy.Frozen.sqrt f rm a := by
  frozen_eq Legacy.Frozen.sqrt
theorem fma_eq_frozen (x y z : Bits f) : fma f rm x y z = Legacy.Frozen.fma f rm x y z := by
  frozen_eq Legacy.Frozen.fma
theorem fmadd132_eq_frozen (a b c : Bits f) :
    fmadd132 f rm a b c = Legacy.Frozen.fmadd132 f rm a b c :=
  fma_eq_frozen f rm a c b
theorem fmadd213_eq_frozen (a b c : Bits f) :
    fmadd213 f rm a b c = Legacy.Frozen.fmadd213 f rm a b c :=
  fma_eq_frozen f rm b a c
theorem fmadd231_eq_frozen (a b c : Bits f) :
    fmadd231 f rm a b c = Legacy.Frozen.fmadd231 f rm a b c :=
  fma_eq_frozen f rm b c a
theorem convert_eq_frozen (src dst : Format) (a : Bits src) :
    convert src dst rm a = Legacy.Frozen.convert src dst rm a := by
  frozen_eq Legacy.Frozen.convert
theorem ofInt_eq_frozen (n : Int) : ofInt f rm n = Legacy.Frozen.ofInt f rm n := by
  frozen_eq Legacy.Frozen.ofInt
theorem cvtt_eq_frozen (w : Nat) (a : Bits f) : cvtt f w a = Legacy.Frozen.cvtt f w a := by
  frozen_eq Legacy.Frozen.cvtt

end Spec

end X86Float

