/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.LongDoubleBasic
public import AArch64Float.F128

@[expose] public section

/-!
# `long double` bit operations in integer arithmetic

Most `C.LongDouble` operations are `F128` calls and compile through the
hooks of `AArch64Float/F128/Csimp.lean`.  The rest are the generic C
definitions at binary128 (`IEEEFloat.C.fmin`, `fmax`, `copysign` and
`C.signbit` … `C.fpclassify`), which read the operand through `decode`.
This file gives each of them a field-reading implementation over `Nat`
(`AArch64Float.Fast.C.LongDouble`), proves it equal, and installs it with
`@[csimp]`.  It also hooks every `long double` operation that is a direct
`F128` call (see below).
-/

namespace AArch64Float
namespace Fast
namespace C.LongDouble

open IEEEFloat IEEEFloat.Fast.N AArch64Float.Fast.F128
open AArch64Float.F128 (fmt T)

theorem wf : fmt.WF := by decide

/-- The class of an encoding from its fields (`Bits.cls`). -/
@[inline] def clsG (f : Format) (a : Bits f) : FpClass :=
  let C := NC.of f
  let be := bexpN C a.toNat
  let m := fracN C a.toNat
  if be = C.maxBE then (if m = 0 then .infinite else if m / C.qbit % 2 = 1 then .qnan else .snan)
  else if be = 0 then (if m = 0 then .zero else .subnormal) else .normal

theorem clsG_eq {f : Format} (a : Bits f) : clsG f a = a.cls := by
  unfold clsG Bits.cls
  simp only [bexpN_eq, fracN_eq, maxBE_eq]
  rw [decode_fields]
  by_cases h1 : a.bexp = f.maxBExp
  · by_cases h2 : a.frac = 0
    · simp [h1, h2, Value.cls]
    · simp only [h1, h2, ite_true, ite_false, Value.cls, Value.quietBit, NC.of_qbit]
      by_cases h3 : a.frac / 2 ^ (f.fracBits - 1) % 2 = 1 <;> simp [h3]
  · simp only [h1, ite_false, Value.cls]

/-- `fmin` with the comparison of the fast kernels. -/
@[inline] def fminG (f : Format) (a b : Bits f) : Bits f :=
  if isNaNG f a && isNaNG f b then quietG f a
  else if isNaNG f a then b
  else if isNaNG f b then a
  else if isZeroG f a && isZeroG f b then a ||| b
  else match cmpG f a b with
    | .gt => b
    | _ => a

/-- `fmax` with the comparison of the fast kernels. -/
@[inline] def fmaxG (f : Format) (a b : Bits f) : Bits f :=
  if isNaNG f a && isNaNG f b then quietG f a
  else if isNaNG f a then b
  else if isNaNG f b then a
  else if isZeroG f a && isZeroG f b then a &&& b
  else match cmpG f a b with
    | .lt => b
    | _ => a

theorem fminG_eq {f : Format} (hf : f.WF) (a b : Bits f) : fminG f a b = IEEEFloat.C.fmin a b := by
  unfold fminG IEEEFloat.C.fmin
  rw [isNaNG_eq, isNaNG_eq, isZeroG_eq hf, isZeroG_eq hf, quietG_eq, cmpG_eq hf, Ref.cmp_eq_spec]
  split <;> (try rfl)
  split <;> (try rfl)
  split <;> (try rfl)
  split <;> (try rfl)
  cases Spec.cmp f a b <;> rfl

theorem fmaxG_eq {f : Format} (hf : f.WF) (a b : Bits f) : fmaxG f a b = IEEEFloat.C.fmax a b := by
  unfold fmaxG IEEEFloat.C.fmax
  rw [isNaNG_eq, isNaNG_eq, isZeroG_eq hf, isZeroG_eq hf, quietG_eq, cmpG_eq hf, Ref.cmp_eq_spec]
  split <;> (try rfl)
  split <;> (try rfl)
  split <;> (try rfl)
  split <;> (try rfl)
  cases Spec.cmp f a b <;> rfl

/-- The sign mask of binary128. -/
@[inline] def signMask : T := BitVec.ofNat 128 (2 ^ 127)

def fmin (a b : T) : T := fminG fmt a b
def fmax (a b : T) : T := fmaxG fmt a b
def copysign (x y : T) : T := (x &&& ~~~signMask) ||| (y &&& signMask)
def signbit (a : T) : Bool := signbitG fmt a
def isnan (a : T) : Bool := isNaNG fmt a
def isinf (a : T) : Bool := isInfG fmt a
def isfinite (a : T) : Bool := isFiniteG fmt a
def isnormal (a : T) : Bool :=
  match clsG fmt a with
  | .normal => true
  | _ => false
def fpclassify (a : T) : C.FpCategory :=
  match clsG fmt a with
  | .zero => .zero | .subnormal => .subnormal | .normal => .normal | .infinite => .infinite
  | .qnan => .nan | .snan => .nan

def ne (a b : T) : Bool := !Fast.F128.eq a b
def gt (a b : T) : Bool := Fast.F128.lt b a
def ge (a b : T) : Bool := Fast.F128.le b a
def cmpPred (p : CmpPred) (a b : T) : Bool := p.holds (Fast.F128.cmp a b)

/-- `LongDouble.convertEval` (the contract's conversions at round to nearest
even) through the fast conversion kernel. -/
def convertEval (src dst : Format) (a : Bits src) : Bits dst := (convG src dst .nearestEven a).1

/-- `(float) x`, `(double) x`, `(long double) f` and `(long double) d` on
the fast binary128 conversions. -/
def toFloat (a : T) : F32 := F32.ofBits (Fast.F128.toF32 a)
@[inherit_doc toFloat] def toDouble (a : T) : F64 := F64.ofBits (Fast.F128.toF64 a)
@[inherit_doc toFloat] def ofFloat (a : F32) : T := Fast.F128.ofF32 a.toBits
@[inherit_doc toFloat] def ofDouble (a : F64) : T := Fast.F128.ofF64 a.toBits

end C.LongDouble
end Fast

namespace C
namespace LongDouble

open IEEEFloat

@[csimp] theorem fmin_eq_fast : @fmin = @Fast.C.LongDouble.fmin := by
  funext a b; exact (Fast.C.LongDouble.fminG_eq Fast.C.LongDouble.wf a b).symm
@[csimp] theorem fmax_eq_fast : @fmax = @Fast.C.LongDouble.fmax := by
  funext a b; exact (Fast.C.LongDouble.fmaxG_eq Fast.C.LongDouble.wf a b).symm
@[csimp] theorem copysign_eq_fast : @copysign = @Fast.C.LongDouble.copysign := by
  funext a b; rfl
@[csimp] theorem signbit_eq_fast : @signbit = @Fast.C.LongDouble.signbit := by
  funext a; exact (Fast.F128.signbitG_eq (f := F128.fmt) a).symm
@[csimp] theorem isnan_eq_fast : @isnan = @Fast.C.LongDouble.isnan := by
  funext a; exact (Fast.F128.isNaNG_eq (f := F128.fmt) a).symm
@[csimp] theorem isinf_eq_fast : @isinf = @Fast.C.LongDouble.isinf := by
  funext a; exact (Fast.F128.isInfG_eq (f := F128.fmt) a).symm
@[csimp] theorem isfinite_eq_fast : @isfinite = @Fast.C.LongDouble.isfinite := by
  funext a; exact (Fast.F128.isFiniteG_eq (f := F128.fmt) a).symm
@[csimp] theorem isnormal_eq_fast : @isnormal = @Fast.C.LongDouble.isnormal := by
  funext a
  unfold isnormal C.isnormal Fast.C.LongDouble.isnormal
  rw [Fast.C.LongDouble.clsG_eq (f := F128.fmt) a]
  cases Bits.cls (f := F128.fmt) a <;> rfl
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @Fast.C.LongDouble.fpclassify := by
  funext a
  unfold fpclassify C.fpclassify Fast.C.LongDouble.fpclassify
  rw [Fast.C.LongDouble.clsG_eq (f := F128.fmt) a]
  cases Bits.cls (f := F128.fmt) a <;> rfl

/-! ## The direct `F128` calls

A `long double` operation that is an `F128` call is compiled in
`AArch64Float/C/LongDoubleBasic.lean`, where the `F128` hooks are not
visible, and a caller that inlines it gets the unhooked `F128` call.  Each
gets its own hook, to the `F128` fast implementation. -/

@[csimp] theorem add_eq_fast : @add = @Fast.F128.add := by
  funext a b; show F128.add a b = _; rw [F128.add_eq_fast]
@[csimp] theorem sub_eq_fast : @sub = @Fast.F128.sub := by
  funext a b; show F128.sub a b = _; rw [F128.sub_eq_fast]
@[csimp] theorem mul_eq_fast : @mul = @Fast.F128.mul := by
  funext a b; show F128.mul a b = _; rw [F128.mul_eq_fast]
@[csimp] theorem div_eq_fast : @div = @Fast.F128.div := by
  funext a b; show F128.div a b = _; rw [F128.div_eq_fast]
@[csimp] theorem sqrt_eq_fast : @sqrt = @Fast.F128.sqrt := by
  funext a; show F128.sqrt a = _; rw [F128.sqrt_eq_fast]
@[csimp] theorem fma_eq_fast : @fma = @Fast.F128.fma := by
  funext a b c; show F128.fma a b c = _; rw [F128.fma_eq_fast]
@[csimp] theorem neg_eq_fast : @neg = @Fast.F128.neg := by
  funext a; show F128.neg a = _; rw [F128.neg_eq_fast]
@[csimp] theorem fabs_eq_fast : @fabs = @Fast.F128.abs := by
  funext a; show F128.abs a = _; rw [F128.abs_eq_fast]
@[csimp] theorem eq_eq_fast : @eq = @Fast.F128.eq := by
  funext a b; show F128.eq a b = _; rw [F128.eq_eq_fast]
@[csimp] theorem lt_eq_fast : @lt = @Fast.F128.lt := by
  funext a b; show F128.lt a b = _; rw [F128.lt_eq_fast]
@[csimp] theorem le_eq_fast : @le = @Fast.F128.le := by
  funext a b; show F128.le a b = _; rw [F128.le_eq_fast]
@[csimp] theorem toFloat_eq_fast : @toFloat = @Fast.C.LongDouble.toFloat := by
  funext a; show F32.ofBits (F128.toF32 a) = _; rw [F128.toF32_eq_fast]; rfl
@[csimp] theorem toDouble_eq_fast : @toDouble = @Fast.C.LongDouble.toDouble := by
  funext a; show F64.ofBits (F128.toF64 a) = _; rw [F128.toF64_eq_fast]; rfl
@[csimp] theorem ofFloat_eq_fast : @ofFloat = @Fast.C.LongDouble.ofFloat := by
  funext a; show F128.ofF32 a.toBits = _; rw [F128.ofF32_eq_fast]; rfl
@[csimp] theorem ofDouble_eq_fast : @ofDouble = @Fast.C.LongDouble.ofDouble := by
  funext a; show F128.ofF64 a.toBits = _; rw [F128.ofF64_eq_fast]; rfl
@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @Fast.F128.ofInt32 := by
  funext a; show F128.ofInt32 a = _; rw [F128.ofInt32_eq_fast]
@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @Fast.F128.ofInt64 := by
  funext a; show F128.ofInt64 a = _; rw [F128.ofInt64_eq_fast]
@[csimp] theorem ofUInt32_eq_fast : @ofUInt32 = @Fast.F128.ofUInt32 := by
  funext a; show F128.ofUInt32 a = _; rw [F128.ofUInt32_eq_fast]
@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @Fast.F128.ofUInt64 := by
  funext a; show F128.ofUInt64 a = _; rw [F128.ofUInt64_eq_fast]
@[csimp] theorem ofInt128_eq_fast : @ofInt128 = @Fast.F128.ofInt128 := by
  funext a; show F128.ofInt128 a = _; rw [F128.ofInt128_eq_fast]
@[csimp] theorem ofUInt128_eq_fast : @ofUInt128 = @Fast.F128.ofUInt128 := by
  funext a; show F128.ofUInt128 a = _; rw [F128.ofUInt128_eq_fast]
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.F128.toInt32? := by
  funext a; show F128.toInt32? a = _; rw [F128.toInt32?_eq_fast]
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.F128.toInt64? := by
  funext a; show F128.toInt64? a = _; rw [F128.toInt64?_eq_fast]
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.F128.toUInt32? := by
  funext a; show F128.toUInt32? a = _; rw [F128.toUInt32?_eq_fast]
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.F128.toUInt64? := by
  funext a; show F128.toUInt64? a = _; rw [F128.toUInt64?_eq_fast]
@[csimp] theorem toInt128?_eq_fast : @toInt128? = @Fast.F128.toInt128? := by
  funext a; show F128.toInt128? a = _; rw [F128.toInt128?_eq_fast]
@[csimp] theorem toUInt128?_eq_fast : @toUInt128? = @Fast.F128.toUInt128? := by
  funext a; show F128.toUInt128? a = _; rw [F128.toUInt128?_eq_fast]
@[csimp] theorem toInt32AnnexF_eq_fast : @toInt32AnnexF = @Fast.F128.truncInt32 := by
  funext a; show F128.truncInt32 a = _; rw [F128.truncInt32_eq_fast]
@[csimp] theorem toInt64AnnexF_eq_fast : @toInt64AnnexF = @Fast.F128.truncInt64 := by
  funext a; show F128.truncInt64 a = _; rw [F128.truncInt64_eq_fast]
@[csimp] theorem toInt128AnnexF_eq_fast : @toInt128AnnexF = @Fast.F128.truncInt128 := by
  funext a; show F128.truncInt128 a = _; rw [F128.truncInt128_eq_fast]
@[csimp] theorem toUInt32AnnexF_eq_fast : @toUInt32AnnexF = @Fast.F128.truncUInt32 := by
  funext a; show F128.truncUInt32 a = _; rw [F128.truncUInt32_eq_fast]
@[csimp] theorem toUInt64AnnexF_eq_fast : @toUInt64AnnexF = @Fast.F128.truncUInt64 := by
  funext a; show F128.truncUInt64 a = _; rw [F128.truncUInt64_eq_fast]
@[csimp] theorem toUInt128AnnexF_eq_fast : @toUInt128AnnexF = @Fast.F128.truncUInt128 := by
  funext a; show F128.truncUInt128 a = _; rw [F128.truncUInt128_eq_fast]
@[csimp] theorem ne_eq_fast : @ne = @Fast.C.LongDouble.ne := by
  funext a b; show (!F128.eq a b) = _; rw [F128.eq_eq_fast]; rfl
@[csimp] theorem gt_eq_fast : @gt = @Fast.C.LongDouble.gt := by
  funext a b; show F128.lt b a = _; rw [F128.lt_eq_fast]; rfl
@[csimp] theorem ge_eq_fast : @ge = @Fast.C.LongDouble.ge := by
  funext a b; show F128.le b a = _; rw [F128.le_eq_fast]; rfl
@[csimp] theorem cmpPred_eq_fast : @cmpPred = @Fast.C.LongDouble.cmpPred := by
  funext p a b; show p.holds (F128.cmp a b) = _; rw [F128.cmp_eq_fast]; rfl

end LongDouble
end C
end AArch64Float
