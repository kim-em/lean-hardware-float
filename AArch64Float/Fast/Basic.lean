/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Ref
public import IEEEFloat.Fast.Add

@[expose] public section

/-!
# The A64 fast implementation

`AArch64Float.Fast.fadd f env a b` and the rest: every A64 instruction of
`AArch64Float.Spec`, with the specification's signature, computed by the
core's policy-generic `UInt64` kernels (`IEEEFloat.Fast.addUP`, …) at
`aarch64Policy env` for the formats the kernels handle (`Fast.Good f`:
binary16, binary32, binary64, bfloat16), and by the reference
implementation (`AArch64Float.Ref`) for other formats.  Each kernel takes
its fast path on finite nonzero operands that input flushing leaves alone
and calls the reference implementation otherwise, so every operand is
covered.

`Fast.fadd_eq_ref` … prove each instruction equal to the reference
implementation, hence to the specification (`Fast.fadd_fn :
@Fast.fadd = @Spec.fadd`, …); `Fast.EnvOps.*` are the trapped-exception
forms.  `AArch64Float/Csimp.lean` makes the public API run this
implementation.
-/

namespace AArch64Float

open IEEEFloat

namespace Fast

variable (f : Format) (env : Env)

/-- The `UInt64` image of an encoding. -/
@[inline] def toU {f : Format} (a : Bits f) : UInt64 := a.toNat.toUInt64

/-- A `UInt64` result as an encoding (`BitVec.ofNat`, without computing the
modulus when the value is in range: `2 ^ f.width` is a closed term). -/
@[inline] def out (r : UInt64 × Flags) : Bits f × Flags :=
  (if h : r.1.toNat < 2 ^ f.width then BitVec.ofNatLT r.1.toNat h else BitVec.ofNat f.width r.1.toNat, r.2)

theorem out_eq (r : UInt64 × Flags) : out f r = (BitVec.ofNat f.width r.1.toNat, r.2) := by
  unfold out; split
  · rename_i h; simp only [Prod.mk.injEq, and_true]; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt h]
  · rfl

/-- `aarch64Policy env`, written out so that its fields reduce when the fast
operations are inlined (`a64P_eq`). -/
@[inline] def a64P (env : Env) : Policy where
  nan := nanRules env.dn
  fmaZeroInfQNaN := true
  tininess := .beforeRounding
  denormalOperand := false
  flushInput := fun f => if f = Format.binary16 then (bif env.fz16 then some {} else none)
    else bif env.fz then some { denormal := true } else none
  flushOutput := fun f => if f = Format.binary16 then (bif env.fz16 then some { underflow := true } else none)
    else bif env.fz then some { underflow := true } else none
  exactTinyUnderflow := env.ufe
  convertHook := fun rm src dst a => bif env.ahp then ahpHook env rm src dst a else none
  intInvalid := saturate

theorem a64P_eq (env : Env) : a64P env = aarch64Policy env := rfl

/-! ## Arithmetic -/

/-- `fadd`. -/
@[inline] def fadd (a b : Bits f) : Bits f × Flags :=
  if IEEEFloat.Fast.Good f then
    let C := IEEEFloat.Fast.Consts.of f
    if IEEEFloat.Fast.fastGuard2 (a64P env) f C (toU a) (toU b) then
      out f (IEEEFloat.Fast.addFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
        ((a64P env).flushOutput f) (a64P env).denormalOperand env.mode (toU a) (toU b) false)
    else Ref.fadd f env a b
  else Ref.fadd f env a b

/-- `fsub`. -/
@[inline] def fsub (a b : Bits f) : Bits f × Flags :=
  if IEEEFloat.Fast.Good f then
    let C := IEEEFloat.Fast.Consts.of f
    if IEEEFloat.Fast.fastGuard2 (a64P env) f C (toU a) (toU b) then
      out f (IEEEFloat.Fast.addFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
        ((a64P env).flushOutput f) (a64P env).denormalOperand env.mode (toU a) (toU b) true)
    else Ref.fsub f env a b
  else Ref.fsub f env a b

theorem fadd_eq_ref (a b : Bits f) : fadd f env a b = Ref.fadd f env a b := by
  unfold fadd
  split
  · rename_i hf
    simp only
    split
    · rename_i hg
      have := IEEEFloat.Fast.addUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf env.mode a b false
      unfold IEEEFloat.Fast.addUP at this
      rw [ite_eq_left (show IEEEFloat.Fast.fastGuard2 (a64P env) f (IEEEFloat.Fast.Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = true from hg)] at this
      rw [out_eq]; exact this
    · rfl
  · rfl

theorem fsub_eq_ref (a b : Bits f) : fsub f env a b = Ref.fsub f env a b := by
  unfold fsub
  split
  · rename_i hf
    simp only
    split
    · rename_i hg
      have := IEEEFloat.Fast.addUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf env.mode a b true
      unfold IEEEFloat.Fast.addUP at this
      rw [ite_eq_left (show IEEEFloat.Fast.fastGuard2 (a64P env) f (IEEEFloat.Fast.Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = true from hg)] at this
      rw [out_eq]; exact this
    · rfl
  · rfl

/-- `fmul`. -/
@[inline] def fmul (a b : Bits f) : Bits f × Flags := Ref.fmul f env a b
/-- `fdiv`. -/
@[inline] def fdiv (a b : Bits f) : Bits f × Flags := Ref.fdiv f env a b
/-- `fsqrt`. -/
@[inline] def fsqrt (a : Bits f) : Bits f × Flags := Ref.fsqrt f env a
/-- `fmadd n m a` = `Va + Vn · Vm`. -/
@[inline] def fmadd (n m a : Bits f) : Bits f × Flags := Ref.fmadd f env n m a

theorem fmul_eq_ref (a b : Bits f) : fmul f env a b = Ref.fmul f env a b := rfl
theorem fdiv_eq_ref (a b : Bits f) : fdiv f env a b = Ref.fdiv f env a b := rfl
theorem fsqrt_eq_ref (a : Bits f) : fsqrt f env a = Ref.fsqrt f env a := rfl
theorem fmadd_eq_ref (n m a : Bits f) : fmadd f env n m a = Ref.fmadd f env n m a := rfl

/-- `fneg`: the sign bit. -/
@[inline] def fneg (a : Bits f) : Bits f := Ref.fneg f a
/-- `fabs`: the sign bit. -/
@[inline] def fabs (a : Bits f) : Bits f := Ref.fabs f a

/-- `fnmul`: the product rounded, then negated. -/
@[inline] def fnmul (a b : Bits f) : Bits f × Flags :=
  let r := fmul f env a b
  (fneg f r.1, r.2)
/-- `fmsub`: `Vn` negated first. -/
@[inline] def fmsub (n m a : Bits f) : Bits f × Flags := fmadd f env (fneg f n) m a
/-- `fnmadd`: `Va` and `Vn` negated first. -/
@[inline] def fnmadd (n m a : Bits f) : Bits f × Flags := fmadd f env (fneg f n) m (fneg f a)
/-- `fnmsub`: `Va` negated first. -/
@[inline] def fnmsub (n m a : Bits f) : Bits f × Flags := fmadd f env n m (fneg f a)

theorem fnmul_eq_ref (a b : Bits f) : fnmul f env a b = Ref.fnmul f env a b := by
  simp only [fnmul, Ref.fnmul, fmul_eq_ref, fneg, Ref.fneg]
theorem fmsub_eq_ref (n m a : Bits f) : fmsub f env n m a = Ref.fmsub f env n m a := by
  simp only [fmsub, Ref.fmsub, fmadd_eq_ref, fneg]
theorem fnmadd_eq_ref (n m a : Bits f) : fnmadd f env n m a = Ref.fnmadd f env n m a := by
  simp only [fnmadd, Ref.fnmadd, fmadd_eq_ref, fneg]
theorem fnmsub_eq_ref (n m a : Bits f) : fnmsub f env n m a = Ref.fnmsub f env n m a := by
  simp only [fnmsub, Ref.fnmsub, fmadd_eq_ref, fneg]

/-! ## min and max -/

@[inline] def fmin (a b : Bits f) : Bits f × Flags := Ref.fmin f env a b
@[inline] def fmax (a b : Bits f) : Bits f × Flags := Ref.fmax f env a b
@[inline] def fminnm (a b : Bits f) : Bits f × Flags := Ref.fminnm f env a b
@[inline] def fmaxnm (a b : Bits f) : Bits f × Flags := Ref.fmaxnm f env a b

theorem fmin_eq_ref (a b : Bits f) : fmin f env a b = Ref.fmin f env a b := rfl
theorem fmax_eq_ref (a b : Bits f) : fmax f env a b = Ref.fmax f env a b := rfl
theorem fminnm_eq_ref (a b : Bits f) : fminnm f env a b = Ref.fminnm f env a b := rfl
theorem fmaxnm_eq_ref (a b : Bits f) : fmaxnm f env a b = Ref.fmaxnm f env a b := rfl

/-! ## Comparisons -/

@[inline] def fcmp (a b : Bits f) : BitVec 4 × Flags := Ref.fcmp f env a b
@[inline] def fcmpe (a b : Bits f) : BitVec 4 × Flags := Ref.fcmpe f env a b

theorem fcmp_eq_ref (a b : Bits f) : fcmp f env a b = Ref.fcmp f env a b := rfl
theorem fcmpe_eq_ref (a b : Bits f) : fcmpe f env a b = Ref.fcmpe f env a b := rfl

@[inline] def eq (a b : Bits f) : Bool × Flags := let r := fcmp f env a b; (r.1 == 0b0110, r.2)
@[inline] def lt (a b : Bits f) : Bool × Flags := let r := fcmpe f env a b; (r.1 == 0b1000, r.2)
@[inline] def le (a b : Bits f) : Bool × Flags :=
  let r := fcmpe f env a b; (r.1 == 0b1000 || r.1 == 0b0110, r.2)
@[inline] def unordered (a b : Bits f) : Bool × Flags := let r := fcmp f env a b; (r.1 == 0b0011, r.2)

theorem eq_eq_ref (a b : Bits f) : eq f env a b = Ref.eq f env a b := by
  simp only [eq, Ref.eq, fcmp_eq_ref]
theorem lt_eq_ref (a b : Bits f) : lt f env a b = Ref.lt f env a b := by
  simp only [lt, Ref.lt, fcmpe_eq_ref]
theorem le_eq_ref (a b : Bits f) : le f env a b = Ref.le f env a b := by
  simp only [le, Ref.le, fcmpe_eq_ref]
theorem unordered_eq_ref (a b : Bits f) : unordered f env a b = Ref.unordered f env a b := by
  simp only [unordered, Ref.unordered, fcmp_eq_ref]

/-! ## Conversions -/

@[inline] def fcvt (src dst : Format) (a : Bits src) : Bits dst × Flags := Ref.fcvt env src dst a
@[inline] def bfcvt (a : Bits Format.binary32) : Bits Format.bfloat16 × Flags := Ref.bfcvt env a
@[inline] def scvtf {w : Nat} (x : BitVec w) : Bits f × Flags := Ref.scvtf f env x
@[inline] def ucvtf {w : Nat} (x : BitVec w) : Bits f × Flags := Ref.ucvtf f env x
@[inline] def toFixed (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) : BitVec w × Flags :=
  Ref.toFixed f env rm signed w a

theorem fcvt_eq_ref (src dst : Format) (a : Bits src) : fcvt env src dst a = Ref.fcvt env src dst a := rfl
theorem bfcvt_eq_ref (a : Bits Format.binary32) : bfcvt env a = Ref.bfcvt env a := rfl
theorem scvtf_eq_ref {w : Nat} (x : BitVec w) : scvtf f env x = Ref.scvtf f env x := rfl
theorem ucvtf_eq_ref {w : Nat} (x : BitVec w) : ucvtf f env x = Ref.ucvtf f env x := rfl
theorem toFixed_eq_ref (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    toFixed f env rm signed w a = Ref.toFixed f env rm signed w a := rfl

/-! ## As functions: equal to the specification -/

theorem fadd_fn : @fadd = @Spec.fadd := by funext; rw [fadd_eq_ref, Ref.fadd_eq_spec]
theorem fsub_fn : @fsub = @Spec.fsub := by funext; rw [fsub_eq_ref, Ref.fsub_eq_spec]
theorem fmul_fn : @fmul = @Spec.fmul := by funext; rw [fmul_eq_ref, Ref.fmul_eq_spec]
theorem fdiv_fn : @fdiv = @Spec.fdiv := by funext; rw [fdiv_eq_ref, Ref.fdiv_eq_spec]
theorem fsqrt_fn : @fsqrt = @Spec.fsqrt := by funext; rw [fsqrt_eq_ref, Ref.fsqrt_eq_spec]
theorem fneg_fn : @fneg = @Spec.fneg := rfl
theorem fabs_fn : @fabs = @Spec.fabs := rfl
theorem fnmul_fn : @fnmul = @Spec.fnmul := by funext; rw [fnmul_eq_ref, Ref.fnmul_eq_spec]
theorem fmadd_fn : @fmadd = @Spec.fmadd := by funext; rw [fmadd_eq_ref, Ref.fmadd_eq_spec]
theorem fmsub_fn : @fmsub = @Spec.fmsub := by funext; rw [fmsub_eq_ref, Ref.fmsub_eq_spec]
theorem fnmadd_fn : @fnmadd = @Spec.fnmadd := by funext; rw [fnmadd_eq_ref, Ref.fnmadd_eq_spec]
theorem fnmsub_fn : @fnmsub = @Spec.fnmsub := by funext; rw [fnmsub_eq_ref, Ref.fnmsub_eq_spec]
theorem fmin_fn : @fmin = @Spec.fmin := by funext; rw [fmin_eq_ref, Ref.fmin_eq_spec]
theorem fmax_fn : @fmax = @Spec.fmax := by funext; rw [fmax_eq_ref, Ref.fmax_eq_spec]
theorem fminnm_fn : @fminnm = @Spec.fminnm := by funext; rw [fminnm_eq_ref, Ref.fminnm_eq_spec]
theorem fmaxnm_fn : @fmaxnm = @Spec.fmaxnm := by funext; rw [fmaxnm_eq_ref, Ref.fmaxnm_eq_spec]
theorem fcmp_fn : @fcmp = @Spec.fcmp := by funext; rw [fcmp_eq_ref, Ref.fcmp_eq_spec]
theorem fcmpe_fn : @fcmpe = @Spec.fcmpe := by funext; rw [fcmpe_eq_ref, Ref.fcmpe_eq_spec]
theorem eq_fn : @eq = @Spec.eq := by funext; rw [eq_eq_ref, Ref.eq_eq_spec]
theorem lt_fn : @lt = @Spec.lt := by funext; rw [lt_eq_ref, Ref.lt_eq_spec]
theorem le_fn : @le = @Spec.le := by funext; rw [le_eq_ref, Ref.le_eq_spec]
theorem unordered_fn : @unordered = @Spec.unordered := by funext; rw [unordered_eq_ref, Ref.unordered_eq_spec]
theorem fcvt_fn : @fcvt = @Spec.fcvt := by funext; rw [fcvt_eq_ref, Ref.fcvt_eq_spec]
theorem bfcvt_fn : @bfcvt = @Spec.bfcvt := by funext; rw [bfcvt_eq_ref, Ref.bfcvt_eq_spec]
theorem scvtf_fn : @scvtf = @Spec.scvtf := by funext; rw [scvtf_eq_ref, Ref.scvtf_eq_spec]
theorem ucvtf_fn : @ucvtf = @Spec.ucvtf := by funext; rw [ucvtf_eq_ref, Ref.ucvtf_eq_spec]
theorem toFixed_fn : @toFixed = @Spec.toFixed := by funext; rw [toFixed_eq_ref, Ref.toFixed_eq_spec]

end Fast

/-! ## Trapped exceptions -/

namespace Fast.EnvOps

open AArch64Float.EnvOps (flushes)

variable (impl : TrapImpl) (f : Format) (env : Env)

@[inline] def fadd (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fadd f env a b)
@[inline] def fsub (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fsub f env a b)
@[inline] def fmul (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmul f env a b)
@[inline] def fdiv (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fdiv f env a b)
@[inline] def fnmul (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fnmul f env a b)
@[inline] def fmin (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmin f env a b)
@[inline] def fmax (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmax f env a b)
@[inline] def fminnm (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fminnm f env a b)
@[inline] def fmaxnm (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmaxnm f env a b)
@[inline] def fsqrt (a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fsqrt f env a)
@[inline] def fmadd (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmadd f env n m a)
@[inline] def fmsub (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmsub f env n m a)
@[inline] def fnmadd (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fnmadd f env n m a)
@[inline] def fnmsub (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fnmsub f env n m a)
@[inline] def fneg (a : Bits f) : Outcome (Bits f) := .ok (Fast.fneg f a) {}
@[inline] def fabs (a : Bits f) : Outcome (Bits f) := .ok (Fast.fabs f a) {}
@[inline] def fcmp (a b : Bits f) : Outcome (BitVec 4) := finish impl env false (Fast.fcmp f env a b)
@[inline] def fcmpe (a b : Bits f) : Outcome (BitVec 4) := finish impl env false (Fast.fcmpe f env a b)
@[inline] def fcvt (src dst : Format) (a : Bits src) : Outcome (Bits dst) :=
  finish impl env (flushes (fcvtPolicy env) dst) (Fast.fcvt env src dst a)
@[inline] def bfcvt (a : Bits Format.binary32) : Outcome (Bits Format.bfloat16) :=
  finish impl env (flushes (aarch64Policy env) Format.bfloat16) (Fast.bfcvt env a)
@[inline] def scvtf {w : Nat} (x : BitVec w) : Outcome (Bits f) := finish impl env false (Fast.scvtf f env x)
@[inline] def ucvtf {w : Nat} (x : BitVec w) : Outcome (Bits f) := finish impl env false (Fast.ucvtf f env x)
@[inline] def toFixed (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) : Outcome (BitVec w) :=
  finish impl env false (Fast.toFixed f env rm signed w a)

theorem fadd_fn : @fadd = @AArch64Float.EnvOps.fadd := by
  funext; simp only [fadd, AArch64Float.EnvOps.fadd, Fast.fadd_fn]
theorem fsub_fn : @fsub = @AArch64Float.EnvOps.fsub := by
  funext; simp only [fsub, AArch64Float.EnvOps.fsub, Fast.fsub_fn]
theorem fmul_fn : @fmul = @AArch64Float.EnvOps.fmul := by
  funext; simp only [fmul, AArch64Float.EnvOps.fmul, Fast.fmul_fn]
theorem fdiv_fn : @fdiv = @AArch64Float.EnvOps.fdiv := by
  funext; simp only [fdiv, AArch64Float.EnvOps.fdiv, Fast.fdiv_fn]
theorem fnmul_fn : @fnmul = @AArch64Float.EnvOps.fnmul := by
  funext; simp only [fnmul, AArch64Float.EnvOps.fnmul, Fast.fnmul_fn]
theorem fmin_fn : @fmin = @AArch64Float.EnvOps.fmin := by
  funext; simp only [fmin, AArch64Float.EnvOps.fmin, Fast.fmin_fn]
theorem fmax_fn : @fmax = @AArch64Float.EnvOps.fmax := by
  funext; simp only [fmax, AArch64Float.EnvOps.fmax, Fast.fmax_fn]
theorem fminnm_fn : @fminnm = @AArch64Float.EnvOps.fminnm := by
  funext; simp only [fminnm, AArch64Float.EnvOps.fminnm, Fast.fminnm_fn]
theorem fmaxnm_fn : @fmaxnm = @AArch64Float.EnvOps.fmaxnm := by
  funext; simp only [fmaxnm, AArch64Float.EnvOps.fmaxnm, Fast.fmaxnm_fn]
theorem fsqrt_fn : @fsqrt = @AArch64Float.EnvOps.fsqrt := by
  funext; simp only [fsqrt, AArch64Float.EnvOps.fsqrt, Fast.fsqrt_fn]
theorem fmadd_fn : @fmadd = @AArch64Float.EnvOps.fmadd := by
  funext; simp only [fmadd, AArch64Float.EnvOps.fmadd, Fast.fmadd_fn]
theorem fmsub_fn : @fmsub = @AArch64Float.EnvOps.fmsub := by
  funext; simp only [fmsub, AArch64Float.EnvOps.fmsub, Fast.fmsub_fn]
theorem fnmadd_fn : @fnmadd = @AArch64Float.EnvOps.fnmadd := by
  funext; simp only [fnmadd, AArch64Float.EnvOps.fnmadd, Fast.fnmadd_fn]
theorem fnmsub_fn : @fnmsub = @AArch64Float.EnvOps.fnmsub := by
  funext; simp only [fnmsub, AArch64Float.EnvOps.fnmsub, Fast.fnmsub_fn]
theorem fcmp_fn : @fcmp = @AArch64Float.EnvOps.fcmp := by
  funext; simp only [fcmp, AArch64Float.EnvOps.fcmp, Fast.fcmp_fn]
theorem fcmpe_fn : @fcmpe = @AArch64Float.EnvOps.fcmpe := by
  funext; simp only [fcmpe, AArch64Float.EnvOps.fcmpe, Fast.fcmpe_fn]
theorem scvtf_fn : @scvtf = @AArch64Float.EnvOps.scvtf := by
  funext; simp only [scvtf, AArch64Float.EnvOps.scvtf, Fast.scvtf_fn]
theorem ucvtf_fn : @ucvtf = @AArch64Float.EnvOps.ucvtf := by
  funext; simp only [ucvtf, AArch64Float.EnvOps.ucvtf, Fast.ucvtf_fn]
theorem toFixed_fn : @toFixed = @AArch64Float.EnvOps.toFixed := by
  funext; simp only [toFixed, AArch64Float.EnvOps.toFixed, Fast.toFixed_fn]
theorem fcvt_fn : @fcvt = @AArch64Float.EnvOps.fcvt := by
  funext; simp only [fcvt, AArch64Float.EnvOps.fcvt, Fast.fcvt_fn]
theorem bfcvt_fn : @bfcvt = @AArch64Float.EnvOps.bfcvt := by
  funext; simp only [bfcvt, AArch64Float.EnvOps.bfcvt, Fast.bfcvt_fn]
theorem fneg_fn : @fneg = @AArch64Float.EnvOps.fneg := rfl
theorem fabs_fn : @fabs = @AArch64Float.EnvOps.fabs := rfl

end Fast.EnvOps

end AArch64Float
