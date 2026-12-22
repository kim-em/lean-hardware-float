/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Fast.Csimp
public import IEEEFloat.Fast.RoundIntegral

@[expose] public section

/-!
# binary128: rounding to an integral value

`F128.roundIntegralWith rm exact a` is IEEE 754-2019 §5.9
`roundToIntegral…` at binary128 under `f128Policy`: the operand rounded to
an integral value in direction `rm`, raising inexact when `exact` is set and
the value changed (`roundToIntegralExact`).  A signalling NaN is quieted
with invalid; infinities, zeros and integral values are returned
unchanged.  The C functions `rintl` … `roundevenl` on AArch64 are built on
it (`AArch64Float/C/Round.lean`).  Compiled code runs
`IEEEFloat.Fast.roundIntegralN` through the hook below.
-/

namespace AArch64Float
namespace F128

open IEEEFloat
open IEEEFloat.F128 (lift)

/-- Round to an integral value in direction `rm`; `exact` raises inexact
when the value changes. -/
def roundIntegralWith (rm : RoundingMode) (exact : Bool) (a : F128) : F128 × Flags :=
  lift (IEEEFloat.Spec.roundIntegral f128Policy fmt rm exact a.toBits)

@[simp] theorem roundIntegralWith_fst_toBits (rm : RoundingMode) (exact : Bool) (a : F128) :
    (roundIntegralWith rm exact a).1.toBits =
      (IEEEFloat.Spec.roundIntegral f128Policy fmt rm exact a.toBits).1 :=
  IEEEFloat.F128.toBits_ofBits _

@[simp] theorem roundIntegralWith_snd (rm : RoundingMode) (exact : Bool) (a : F128) :
    (roundIntegralWith rm exact a).2 = (IEEEFloat.Spec.roundIntegral f128Policy fmt rm exact a.toBits).2 :=
  rfl

namespace Fast

/-- `roundIntegralWith` on the integer kernel, with the policy's NaN rule
and its absence of flushing written out, so that compiled code calls no
policy function: a NaN is quieted (invalid for a signalling one), an
infinity is returned, a finite operand goes to `roundIntFinN`. -/
def roundIntegralWith (rm : RoundingMode) (exact : Bool) (a : F128) : F128 × Flags :=
  if a.isNaN then lift (quietG fmt a.toBits, { invalid := a.isSNaN })
  else if a.isFinite then lift (IEEEFloat.Fast.roundIntFinN fmt rm exact a.toBits)
  else (a, {})

theorem roundIntegralN_f128 (rm : RoundingMode) (exact : Bool) (a : Bits fmt) :
    IEEEFloat.Fast.roundIntegralN f128Policy fmt rm exact a =
      if a.isNaN then (quietG fmt a, { invalid := a.isSNaN })
      else if a.isFinite then IEEEFloat.Fast.roundIntFinN fmt rm exact a else (a, {}) := by
  unfold IEEEFloat.Fast.roundIntegralN
  rw [unpack1_f128, nan1_f128]
  cases ha : a.isNaN
  · rw [selectNaN1_none a ha]
    simp only [Bool.false_eq_true, ite_false]
    by_cases hm : a.bexp = fmt.maxBExp
    · have hf : a.isFinite = false := by
        cases h : a.isFinite
        · rfl
        · exact absurd hm ((Bits.isFinite_iff a).1 h)
      simp [hm, hf]
    · have hf : a.isFinite = true := (Bits.isFinite_iff a).2 hm
      simp [hm, hf]
  · unfold selectNaN processNaN
    cases hs : a.isSNaN <;> simp_all [List.find?, quietG_eq]

end Fast

@[csimp] theorem roundIntegralWith_eq_fast : @roundIntegralWith = @Fast.roundIntegralWith := by
  funext rm exact a
  unfold roundIntegralWith Fast.roundIntegralWith
  rw [← IEEEFloat.Fast.roundIntegralN_eq f128Policy wf (by decide) rm exact a.toBits]
  have h := Fast.roundIntegralN_f128 rm exact (a.toBits : Bits fmt)
  refine (congrArg lift h).trans ?_
  unfold IEEEFloat.F128.isNaN IEEEFloat.F128.isSNaN IEEEFloat.F128.isFinite
  split
  · rfl
  · split
    · rfl
    · exact Prod.ext (IEEEFloat.F128.ofBits_toBits a) rfl

end F128
end AArch64Float
