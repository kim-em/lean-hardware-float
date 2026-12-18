/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.LongDouble.Basic
public import AArch64Float.F128
public import AArch64Float.C.LongDouble.Fast

@[expose] public section

/-!
# `long double` in the AArch64 C view

The definitions of `AArch64Float.C.LongDouble` (`AArch64Float/C/LongDouble/Basic.lean`)
with the binary128 operations' `@[csimp]` hooks (`AArch64Float.F128`) and the
hooks of the sign, classification and `fmin`/`fmax` operations (`AArch64Float/C/LongDouble/Fast.lean`), so that
a downstream module importing only `AArch64Float.C.LongDouble` (or
`AArch64Float.C`) compiles every `long double` call to the fast
implementation.  The comparison with a predicate argument
(`LongDouble.cmpPred`) is stated here against the specification.
-/

namespace AArch64Float
namespace C
namespace LongDouble

open IEEEFloat

/-- **Against the specification**: `cmpPred` is the predicate defined from
`Spec.eq`, `Spec.lt`, `Spec.le` and `Spec.unordered` at `f128Policy`. -/
theorem cmpPred_eq_spec (p : CmpPred) (a b : T) :
    cmpPred p a b = CmpPred.spec F128.f128Policy F128.fmt p a.toBits b.toBits := by
  rw [CmpPred.spec_eq_holds F128.f128Policy F128.fmt p a.toBits b.toBits,
    ← CmpPred.compare_fst F128.f128Policy F128.fmt false a.toBits b.toBits]; rfl

@[simp] theorem cmpPred_eq (a b : T) : cmpPred .eq a b = eq a b := by rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ne (a b : T) : cmpPred .ne a b = ne a b := by rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_lt (a b : T) : cmpPred .lt a b = lt a b := by rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_le (a b : T) : cmpPred .le a b = le a b := by rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_gt (a b : T) : cmpPred .gt a b = gt a b := by rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ge (a b : T) : cmpPred .ge a b = ge a b := by rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_unordered (a b : T) : cmpPred .unordered a b = F128.unordered a b := by
  rw [cmpPred_eq_spec]; rfl

/-- A NaN operand: the ordered predicates are false, the others true. -/
theorem cmpPred_of_isNaN (p : CmpPred) {a b : T}
    (h : a.isNaN = true ∨ b.isNaN = true) :
    cmpPred p a b = !p.isOrdered := by
  rw [cmpPred_eq_spec]; exact CmpPred.spec_of_isNaN _ F128.fmt rfl p h

theorem cmpPred_not (p : CmpPred) (a b : T) : cmpPred p.not a b = !cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_not _ F128.fmt p a.toBits b.toBits

theorem cmpPred_swap (p : CmpPred) (a b : T) : cmpPred p.swap b a = cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_swap _ F128.fmt p a.toBits b.toBits

end LongDouble
end C
end AArch64Float
