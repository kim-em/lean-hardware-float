/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Csimp
public import X86Float.C.Basic
public import X86Float.Fast.C
public import IEEEFloat.CmpPred

open IEEEFloat

@[expose] public section

/-!
# Comparison with a predicate argument (x86)

`F32.cmpPred p a b` / `F64.cmpPred p a b`: the IEEE 754-2019 §5.11
comparison `a p b` for every predicate `p : IEEEFloat.CmpPred` (`eq ne lt
le gt ge ult ule ugt uge unordered ordered`), as `Bool`.
It is one `ucomis*` comparison (`cmp`, whose compiled code is the fast
implementation) followed by the predicate's truth table
(`IEEEFloat.CmpPred.holds`).  `cmpPredWith signaling` adds the flags of the
quiet (`ucomis*`) or signalling (`comis*`) IEEE operation
(`CmpPred.ieeeName`; `unordered` and `ordered` are quiet only).  The C view's
`C.Double.cmpPred` and `C.Single.cmpPred` are the same.

Theorems: `cmpPred_eq_spec` (the predicate defined from the specification's
`Spec.eq`, `Spec.lt`, `Spec.le`, `Spec.unordered`); one equation per
predicate in terms of `eq`, `lt`, `le`, `unordered` (`cmpPred_eq`, …,
`cmpPred_uge`); `cmpPred_of_isNaN` (a NaN operand makes the ordered
predicates false and the others true); `cmpPred_not`, `cmpPred_swap`,
`cmpPred_ge_iff`; `cmpPredWith_eq_spec`.
-/

namespace X86Float

open IEEEFloat (CmpPred)

namespace F64

/-- The §5.11 comparison `a p b` (`IEEEFloat.CmpPred`): one `ucomisd` comparison
(`cmp`), then the predicate's truth table.  NaN operands make every ordered
predicate false and the others (`ne`, `unordered` and the unordered-or
predicates) true. -/
def cmpPred (p : CmpPred) (a b : BitVec 64) : Bool := p.holds (cmp a b)

/-- `cmpPred` with flags: the IEEE 754-2019 §5.11 operation
`p.ieeeName signaling`.  `signaling = false` is the quiet operation
(`compareQuietEqual`, …; `ucomisd`, invalid only for a signalling NaN),
`signaling = true` the signalling one (`compareSignalingEqual`, …;
`comisd`, invalid for any NaN).  `unordered` and `ordered` have only the
quiet operations `compareQuietUnordered` and `compareQuietOrdered`, so for
them `signaling` has no effect (`CmpPred.signals`). -/
def cmpPredWith (signaling : Bool) (p : CmpPred) (a b : BitVec 64) : Bool × Flags :=
  let r := if p.signals signaling then comi a b else ucomi a b
  (p.holds r.1, r.2)

/-- **Against the specification**: `cmpPred` is the predicate defined from
`Spec.eq`, `Spec.lt`, `Spec.le` and `Spec.unordered` (`CmpPred.spec`). -/
theorem cmpPred_eq_spec (p : CmpPred) (a b : BitVec 64) :
    cmpPred p a b = CmpPred.spec x86Policy fmt p a b := by
  exact ((CmpPred.spec_eq_holds x86Policy fmt p a b).trans
    (congrArg p.holds (CmpPred.rel_of_noFlush x86Policy fmt rfl a b))).symm

@[simp] theorem cmpPred_eq (a b : BitVec 64) : cmpPred .eq a b = eq a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ne (a b : BitVec 64) : cmpPred .ne a b = !eq a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_lt (a b : BitVec 64) : cmpPred .lt a b = lt a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_le (a b : BitVec 64) : cmpPred .le a b = le a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_gt (a b : BitVec 64) : cmpPred .gt a b = lt b a := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ge (a b : BitVec 64) : cmpPred .ge a b = le b a := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_unordered (a b : BitVec 64) : cmpPred .unordered a b = unordered a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ordered (a b : BitVec 64) : cmpPred .ordered a b = !unordered a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ult (a b : BitVec 64) : cmpPred .ult a b = (unordered a b || lt a b) := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ule (a b : BitVec 64) : cmpPred .ule a b = (unordered a b || le a b) := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ugt (a b : BitVec 64) : cmpPred .ugt a b = (unordered a b || lt b a) := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_uge (a b : BitVec 64) : cmpPred .uge a b = (unordered a b || le b a) := by
  rw [cmpPred_eq_spec]; rfl

/-- A NaN operand: the ordered predicates are false, the others true. -/
theorem cmpPred_of_isNaN (p : CmpPred) {a b : BitVec 64} (h : isNaN a = true ∨ isNaN b = true) :
    cmpPred p a b = !p.isOrdered := by
  rw [cmpPred_eq_spec]; exact CmpPred.spec_of_isNaN _ fmt rfl p h

theorem cmpPred_not (p : CmpPred) (a b : BitVec 64) : cmpPred p.not a b = !cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_not _ fmt p a b

theorem cmpPred_swap (p : CmpPred) (a b : BitVec 64) : cmpPred p.swap b a = cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_swap _ fmt p a b

theorem cmpPred_ge_iff (a b : BitVec 64) :
    cmpPred .ge a b = true ↔ unordered a b = false ∧ le b a = true := by
  rw [cmpPred_eq_spec]; exact CmpPred.spec_ge_iff _ fmt a b

/-- The flag-returning form: the result of `cmpPred`, the flags of the quiet
or signalling comparison (the quiet one for `unordered` and `ordered`). -/
theorem cmpPredWith_eq_spec (signaling : Bool) (p : CmpPred) (a b : BitVec 64) :
    cmpPredWith signaling p a b =
      (CmpPred.spec x86Policy fmt p a b,
        (IEEEFloat.Spec.compare x86Policy fmt (p.signals signaling) a b).2) := by
  rw [← cmpPred_eq_spec]
  unfold cmpPredWith
  cases p.signals signaling <;> rfl

theorem cmpPredWith_fst (signaling : Bool) (p : CmpPred) (a b : BitVec 64) :
    (cmpPredWith signaling p a b).1 = cmpPred p a b := by
  rw [cmpPredWith_eq_spec, cmpPred_eq_spec]

end F64

namespace F32

/-- The §5.11 comparison `a p b` (`IEEEFloat.CmpPred`): one `ucomiss` comparison
(`cmp`), then the predicate's truth table.  NaN operands make every ordered
predicate false and the others (`ne`, `unordered` and the unordered-or
predicates) true. -/
def cmpPred (p : CmpPred) (a b : BitVec 32) : Bool := p.holds (cmp a b)

/-- `cmpPred` with flags: the IEEE 754-2019 §5.11 operation
`p.ieeeName signaling`.  `signaling = false` is the quiet operation
(`compareQuietEqual`, …; `ucomiss`, invalid only for a signalling NaN),
`signaling = true` the signalling one (`compareSignalingEqual`, …;
`comiss`, invalid for any NaN).  `unordered` and `ordered` have only the
quiet operations `compareQuietUnordered` and `compareQuietOrdered`, so for
them `signaling` has no effect (`CmpPred.signals`). -/
def cmpPredWith (signaling : Bool) (p : CmpPred) (a b : BitVec 32) : Bool × Flags :=
  let r := if p.signals signaling then comi a b else ucomi a b
  (p.holds r.1, r.2)

/-- **Against the specification**: `cmpPred` is the predicate defined from
`Spec.eq`, `Spec.lt`, `Spec.le` and `Spec.unordered` (`CmpPred.spec`). -/
theorem cmpPred_eq_spec (p : CmpPred) (a b : BitVec 32) :
    cmpPred p a b = CmpPred.spec x86Policy fmt p a b := by
  exact ((CmpPred.spec_eq_holds x86Policy fmt p a b).trans
    (congrArg p.holds (CmpPred.rel_of_noFlush x86Policy fmt rfl a b))).symm

@[simp] theorem cmpPred_eq (a b : BitVec 32) : cmpPred .eq a b = eq a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ne (a b : BitVec 32) : cmpPred .ne a b = !eq a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_lt (a b : BitVec 32) : cmpPred .lt a b = lt a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_le (a b : BitVec 32) : cmpPred .le a b = le a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_gt (a b : BitVec 32) : cmpPred .gt a b = lt b a := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ge (a b : BitVec 32) : cmpPred .ge a b = le b a := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_unordered (a b : BitVec 32) : cmpPred .unordered a b = unordered a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ordered (a b : BitVec 32) : cmpPred .ordered a b = !unordered a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ult (a b : BitVec 32) : cmpPred .ult a b = (unordered a b || lt a b) := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ule (a b : BitVec 32) : cmpPred .ule a b = (unordered a b || le a b) := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ugt (a b : BitVec 32) : cmpPred .ugt a b = (unordered a b || lt b a) := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_uge (a b : BitVec 32) : cmpPred .uge a b = (unordered a b || le b a) := by
  rw [cmpPred_eq_spec]; rfl

/-- A NaN operand: the ordered predicates are false, the others true. -/
theorem cmpPred_of_isNaN (p : CmpPred) {a b : BitVec 32} (h : isNaN a = true ∨ isNaN b = true) :
    cmpPred p a b = !p.isOrdered := by
  rw [cmpPred_eq_spec]; exact CmpPred.spec_of_isNaN _ fmt rfl p h

theorem cmpPred_not (p : CmpPred) (a b : BitVec 32) : cmpPred p.not a b = !cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_not _ fmt p a b

theorem cmpPred_swap (p : CmpPred) (a b : BitVec 32) : cmpPred p.swap b a = cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_swap _ fmt p a b

theorem cmpPred_ge_iff (a b : BitVec 32) :
    cmpPred .ge a b = true ↔ unordered a b = false ∧ le b a = true := by
  rw [cmpPred_eq_spec]; exact CmpPred.spec_ge_iff _ fmt a b

/-- The flag-returning form: the result of `cmpPred`, the flags of the quiet
or signalling comparison (the quiet one for `unordered` and `ordered`). -/
theorem cmpPredWith_eq_spec (signaling : Bool) (p : CmpPred) (a b : BitVec 32) :
    cmpPredWith signaling p a b =
      (CmpPred.spec x86Policy fmt p a b,
        (IEEEFloat.Spec.compare x86Policy fmt (p.signals signaling) a b).2) := by
  rw [← cmpPred_eq_spec]
  unfold cmpPredWith
  cases p.signals signaling <;> rfl

theorem cmpPredWith_fst (signaling : Bool) (p : CmpPred) (a b : BitVec 32) :
    (cmpPredWith signaling p a b).1 = cmpPred p a b := by
  rw [cmpPredWith_eq_spec, cmpPred_eq_spec]

end F32

namespace C
open IEEEFloat.C

namespace Double

/-- The §5.11 comparison `a p b` (`F64.cmpPred`). -/
def cmpPred (p : CmpPred) (a b : T) : Bool := F64.cmpPred p a b

end Double

namespace Single

/-- The §5.11 comparison `a p b` (`F32.cmpPred`). -/
def cmpPred (p : CmpPred) (a b : T) : Bool := F32.cmpPred p a b

end Single

end C

end X86Float
