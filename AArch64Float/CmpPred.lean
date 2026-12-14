/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Csimp
public import AArch64Float.C.Basic
public import IEEEFloat.CmpPred

@[expose] public section

/-!
# Comparison with a predicate argument (AArch64)

`F16.cmpPred p a b`, `F32.cmpPred p a b`, `F64.cmpPred p a b`: the IEEE
754-2019 §5.11 comparison `a p b` for every predicate `p :
IEEEFloat.CmpPred` (`eq ne lt le gt ge ult ule ugt uge unordered
ordered`), as `Bool`, in the default environment (FPCR = 0).  It is
one `fcmp` (`cmp`, whose compiled code is the fast implementation), its
`NZCV` decoded (`cmpOfNZCV`), then the predicate's truth table
(`IEEEFloat.CmpPred.holds`).  `cmpPredWith env signaling` works in any
environment and adds the flags of the quiet (`fcmp`) or signalling
(`fcmpe`) IEEE operation (`CmpPred.ieeeName`; `unordered` and `ordered` are
quiet only).  The C view's `C.Double.cmpPred` and `C.Single.cmpPred` are
`F64.cmpPred` and `F32.cmpPred`.

Theorems: `cmpPred_eq_spec` (the predicate defined from the specification's
`Spec.eq`, `Spec.lt`, `Spec.le`, `Spec.unordered`); one equation per
predicate in terms of `eq`, `lt`, `le`, `unordered` (`cmpPred_eq`, …,
`cmpPred_uge`); `cmpPred_of_isNaN`; `cmpPred_not`, `cmpPred_swap`,
`cmpPred_ge_iff`; `cmpPredWith_eq_spec`.
-/

namespace AArch64Float

open IEEEFloat

/-- The relation an `NZCV` result of `fcmp` encodes (`nzcv`'s inverse). -/
@[inline] def cmpOfNZCV (v : BitVec 4) : Spec.Cmp :=
  if v == 0b0110#4 then .eq else if v == 0b1000#4 then .lt else if v == 0b0010#4 then .gt
  else .unordered

@[simp] theorem cmpOfNZCV_nzcv (c : Spec.Cmp) : cmpOfNZCV (AArch64Float.Spec.nzcv c) = c := by
  cases c <;> rfl

namespace F16

/-- The §5.11 comparison `a p b` (`IEEEFloat.CmpPred`) in the default
environment: one `fcmp` (`cmp`), decoded from `NZCV`, then the predicate's
truth table.  NaN operands make every ordered predicate false and the others
(`ne`, `unordered` and the unordered-or predicates) true. -/
def cmpPred (p : CmpPred) (a b : BitVec 16) : Bool := p.holds (cmpOfNZCV (cmp a b))

/-- `cmpPred` in the environment `env`, with flags: the IEEE 754-2019
§5.11 operation `p.ieeeName signaling`.  `signaling = false` is the quiet
operation (`compareQuietEqual`, …; `fcmp`, invalid only for a signalling
NaN), `signaling = true` the signalling one (`compareSignalingEqual`, …;
`fcmpe`, invalid for any NaN).  `unordered` and `ordered` have only the
quiet operations `compareQuietUnordered` and `compareQuietOrdered`, so for
them `signaling` has no effect (`CmpPred.signals`). -/
def cmpPredWith (env : Env) (signaling : Bool) (p : CmpPred) (a b : BitVec 16) : Bool × Flags :=
  let r := if p.signals signaling then cmpeWith env a b else cmpWith env a b
  (p.holds (cmpOfNZCV r.1), r.2)

/-- **Against the specification**: `cmpPredWith env` is the predicate
defined from `Spec.eq`, `Spec.lt`, `Spec.le` and `Spec.unordered` at the A64
policy (`CmpPred.spec`), with the flags of `IEEEFloat.Spec.compare` (quiet
for `unordered` and `ordered`). -/
theorem cmpPredWith_eq_spec (env : Env) (signaling : Bool) (p : CmpPred) (a b : BitVec 16) :
    cmpPredWith env signaling p a b =
      (CmpPred.spec (aarch64Policy env) fmt p a b,
        (IEEEFloat.Spec.compare (aarch64Policy env) fmt (p.signals signaling) a b).2) := by
  rw [CmpPred.spec_eq_holds (aarch64Policy env) fmt p a b,
    ← CmpPred.compare_fst (aarch64Policy env) fmt (p.signals signaling) a b]
  unfold cmpPredWith
  cases p.signals signaling <;>
    exact Prod.ext (congrArg p.holds (cmpOfNZCV_nzcv _)) rfl

theorem cmpPred_eq_spec (p : CmpPred) (a b : BitVec 16) :
    cmpPred p a b = CmpPred.spec (aarch64Policy Env.default) fmt p a b :=
  congrArg Prod.fst (cmpPredWith_eq_spec Env.default false p a b)

@[simp] theorem cmpPred_eq (a b : BitVec 16) : cmpPred .eq a b = eq a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ne (a b : BitVec 16) : cmpPred .ne a b = !eq a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_lt (a b : BitVec 16) : cmpPred .lt a b = lt a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_le (a b : BitVec 16) : cmpPred .le a b = le a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_gt (a b : BitVec 16) : cmpPred .gt a b = lt b a := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ge (a b : BitVec 16) : cmpPred .ge a b = le b a := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_unordered (a b : BitVec 16) : cmpPred .unordered a b = unordered a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ordered (a b : BitVec 16) : cmpPred .ordered a b = !unordered a b := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ult (a b : BitVec 16) : cmpPred .ult a b = (unordered a b || lt a b) := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ule (a b : BitVec 16) : cmpPred .ule a b = (unordered a b || le a b) := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_ugt (a b : BitVec 16) : cmpPred .ugt a b = (unordered a b || lt b a) := by
  rw [cmpPred_eq_spec]; rfl
@[simp] theorem cmpPred_uge (a b : BitVec 16) : cmpPred .uge a b = (unordered a b || le b a) := by
  rw [cmpPred_eq_spec]; rfl

/-- A NaN operand: the ordered predicates are false, the others true. -/
theorem cmpPred_of_isNaN (p : CmpPred) {a b : BitVec 16}
    (h : Bits.isNaN (f := fmt) a = true ∨ Bits.isNaN (f := fmt) b = true) :
    cmpPred p a b = !p.isOrdered := by
  rw [cmpPred_eq_spec]; exact CmpPred.spec_of_isNaN _ fmt (by decide) p h

theorem cmpPred_not (p : CmpPred) (a b : BitVec 16) : cmpPred p.not a b = !cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_not _ fmt p a b

theorem cmpPred_swap (p : CmpPred) (a b : BitVec 16) : cmpPred p.swap b a = cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_swap _ fmt p a b

theorem cmpPred_ge_iff (a b : BitVec 16) :
    cmpPred .ge a b = true ↔ unordered a b = false ∧ le b a = true := by
  rw [cmpPred_eq_spec]; exact CmpPred.spec_ge_iff _ fmt a b

theorem cmpPredWith_fst (env : Env) (signaling : Bool) (p : CmpPred) (a b : BitVec 16) :
    (cmpPredWith env signaling p a b).1 = CmpPred.spec (aarch64Policy env) fmt p a b := by
  rw [cmpPredWith_eq_spec]

end F16

namespace F32

/-- The §5.11 comparison `a p b` (`IEEEFloat.CmpPred`) in the default
environment: one `fcmp` (`cmp`), decoded from `NZCV`, then the predicate's
truth table.  NaN operands make every ordered predicate false and the others
(`ne`, `unordered` and the unordered-or predicates) true. -/
def cmpPred (p : CmpPred) (a b : BitVec 32) : Bool := p.holds (cmpOfNZCV (cmp a b))

/-- `cmpPred` in the environment `env`, with flags: the IEEE 754-2019
§5.11 operation `p.ieeeName signaling`.  `signaling = false` is the quiet
operation (`compareQuietEqual`, …; `fcmp`, invalid only for a signalling
NaN), `signaling = true` the signalling one (`compareSignalingEqual`, …;
`fcmpe`, invalid for any NaN).  `unordered` and `ordered` have only the
quiet operations `compareQuietUnordered` and `compareQuietOrdered`, so for
them `signaling` has no effect (`CmpPred.signals`). -/
def cmpPredWith (env : Env) (signaling : Bool) (p : CmpPred) (a b : BitVec 32) : Bool × Flags :=
  let r := if p.signals signaling then cmpeWith env a b else cmpWith env a b
  (p.holds (cmpOfNZCV r.1), r.2)

/-- **Against the specification**: `cmpPredWith env` is the predicate
defined from `Spec.eq`, `Spec.lt`, `Spec.le` and `Spec.unordered` at the A64
policy (`CmpPred.spec`), with the flags of `IEEEFloat.Spec.compare` (quiet
for `unordered` and `ordered`). -/
theorem cmpPredWith_eq_spec (env : Env) (signaling : Bool) (p : CmpPred) (a b : BitVec 32) :
    cmpPredWith env signaling p a b =
      (CmpPred.spec (aarch64Policy env) fmt p a b,
        (IEEEFloat.Spec.compare (aarch64Policy env) fmt (p.signals signaling) a b).2) := by
  rw [CmpPred.spec_eq_holds (aarch64Policy env) fmt p a b,
    ← CmpPred.compare_fst (aarch64Policy env) fmt (p.signals signaling) a b]
  unfold cmpPredWith
  cases p.signals signaling <;>
    exact Prod.ext (congrArg p.holds (cmpOfNZCV_nzcv _)) rfl

theorem cmpPred_eq_spec (p : CmpPred) (a b : BitVec 32) :
    cmpPred p a b = CmpPred.spec (aarch64Policy Env.default) fmt p a b :=
  congrArg Prod.fst (cmpPredWith_eq_spec Env.default false p a b)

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
theorem cmpPred_of_isNaN (p : CmpPred) {a b : BitVec 32}
    (h : Bits.isNaN (f := fmt) a = true ∨ Bits.isNaN (f := fmt) b = true) :
    cmpPred p a b = !p.isOrdered := by
  rw [cmpPred_eq_spec]; exact CmpPred.spec_of_isNaN _ fmt (by decide) p h

theorem cmpPred_not (p : CmpPred) (a b : BitVec 32) : cmpPred p.not a b = !cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_not _ fmt p a b

theorem cmpPred_swap (p : CmpPred) (a b : BitVec 32) : cmpPred p.swap b a = cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_swap _ fmt p a b

theorem cmpPred_ge_iff (a b : BitVec 32) :
    cmpPred .ge a b = true ↔ unordered a b = false ∧ le b a = true := by
  rw [cmpPred_eq_spec]; exact CmpPred.spec_ge_iff _ fmt a b

theorem cmpPredWith_fst (env : Env) (signaling : Bool) (p : CmpPred) (a b : BitVec 32) :
    (cmpPredWith env signaling p a b).1 = CmpPred.spec (aarch64Policy env) fmt p a b := by
  rw [cmpPredWith_eq_spec]

end F32

namespace F64

/-- The §5.11 comparison `a p b` (`IEEEFloat.CmpPred`) in the default
environment: one `fcmp` (`cmp`), decoded from `NZCV`, then the predicate's
truth table.  NaN operands make every ordered predicate false and the others
(`ne`, `unordered` and the unordered-or predicates) true. -/
def cmpPred (p : CmpPred) (a b : BitVec 64) : Bool := p.holds (cmpOfNZCV (cmp a b))

/-- `cmpPred` in the environment `env`, with flags: the IEEE 754-2019
§5.11 operation `p.ieeeName signaling`.  `signaling = false` is the quiet
operation (`compareQuietEqual`, …; `fcmp`, invalid only for a signalling
NaN), `signaling = true` the signalling one (`compareSignalingEqual`, …;
`fcmpe`, invalid for any NaN).  `unordered` and `ordered` have only the
quiet operations `compareQuietUnordered` and `compareQuietOrdered`, so for
them `signaling` has no effect (`CmpPred.signals`). -/
def cmpPredWith (env : Env) (signaling : Bool) (p : CmpPred) (a b : BitVec 64) : Bool × Flags :=
  let r := if p.signals signaling then cmpeWith env a b else cmpWith env a b
  (p.holds (cmpOfNZCV r.1), r.2)

/-- **Against the specification**: `cmpPredWith env` is the predicate
defined from `Spec.eq`, `Spec.lt`, `Spec.le` and `Spec.unordered` at the A64
policy (`CmpPred.spec`), with the flags of `IEEEFloat.Spec.compare` (quiet
for `unordered` and `ordered`). -/
theorem cmpPredWith_eq_spec (env : Env) (signaling : Bool) (p : CmpPred) (a b : BitVec 64) :
    cmpPredWith env signaling p a b =
      (CmpPred.spec (aarch64Policy env) fmt p a b,
        (IEEEFloat.Spec.compare (aarch64Policy env) fmt (p.signals signaling) a b).2) := by
  rw [CmpPred.spec_eq_holds (aarch64Policy env) fmt p a b,
    ← CmpPred.compare_fst (aarch64Policy env) fmt (p.signals signaling) a b]
  unfold cmpPredWith
  cases p.signals signaling <;>
    exact Prod.ext (congrArg p.holds (cmpOfNZCV_nzcv _)) rfl

theorem cmpPred_eq_spec (p : CmpPred) (a b : BitVec 64) :
    cmpPred p a b = CmpPred.spec (aarch64Policy Env.default) fmt p a b :=
  congrArg Prod.fst (cmpPredWith_eq_spec Env.default false p a b)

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
theorem cmpPred_of_isNaN (p : CmpPred) {a b : BitVec 64}
    (h : Bits.isNaN (f := fmt) a = true ∨ Bits.isNaN (f := fmt) b = true) :
    cmpPred p a b = !p.isOrdered := by
  rw [cmpPred_eq_spec]; exact CmpPred.spec_of_isNaN _ fmt (by decide) p h

theorem cmpPred_not (p : CmpPred) (a b : BitVec 64) : cmpPred p.not a b = !cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_not _ fmt p a b

theorem cmpPred_swap (p : CmpPred) (a b : BitVec 64) : cmpPred p.swap b a = cmpPred p a b := by
  rw [cmpPred_eq_spec, cmpPred_eq_spec]; exact CmpPred.spec_swap _ fmt p a b

theorem cmpPred_ge_iff (a b : BitVec 64) :
    cmpPred .ge a b = true ↔ unordered a b = false ∧ le b a = true := by
  rw [cmpPred_eq_spec]; exact CmpPred.spec_ge_iff _ fmt a b

theorem cmpPredWith_fst (env : Env) (signaling : Bool) (p : CmpPred) (a b : BitVec 64) :
    (cmpPredWith env signaling p a b).1 = CmpPred.spec (aarch64Policy env) fmt p a b := by
  rw [cmpPredWith_eq_spec]

end F64

namespace C
open IEEEFloat.C

namespace Double

/-- The §5.11 comparison `a p b`: `F64.cmpPred`, written out so that the
C view's compiled code calls the implementation directly. -/
def cmpPred (p : CmpPred) (a b : T) : Bool := p.holds (cmpOfNZCV (F64.cmp a b))

theorem cmpPred_eq (p : CmpPred) (a b : T) : cmpPred p a b = F64.cmpPred p a b := rfl

end Double

namespace Single

/-- The §5.11 comparison `a p b`: `F32.cmpPred`, written out so that the
C view's compiled code calls the implementation directly. -/
def cmpPred (p : CmpPred) (a b : T) : Bool := p.holds (cmpOfNZCV (F32.cmp a b))

theorem cmpPred_eq (p : CmpPred) (a b : T) : cmpPred p a b = F32.cmpPred p a b := rfl

end Single

end C

end AArch64Float
