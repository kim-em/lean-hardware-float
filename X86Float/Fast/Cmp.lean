/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Special
public import IEEEFloat.Fast.Cmp

open IEEEFloat

@[expose] public section

/-!
# Fast comparison: the x86 flags and min/max

The comparison `cmpU` and `cmpU_eq` are the core's (`IEEEFloat.Fast.Cmp`).
`cmpDenU` is `Spec.cmpDenormal`, `cmpFlags` the flags of an x86 comparison.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

@[inline] def cmpDenU (C : Consts) (ua ub : UInt64) : Bool :=
  !(isNaNU C ua || isNaNU C ub) && (isSubU C ua || isSubU C ub)

/-- The flags of a comparison. -/
@[inline] def cmpFlags (C : Consts) (inv : Bool) (ua ub : UInt64) : Flags :=
  { invalid := inv, denormal := cmpDenU C ua ub }

section
variable {f : Format}

theorem cmpDenU_eq (hf : Good f) (a b : Bits f) :
    cmpDenU (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = Spec.cmpDenormal f a b := by
  unfold cmpDenU Spec.cmpDenormal
  rw [isNaNU_eq hf, isNaNU_eq hf, isSubU_eq hf, isSubU_eq hf]

theorem ucomiU_eq (hf : Good f) (a b : Bits f) :
    (cmpU (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64,
      cmpFlags (Consts.of f) (isSNaNU (Consts.of f) a.toNat.toUInt64 || isSNaNU (Consts.of f) b.toNat.toUInt64)
        a.toNat.toUInt64 b.toNat.toUInt64) = Ref.ucomi f a b := by
  unfold Ref.ucomi cmpFlags; rw [cmpU_eq hf, isSNaNU_eq hf, isSNaNU_eq hf, cmpDenU_eq hf]

theorem comiU_eq (hf : Good f) (a b : Bits f) :
    (cmpU (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64,
      cmpFlags (Consts.of f) (isNaNU (Consts.of f) a.toNat.toUInt64 || isNaNU (Consts.of f) b.toNat.toUInt64)
        a.toNat.toUInt64 b.toNat.toUInt64) = Ref.comi f a b := by
  unfold Ref.comi cmpFlags; rw [cmpU_eq hf, isNaNU_eq hf, isNaNU_eq hf, cmpDenU_eq hf]

theorem minU_eq (hf : Good f) (a b : Bits f) :
    (if cmpU (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 == .lt then a else b,
      cmpFlags (Consts.of f) (isNaNU (Consts.of f) a.toNat.toUInt64 || isNaNU (Consts.of f) b.toNat.toUInt64)
        a.toNat.toUInt64 b.toNat.toUInt64) = Ref.min f a b := by
  unfold Ref.min cmpFlags; rw [cmpU_eq hf, isNaNU_eq hf, isNaNU_eq hf, cmpDenU_eq hf]

theorem maxU_eq (hf : Good f) (a b : Bits f) :
    (if cmpU (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 == .gt then a else b,
      cmpFlags (Consts.of f) (isNaNU (Consts.of f) a.toNat.toUInt64 || isNaNU (Consts.of f) b.toNat.toUInt64)
        a.toNat.toUInt64 b.toNat.toUInt64) = Ref.max f a b := by
  unfold Ref.max cmpFlags; rw [cmpU_eq hf, isNaNU_eq hf, isNaNU_eq hf, cmpDenU_eq hf]

end

end Fast
end X86Float
