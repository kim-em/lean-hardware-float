/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Ref.RoundCorrect
public import IEEEFloat.Ref.BasicCorrect
public import X86Float.Ref.Ops

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Ref.RoundCorrect` and `IEEEFloat.Ref.BasicCorrect`; this module has the x86-specific rest. -/

/-!
# Correctness of the reference implementation

The reference implementation (`X86Float.Ref`) computes in exact `Nat`/`Int`
arithmetic; here it is proved equal to the rational specification.
-/

namespace X86Float
namespace Ref
open IEEEFloat.Ref
open RatPow

variable {f : Format}

theorem propagate_none {ops : List (Bits f)} (h : NaN.propagate ops = none) :
    ∀ x ∈ ops, x.isNaN = false := by
  unfold NaN.propagate at h
  split at h
  · rename_i hf
    intro x hx
    have := List.find?_eq_none.mp hf x hx
    simpa using this
  · cases h

theorem add_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.add f rm a b = Spec.add f rm a b :=
  IEEEFloat.Ref.add_eq x86Policy f rm a b

theorem sub_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.sub f rm a b = Spec.sub f rm a b :=
  IEEEFloat.Ref.sub_eq x86Policy f rm a b

theorem mul_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.mul f rm a b = Spec.mul f rm a b :=
  IEEEFloat.Ref.mul_eq x86Policy f rm a b

theorem div_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.div f rm a b = Spec.div f rm a b :=
  IEEEFloat.Ref.div_eq x86Policy f rm (fun a b h => propagate_none h b (by simp)) a b

theorem sqrt_eq (f : Format) (rm : RoundingMode) (a : Bits f) :
    Ref.sqrt f rm a = Spec.sqrt f rm a :=
  IEEEFloat.Ref.sqrt_eq x86Policy f rm (fun a h => propagate_none h a (by simp)) a

theorem fma_eq (f : Format) (rm : RoundingMode) (x y z : Bits f) :
    Ref.fma f rm x y z = Spec.fma f rm x y z :=
  IEEEFloat.Ref.fma_eq x86Policy f rm x y z

theorem convert_eq (src dst : Format) (rm : RoundingMode) (a : Bits src) :
    Ref.convert src dst rm a = Spec.convert src dst rm a :=
  IEEEFloat.Ref.convert_eq x86Policy rm src dst a

theorem ofInt_eq (f : Format) (rm : RoundingMode) (n : Int) :
    Ref.ofInt f rm n = Spec.ofInt f rm n :=
  IEEEFloat.Ref.ofInt_eq x86Policy f rm n
end Ref
end X86Float

namespace X86Float
namespace Ref
open IEEEFloat.Ref
open RatPow

variable {f : Format}

theorem cvtt_eq (f : Format) (w : Nat) (a : Bits f) : Ref.cvtt f w a = Spec.cvtt f w a := by
  simp only [Spec.cvtt_eq_toInt?]; unfold Ref.cvtt
  rw [toInt?_eq]
  cases h : Spec.toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => rfl
  | some t =>
    simp only
    have ht : t = Spec.truncate f (decode a) := by
      unfold Spec.toInt? at h
      split at h
      · simp only at h; split at h
        · cases h; rfl
        · cases h
      · cases h
    subst ht
    congr
    have := truncate_exact_iff f (decode a)
    cases hb : (0 ≤ (decode a).qexp || (decode a).sig % 2 ^ (-(decode a).qexp).toNat = 0) <;>
      rw [hb] at this <;> simp_all

end Ref
end X86Float

namespace X86Float
namespace Ref
open IEEEFloat.Ref
open RatPow

variable {f : Format}

theorem ucomi_eq (f : Format) (a b : Bits f) : Ref.ucomi f a b = Spec.ucomi f a b := by
  unfold Ref.ucomi Spec.ucomi; rw [cmp_eq]

theorem comi_eq (f : Format) (a b : Bits f) : Ref.comi f a b = Spec.comi f a b := by
  unfold Ref.comi Spec.comi; rw [cmp_eq]

theorem min_eq (f : Format) (a b : Bits f) : Ref.min f a b = Spec.min f a b := by
  unfold Ref.min Spec.min; rw [cmp_eq]

theorem max_eq (f : Format) (a b : Bits f) : Ref.max f a b = Spec.max f a b := by
  unfold Ref.max Spec.max; rw [cmp_eq]

end Ref
end X86Float

namespace X86Float
namespace Ref
open IEEEFloat.Ref
open RatPow

variable {f : Format}

end Ref
end X86Float

/-! ## Function-level equalities (for `@[csimp]`) -/

namespace X86Float
namespace Ref
open IEEEFloat.Ref

theorem add_eq_spec : @Ref.add = @Spec.add := by funext f rm a b; exact add_eq f rm a b
theorem sub_eq_spec : @Ref.sub = @Spec.sub := by funext f rm a b; exact sub_eq f rm a b
theorem mul_eq_spec : @Ref.mul = @Spec.mul := by funext f rm a b; exact mul_eq f rm a b
theorem div_eq_spec : @Ref.div = @Spec.div := by funext f rm a b; exact div_eq f rm a b
theorem sqrt_eq_spec : @Ref.sqrt = @Spec.sqrt := by funext f rm a; exact sqrt_eq f rm a
theorem fma_eq_spec : @Ref.fma = @Spec.fma := by funext f rm x y z; exact fma_eq f rm x y z
theorem convert_eq_spec : @Ref.convert = @Spec.convert := by
  funext src dst rm a; exact convert_eq src dst rm a
theorem ofInt_eq_spec : @Ref.ofInt = @Spec.ofInt := by funext f rm n; exact ofInt_eq f rm n
theorem cvtt_eq_spec : @Ref.cvtt = @Spec.cvtt := by funext f w a; exact cvtt_eq f w a
theorem ucomi_eq_spec : @Ref.ucomi = @Spec.ucomi := by funext f a b; exact ucomi_eq f a b
theorem comi_eq_spec : @Ref.comi = @Spec.comi := by funext f a b; exact comi_eq f a b
theorem min_eq_spec : @Ref.min = @Spec.min := by funext f a b; exact min_eq f a b
theorem max_eq_spec : @Ref.max = @Spec.max := by funext f a b; exact max_eq f a b

end Ref
end X86Float
