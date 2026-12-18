/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Policy
public import IEEEFloat.Ref.Generic
public import IEEEFloat.Ref.BasicCorrect
public import IEEEFloat.Theory.Tininess

@[expose] public section

/-!
# Alternative half precision in integer arithmetic

The specification's alternative half-precision conversions
(`AArch64Float.toAHP`, `fromAHPTop`, `ahpHook`; `FPCR.AHP = 1`) round over
`Rat`.  `AArch64Float.Ref.toAHPInt`, `Ref.fromAHPTopInt` and `Ref.ahpHookInt` compute
the same results in exact integer arithmetic, with the core's integer
rounding (`IEEEFloat.Ref.roundBitsP` under the policy, `IEEEFloat.Ref.roundWith`
for the AHP binades, and the integer tininess test `IEEEFloat.Ref.log2`),
and are proved equal (`Ref.toAHPInt_eq`, `Ref.fromAHPTopInt_eq`, `Ref.ahpHookInt_eq`).

`Ref.aarch64PolicyInt env` and `Ref.fcvtPolicyInt env` are the A64 policies with
this hook (`Ref.aarch64PolicyInt_eq`, `Ref.fcvtPolicyInt_eq`), and the `@[csimp]`
lemmas `ahpHook_csimp`, `aarch64Policy_csimp` and `fcvtPolicy_csimp` make
every definition compiled after this module (the reference implementation
`AArch64Float.Ref`, the public API's compiled forms and any fast path that
falls back to them) run the integer hook.  The specification itself, and
`decide +kernel` on it, are unchanged.
-/

namespace AArch64Float

open IEEEFloat

namespace Ref
open IEEEFloat.Ref

open RatPow

/-- `AArch64Float.toAHP` in integer arithmetic: the tininess test is the
integer `log2` of the unpacked significand, the subnormal range is rounded
by the policy's integer rounding, and the AHP binades by the integer
`roundWith` in `ahpRoundFmt`. -/
def toAHPInt (env : Env) (rm : RoundingMode) (src dst : Format) (a : Bits src) : Bits dst × Flags :=
  let P := basePolicy { env with fz16 := false }
  let out (n : Nat) : Bits dst := BitVec.ofNat dst.width n
  P.unpack1 a fun a =>
  match decode a with
  | .nan s _ => (out (bif s then 0x8000 else 0), { invalid := true })
  | .inf s => (out (ahpMax s), { invalid := true })
  | x =>
    if x.isZero then (out (bif x.sign then 0x8000 else 0), {})
    else
      if decide (IEEEFloat.Ref.log2 x.sig 1 x.qexp < Format.binary16.emin) then
        let r := IEEEFloat.Ref.roundBitsP P Format.binary16 rm x.sign x.sig 1 x.qexp
        (out r.1.toNat, r.2)
      else
        match IEEEFloat.Ref.roundWith .beforeRounding ahpRoundFmt rm x.sign x.sig 1 x.qexp with
        | (.finite s be m, fl) =>
          if 48 ≤ be then (out (ahpMax s), { invalid := true })
          else (out (Bits.ofFields (f := Format.binary16) s (be - 16) m).toNat, fl)
        | (v, _) => (out (ahpMax v.sign), { invalid := true })

/-- `AArch64Float.fromAHPTop` in integer arithmetic: `±2^16 · (1 + m/2^10)`
is `±(2^10 + m) · 2^6`. -/
def fromAHPTopInt (env : Env) (rm : RoundingMode) (dst : Format) (s : Bool) (m : Nat) :
    Bits dst × Flags :=
  IEEEFloat.Ref.roundBitsP (basePolicy { env with fz16 := false }) dst rm s (1024 + m) 1 6

/-- `AArch64Float.ahpHook` with the integer conversions. -/
def ahpHookInt (env : Env) (rm : RoundingMode) (src dst : Format) (a : Bits src) :
    Option (Bits dst × Flags) :=
  if dst = Format.binary16 ∧ src ≠ Format.binary16 then some (toAHPInt env rm src dst a)
  else if src = Format.binary16 ∧ dst ≠ Format.binary16 ∧ a.bexp = 31 then
    some (fromAHPTopInt env rm dst a.sign a.frac)
  else none

/-- `AArch64Float.aarch64Policy` with the integer AHP hook. -/
def aarch64PolicyInt (env : Env) : Policy :=
  { basePolicy env with
    convertHook := fun rm src dst a => bif env.ahp then ahpHookInt env rm src dst a else none }

/-- `AArch64Float.fcvtPolicy` with the integer AHP hook. -/
def fcvtPolicyInt (env : Env) : Policy := aarch64PolicyInt { env with fz16 := false }

/-! ## Equal to the specification -/

theorem sig_pos_of_not_isZero {f : Format} {s : Bool} {be m : Nat}
    (h : (Value.finite s be m : Value f).isZero = false) : 0 < (Value.finite s be m : Value f).sig :=
  Nat.pos_of_ne_zero (IEEEFloat.Ref.sig_ne_zero_of_not_isZero h)

private theorem rat_finite' {f : Format} (s : Bool) (be m : Nat) :
    (Value.finite s be m : Value f).rat =
      Value.signRat s * ((((Value.finite s be m : Value f).sig : Nat) : Rat) / ((1 : Nat) : Rat)) *
        2 ^ (Value.finite s be m : Value f).qexp := by
  rw [IEEEFloat.Ref.rat_eq]
  simp only [Value.sign]
  grind

/-- **`toAHPInt` in integer arithmetic is the specification's.** -/
theorem toAHPInt_eq (env : Env) (rm : RoundingMode) (src dst : Format) (a : Bits src) :
    toAHPInt env rm src dst a = AArch64Float.toAHP env rm src dst a := by
  unfold toAHPInt AArch64Float.toAHP
  dsimp only
  congr 1; funext a
  cases decode a with
  | nan => rfl
  | inf => rfl
  | finite s be m =>
    simp only
    split
    · rfl
    rename_i hz
    have hpos := sig_pos_of_not_isZero (by simpa using hz)
    have hT := IEEEFloat.Ref.isTinyBefore_eq Format.binary16 s (Value.finite s be m : Value src).sig 1
      (Value.finite s be m : Value src).qexp Nat.one_pos hpos
    rw [← rat_finite'] at hT
    unfold isTinyBefore at hT
    have hq0 : (Value.finite s be m : Value src).rat ≠ 0 := by
      rw [rat_finite']
      have h1 : (0 : Rat) < (((Value.finite s be m : Value src).sig : Nat) : Rat) / ((1 : Nat) : Rat) :=
        IEEEFloat.Ref.natDiv_pos hpos Nat.one_pos
      have h2 := two_zpow_pos (Value.finite s be m : Value src).qexp
      have h3 := Rat.mul_pos h1 h2
      cases s <;> simp [Value.signRat] <;> grind
    have hiff := hT
    simp only [decide_eq_decide] at hiff
    have hs : (Value.finite s be m : Value src).sign = s := rfl
    by_cases hl : IEEEFloat.Ref.log2 (Value.finite s be m : Value src).sig 1
        (Value.finite s be m : Value src).qexp < Format.binary16.emin
    · rw [ite_eq_left (decide_eq_true hl) .., ite_eq_left (hiff.2 hl) ..]
      rw [IEEEFloat.Ref.roundBitsP_eq _ _ _ _ _ _ _ Nat.one_pos, hs, ← rat_finite']
      unfold Policy.finite
      simp [hq0]
    · rw [ite_eq_right (by simpa using hl) .., ite_eq_right (fun h => hl (hiff.1 h)) ..]
      rw [IEEEFloat.Ref.roundWith_eq _ _ _ _ _ _ _ Nat.one_pos, hs, ← rat_finite']
      rfl

/-- **`fromAHPTopInt` in integer arithmetic is the specification's.** -/
theorem fromAHPTopInt_eq (env : Env) (rm : RoundingMode) (dst : Format) (s : Bool) (m : Nat) :
    fromAHPTopInt env rm dst s m = AArch64Float.fromAHPTop env rm dst s m := by
  unfold fromAHPTopInt AArch64Float.fromAHPTop
  rw [IEEEFloat.Ref.roundBitsP_eq _ _ _ _ _ _ _ Nat.one_pos]
  have h6 : (2 : Rat) ^ (6 : Int) = 64 := by
    rw [show (6 : Int) = ((6 : Nat) : Int) from rfl, two_zpow_natCast]; rfl
  have hq : Value.signRat s * (((1024 + m : Nat) : Rat) / ((1 : Nat) : Rat)) * (2 : Rat) ^ (6 : Int) =
      Value.signRat s * (2 : Rat) ^ 16 * (1 + (m : Rat) / 2 ^ 10) := by
    rw [h6]
    cases s <;> simp [Value.signRat] <;> grind
  have hq0 : Value.signRat s * (2 : Rat) ^ 16 * (1 + (m : Rat) / 2 ^ 10) ≠ 0 := by
    have : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
    cases s <;> simp [Value.signRat] <;> grind
  rw [hq]
  unfold Policy.finite
  simp [hq0]

theorem ahpHookInt_eq (env : Env) (rm : RoundingMode) (src dst : Format) (a : Bits src) :
    ahpHookInt env rm src dst a = AArch64Float.ahpHook env rm src dst a := by
  unfold ahpHookInt AArch64Float.ahpHook
  simp only [toAHPInt_eq, fromAHPTopInt_eq]

theorem ahpHookInt_eq_spec : @ahpHookInt = @AArch64Float.ahpHook := by
  funext env rm src dst a; exact ahpHookInt_eq env rm src dst a

theorem aarch64PolicyInt_eq (env : Env) : aarch64PolicyInt env = AArch64Float.aarch64Policy env := by
  unfold aarch64PolicyInt AArch64Float.aarch64Policy
  rw [ahpHookInt_eq_spec]

theorem fcvtPolicyInt_eq (env : Env) : fcvtPolicyInt env = AArch64Float.fcvtPolicy env := by
  unfold fcvtPolicyInt AArch64Float.fcvtPolicy
  rw [aarch64PolicyInt_eq]

/-! ## Compiled code runs the integer hook -/

@[csimp] theorem ahpHook_csimp : @AArch64Float.ahpHook = @ahpHookInt := ahpHookInt_eq_spec.symm

@[csimp] theorem aarch64Policy_csimp : @AArch64Float.aarch64Policy = @aarch64PolicyInt := by
  funext env; exact (aarch64PolicyInt_eq env).symm

@[csimp] theorem fcvtPolicy_csimp : @AArch64Float.fcvtPolicy = @fcvtPolicyInt := by
  funext env; exact (fcvtPolicyInt_eq env).symm

end Ref

end AArch64Float
