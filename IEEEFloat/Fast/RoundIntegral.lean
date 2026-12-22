/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.RoundIntegral
public import IEEEFloat.Ref.Generic
public import IEEEFloat.Ref.BasicCorrect
public import IEEEFloat.Theory.Representable
public import IEEEFloat.Fast.Basic
public import IEEEFloat.Fast.ToInt

@[expose] public section

/-!
# Rounding to an integral value in integer arithmetic

`Fast.roundIntegralN P f rm exact a` computes `Spec.roundIntegral` on the
fields of the encoding, for every format and policy.  A finite operand
`sig · 2^q` with `q ≥ 0` is already an integer and is returned unchanged.
Otherwise the magnitude is `sig / 2^k` (`k = -q`), rounded by `rdivN` (the
reference's `roundDiv`); when `sig < 2^(k-1)` the value is below `1/2` and the
quotient `1/4` gives the same rounding without forming `2^k`.  The rounded
integer `t ≤ 2^(p-1)` is encoded as a normal number (`intBitsN`), or as a zero
of the operand's sign.  `roundIntegralN_eq` proves the kernel equal to the
specification for every format with `fracBits ≤ bias` (every named format).
-/

namespace IEEEFloat
namespace Fast

/-- `Ref.roundDiv`, as a kernel: `N / D` rounded in direction `rm` (`neg` the
sign), and whether the division was inexact. -/
@[inline] def rdivN (rm : RoundingMode) (neg : Bool) (N D : Nat) : Nat × Bool :=
  let t := N / D
  let r := N % D
  let m := match rm with
    | .nearestEven => if 2 * r < D then t else if D < 2 * r then t + 1 else if t % 2 = 0 then t else t + 1
    | .nearestAway => if 2 * r < D then t else t + 1
    | .towardZero => t
    | .up => if r = 0 || neg then t else t + 1
    | .down => if r = 0 || !neg then t else t + 1
    | .odd => if r = 0 || t % 2 = 1 then t else t + 1
  (m, r != 0)

theorem rdivN_eq (rm : RoundingMode) (neg : Bool) (N D : Nat) :
    rdivN rm neg N D = Ref.roundDiv rm neg N D := rfl

/-- A nonzero value below one half rounds as `1/4` does. -/
theorem rdivN_small (rm : RoundingMode) (neg : Bool) {N D : Nat} (h0 : 0 < N) (h : 2 * N < D) :
    rdivN rm neg N D = rdivN rm neg 1 4 := by
  have hq : N / D = 0 := Nat.div_eq_of_lt (by lia)
  have hr : N % D = N := Nat.mod_eq_of_lt (by lia)
  unfold rdivN
  simp only [hq, hr]
  cases rm <;> simp <;> (repeat' split) <;> simp_all <;> lia

variable {f : Format}

/-- The encoding of the integer `(-1)^s · t`, for `t ≤ 2^(p-1)`: a zero of
sign `s` for `t = 0`, otherwise a normal number. -/
@[inline] def intBitsN (f : Format) (s : Bool) (t : Nat) : Bits f :=
  if t = 0 then Bits.ofFields s 0 0 else
  let L := Nat.log2 t
  Bits.ofFields s (f.bias + L) (t * 2 ^ (f.fracBits - L) - 2 ^ f.fracBits)

/-- The kernel on a finite encoding. -/
@[inline] def roundIntFinN (f : Format) (rm : RoundingMode) (exact : Bool) (a : Bits f) :
    Bits f × Flags :=
  let be := a.bexp
  let sig := if be = 0 then a.frac else 2 ^ f.fracBits + a.frac
  let e1 := max be 1
  if f.bias + f.fracBits ≤ e1 || sig = 0 then (a, {}) else
  let k := f.bias + f.fracBits - e1
  let r := if f.fracBits + 2 ≤ k then rdivN rm a.sign 1 4 else rdivN rm a.sign sig (2 ^ k)
  (intBitsN f a.sign r.1, { precision := exact && r.2 })

/-- `Spec.roundIntegral` in integer arithmetic, for every policy. -/
@[inline] def roundIntegralN (P : Policy) (f : Format) (rm : RoundingMode) (exact : Bool)
    (a : Bits f) : Bits f × Flags :=
  P.unpack1 a fun a =>
  match P.nan.nan1 a with
  | some r => r
  | none => if a.bexp = f.maxBExp then (a, {}) else roundIntFinN f rm exact a

/-! ## Correctness -/

open Ref RatPow

theorem value_rat_ne_zero (s : Bool) (be m : Nat) (h : (Value.finite s be m : Value f).sig ≠ 0) :
    (Value.finite s be m : Value f).rat ≠ 0 := by
  rw [rat_eq]
  have h1 : (0 : Rat) < (2 : Rat) ^ (Value.finite s be m : Value f).qexp := two_zpow_pos _
  have h2 : ((Value.finite s be m : Value f).sig : Rat) ≠ 0 := by exact_mod_cast h
  have h3 := Value.signRat_ne_zero (Value.finite s be m : Value f).sign
  intro hc
  rcases Rat.mul_eq_zero.mp hc with hc | hc
  · rcases Rat.mul_eq_zero.mp hc with hc | hc
    · exact h3 hc
    · exact h2 hc
  · exact absurd hc (by grind)

/-- The integer encoding has the value `(-1)^s · t`. -/
theorem intBitsN_spec (hf : f.WF) (hpe : f.fracBits ≤ f.bias) (s : Bool) {t : Nat}
    (ht0 : t ≠ 0) (ht : t ≤ 2 ^ f.fracBits) :
    ∃ be m, intBitsN f s t = encode (Value.finite s be m) ∧
      (Value.finite s be m : Value f).Valid ∧ be ≠ 0 ∧
      (Value.finite s be m : Value f).rat = Value.signRat s * (t : Rat) := by
  have hL := Nat.log2_self_le ht0
  have hL2 := Nat.lt_log2_self (n := t)
  have hLf : Nat.log2 t ≤ f.fracBits := by
    have : t < 2 ^ (f.fracBits + 1) := Nat.lt_of_le_of_lt ht (Nat.pow_lt_pow_right (by decide) (by lia))
    exact Nat.le_of_lt_succ ((Nat.log2_lt ht0).2 this)
  generalize hL' : Nat.log2 t = L at hL hL2 hLf
  have hpow : 2 ^ L * 2 ^ (f.fracBits - L) = 2 ^ f.fracBits := by
    rw [← Nat.pow_add]; congr 1; lia
  have hb1 : 1 ≤ f.bias := by
    unfold Format.bias
    have : 2 ≤ 2 ^ (f.e - 1) := by
      have := hf.1
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by lia)
    lia
  have hmax : f.bias + f.fracBits < f.maxBExp := by
    unfold Format.maxBExp
    have : 2 ^ f.e = 2 * 2 ^ (f.e - 1) := by
      rw [← Nat.pow_succ']; congr 1; have := hf.1; lia
    unfold Format.bias at hpe ⊢
    have := Nat.one_le_two_pow (n := f.e - 1)
    lia
  refine ⟨f.bias + L, t * 2 ^ (f.fracBits - L) - 2 ^ f.fracBits, ?_, ?_, by lia, ?_⟩
  · unfold intBitsN
    simp only [ht0, ite_false, hL', encode_eq_encodeFields]; rfl
  · refine ⟨by lia, ?_⟩
    have : t * 2 ^ (f.fracBits - L) < 2 ^ (L + 1) * 2 ^ (f.fracBits - L) :=
      Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc, hpow] at this
    lia
  · rw [rat_eq]
    have hsig : (Value.finite s (f.bias + L) (t * 2 ^ (f.fracBits - L) - 2 ^ f.fracBits) : Value f).sig =
        t * 2 ^ (f.fracBits - L) := by
      simp only [Value.sig, show f.bias + L ≠ 0 by lia, ite_false]
      have : 2 ^ f.fracBits ≤ t * 2 ^ (f.fracBits - L) := by
        rw [← hpow]; exact Nat.mul_le_mul_right _ hL
      lia
    have hq : (Value.finite s (f.bias + L) (t * 2 ^ (f.fracBits - L) - 2 ^ f.fracBits) : Value f).qexp =
        (L : Int) - (f.fracBits : Int) := by
      simp only [Value.qexp]; lia
    rw [hsig, hq]
    simp only [Value.sign]
    rw [Rat.natCast_mul, natCast_two_pow, Rat.mul_assoc, Rat.mul_assoc,
      ← two_zpow_add, show ((f.fracBits - L : Nat) : Int) + ((L : Int) - f.fracBits) = 0 by lia]
    simp

set_option linter.unusedSimpArgs false in
theorem roundIntI_of_qexp_neg (rm : RoundingMode) (v : Value f) {k : Nat} (hk : v.qexp = -(k : Int))
    (hk1 : 1 ≤ k) :
    roundIntI f rm v = (if v.sign then -((roundDiv rm v.sign v.sig (2 ^ k)).1 : Int)
      else ((roundDiv rm v.sign v.sig (2 ^ k)).1 : Int)) ∧
    isIntI f v = (v.sig % 2 ^ k == 0) := by
  unfold roundIntI isIntI scale
  rw [hk]
  refine ⟨?_, ?_⟩ <;> simp [show ¬ (0 ≤ -(k : Int)) by lia, show k ≠ 0 by lia, show (-(-(k : Int))).toNat = k by lia]

theorem isIntI_of_qexp_nonneg (v : Value f) (hq : 0 ≤ v.qexp) : isIntI f v = true := by
  unfold isIntI scale
  simp [hq, Nat.mod_one]

theorem bias_pos (hf : f.WF) : 1 ≤ f.bias := by
  unfold Format.bias
  have : 2 ≤ 2 ^ (f.e - 1) := by
    have := hf.1
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by lia)
  lia

/-- **The kernel is the specification** on finite encodings, for every format whose
range reaches `2^(p-1)`. -/
theorem roundIntFinN_eq (hf : f.WF) (hpe : f.fracBits ≤ f.bias) (rm : RoundingMode) (exact : Bool)
    (a : Bits f) (hm : a.bexp ≠ f.maxBExp) :
    roundIntFinN f rm exact a = Spec.roundIntegralCore f rm exact a := by
  have hd := decode_finite hm
  have hfin : (decode a).isFinite = true := by rw [hd]; rfl
  unfold Spec.roundIntegralCore
  rw [hd]
  dsimp only
  rw [← hd, ← roundIntI_eq]
  have hsig : (decode a).sig = if a.bexp = 0 then a.frac else 2 ^ f.fracBits + a.frac := by
    rw [hd]; rfl
  have hqe : (decode a).qexp = ((max a.bexp 1 : Nat) : Int) - f.bias - f.fracBits := by
    rw [hd]; rfl
  have hsgn : (decode a).sign = a.sign := by rw [hd]; rfl
  have hfr := Bits.frac_lt a
  have hfb : 2 ≤ f.fracBits := by unfold Format.fracBits; have := hf.2; lia
  have hsl : (decode a).sig < 2 ^ (f.fracBits + 1) := by
    rw [hsig, Nat.pow_succ]; split <;> lia
  unfold roundIntFinN
  dsimp only
  rw [← hsig]
  by_cases hA : f.bias + f.fracBits ≤ max a.bexp 1
  · -- already an integer
    have hq0 : 0 ≤ (decode a).qexp := by rw [hqe]; lia
    have hI := (isIntI_iff f rm (decode a)).2 (isIntI_of_qexp_nonneg (decode a) hq0)
    have hbe : a.bexp ≠ 0 := by
      intro h0; rw [h0] at hA; simp at hA
      have := bias_pos hf
      lia
    have hs0 : (decode a).sig ≠ 0 := by rw [hsig, ite_eq_right hbe]; have := Nat.two_pow_pos f.fracBits; lia
    have hnz : (decode a).rat ≠ 0 := by
      rw [hd] at hs0 ⊢; exact value_rat_ne_zero _ _ _ hs0
    simp only [hA]
    rw [hI]
    unfold Spec.finite
    rw [ite_eq_right hnz, roundBits_rat hf rm a hfin hnz]
    simp [Flags.or_empty]
  · by_cases hS : (decode a).sig = 0
    · have hbe : a.bexp = 0 := by
        rcases Nat.eq_zero_or_pos a.bexp with h | h
        · exact h
        · rw [hsig, ite_eq_right (by lia)] at hS; have := Nat.two_pow_pos f.fracBits; lia
      have hfr0 : a.frac = 0 := by rw [hsig, ite_eq_left hbe] at hS; exact hS
      have hr0 : (decode a).rat = 0 := by rw [rat_eq, hS]; simp
      have hz : roundIntI f rm (decode a) = 0 := by
        unfold roundIntI
        simp only [hS]
        have hD := scale_den_pos 0 1 (decode a).qexp Nat.one_pos
        have : (scale 0 1 (decode a).qexp).1 = 0 := by unfold scale; split <;> simp
        rw [this, roundDiv_fst_of_exact _ _ _ _ hD (by simp)]
        simp
      simp only [hA, hS, hz]
      unfold Spec.finite
      simp only [Rat.intCast_zero, ite_true, hr0, ne_eq, not_true_eq_false,
        decide_false, Bool.and_false]
      have : encode (Value.zero a.sign : Value f) = a := by
        have e : (Value.zero a.sign : Value f) = decode a := by
          rw [hd, hbe, hfr0]; rfl
        rw [e, encode_decode]
      rw [this]; rfl
    · -- a proper fraction is rounded
      simp only [decide_eq_true_eq, hA, hS, Bool.or_self, ite_false]
      generalize hk : f.bias + f.fracBits - max a.bexp 1 = k
      have hk1 : 1 ≤ k := by lia
      have hqk : (decode a).qexp = -(k : Int) := by rw [hqe]; lia
      obtain ⟨hRI, hII⟩ := roundIntI_of_qexp_neg rm (decode a) hqk hk1
      have hr : (if f.fracBits + 2 ≤ k then rdivN rm a.sign 1 4 else rdivN rm a.sign (decode a).sig (2 ^ k)) =
          roundDiv rm a.sign (decode a).sig (2 ^ k) := by
        rw [← rdivN_eq]
        split
        · symm; apply rdivN_small rm a.sign (by lia)
          have : 2 ^ (f.fracBits + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by lia)
          rw [show f.fracBits + 2 = (f.fracBits + 1) + 1 by lia, Nat.pow_succ] at this
          lia
        · rfl
      rw [hr]
      have hprec : decide (((roundIntI f rm (decode a) : Int) : Rat) ≠ (decode a).rat) =
          (roundDiv rm a.sign (decode a).sig (2 ^ k)).2 := by
        have h1 := isIntI_iff f rm (decode a)
        rw [hII] at h1
        have h2 : (roundDiv rm a.sign (decode a).sig (2 ^ k)).2 = ((decode a).sig % 2 ^ k != 0) := by
          unfold roundDiv; cases rm <;> rfl
        rw [h2]
        by_cases he : (decode a).sig % 2 ^ k = 0 <;> simp_all
      rw [hprec, hRI, hsgn]
      generalize ht : (roundDiv rm a.sign (decode a).sig (2 ^ k)).1 = t
      have htb : t ≤ 2 ^ f.fracBits := by
        rcases roundDiv_fst_cases rm a.sign (decode a).sig (2 ^ k) with h | h <;> rw [ht] at h <;> rw [h]
        · have : (decode a).sig / 2 ^ k ≤ (decode a).sig / 2 := by
            apply Nat.div_le_div_left _ (by decide)
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
          rw [Nat.pow_succ] at hsl
          have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsl)
          lia
        · have : (decode a).sig / 2 ^ k ≤ (decode a).sig / 2 := by
            apply Nat.div_le_div_left _ (by decide)
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
          rw [Nat.pow_succ] at hsl
          have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsl)
          lia
      by_cases ht0 : t = 0
      · subst ht0
        unfold Spec.finite intBitsN
        simp only [ite_true, Int.natCast_zero, Int.neg_zero, Rat.intCast_zero, ite_self]
        rw [encode_eq_encodeFields]
        cases a.sign <;> rfl
      · obtain ⟨be, m, hb, hv, -, hrat⟩ := intBitsN_spec hf hpe a.sign ht0 htb
        have hval : (((if a.sign then -(t : Int) else (t : Int)) : Int) : Rat) =
            (decode (encode (Value.finite a.sign be m : Value f))).rat := by
          rw [decode_encode hv, hrat]
          cases a.sign <;> simp [Value.signRat, Rat.intCast_natCast] <;> grind
        have hnz : (decode (encode (Value.finite a.sign be m : Value f))).rat ≠ 0 := by
          rw [← hval]
          have : (t : Rat) ≠ 0 := by exact_mod_cast ht0
          cases a.sign <;> simp [Rat.intCast_natCast] <;> grind
        have hfin' : (decode (encode (Value.finite a.sign be m : Value f))).isFinite = true := by
          rw [decode_encode hv]; rfl
        unfold Spec.finite
        rw [hval, ite_eq_right hnz, roundBits_rat hf rm _ hfin' hnz, hb]
        simp [Flags.empty_or]

/-- The integer a finite operand rounds to is representable. -/
theorem roundInt_representable (hf : f.WF) (hpe : f.fracBits ≤ f.bias) (rm : RoundingMode)
    (a : Bits f) (hm : a.bexp ≠ f.maxBExp) : Representable f (Spec.roundInt f rm (decode a) : Rat) := by
  have hd := decode_finite hm
  have hfin : (decode a).isFinite = true := by rw [hd]; rfl
  rw [← roundIntI_eq]
  have hsig : (decode a).sig = if a.bexp = 0 then a.frac else 2 ^ f.fracBits + a.frac := by
    rw [hd]; rfl
  have hqe : (decode a).qexp = ((max a.bexp 1 : Nat) : Int) - f.bias - f.fracBits := by
    rw [hd]; rfl
  have hsgn : (decode a).sign = a.sign := by rw [hd]; rfl
  have hfr := Bits.frac_lt a
  have hsl : (decode a).sig < 2 ^ (f.fracBits + 1) := by
    rw [hsig, Nat.pow_succ]; split <;> lia
  have hself : Representable f (decode a).rat := by
    refine ⟨decode a, decode_valid a, ?_⟩
    rw [hd]; rfl
  by_cases hA : f.bias + f.fracBits ≤ max a.bexp 1
  · have hq0 : 0 ≤ (decode a).qexp := by rw [hqe]; lia
    rw [(isIntI_iff f rm (decode a)).2 (isIntI_of_qexp_nonneg (decode a) hq0)]
    exact hself
  · by_cases hS : (decode a).sig = 0
    · have hz : roundIntI f rm (decode a) = 0 := by
        unfold roundIntI
        simp only [hS]
        have hD := scale_den_pos 0 1 (decode a).qexp Nat.one_pos
        have : (scale 0 1 (decode a).qexp).1 = 0 := by unfold scale; split <;> simp
        rw [this, roundDiv_fst_of_exact _ _ _ _ hD (by simp)]
        simp
      rw [hz]; exact representable_zero hf
    · generalize hk : f.bias + f.fracBits - max a.bexp 1 = k
      have hk1 : 1 ≤ k := by lia
      have hqk : (decode a).qexp = -(k : Int) := by rw [hqe]; lia
      obtain ⟨hRI, -⟩ := roundIntI_of_qexp_neg rm (decode a) hqk hk1
      rw [hRI, hsgn]
      generalize ht : (roundDiv rm a.sign (decode a).sig (2 ^ k)).1 = t
      have htb : t ≤ 2 ^ f.fracBits := by
        have : (decode a).sig / 2 ^ k ≤ (decode a).sig / 2 := by
          apply Nat.div_le_div_left _ (by decide)
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
        rw [Nat.pow_succ] at hsl
        have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsl)
        rcases roundDiv_fst_cases rm a.sign (decode a).sig (2 ^ k) with h | h <;> rw [ht] at h <;>
          rw [h] <;> lia
      by_cases ht0 : t = 0
      · subst ht0; simp only [Int.natCast_zero, Int.neg_zero, ite_self]
        exact representable_zero hf
      · obtain ⟨be, m, -, hv, -, hrat⟩ := intBitsN_spec hf hpe a.sign ht0 htb
        refine ⟨_, hv, ?_⟩
        show some (Value.finite a.sign be m : Value f).rat = _
        rw [hrat]
        cases a.sign <;> simp [Value.signRat, Rat.intCast_natCast] <;> grind

/-- A finite operand that is not an integer rounds to an integer of
magnitude at most `2^fracBits`: its exponent is negative, so its
magnitude is below `2^fracBits`. -/
theorem roundInt_natAbs_le_of_ne (rm : RoundingMode) (a : Bits f) (hm : a.bexp ≠ f.maxBExp)
    (hne : (Spec.roundInt f rm (decode a) : Rat) ≠ (decode a).rat) :
    (Spec.roundInt f rm (decode a)).natAbs ≤ 2 ^ f.fracBits := by
  have hd := decode_finite hm
  rw [← roundIntI_eq] at hne ⊢
  have hsig : (decode a).sig = if a.bexp = 0 then a.frac else 2 ^ f.fracBits + a.frac := by
    rw [hd]; rfl
  have hqe : (decode a).qexp = ((max a.bexp 1 : Nat) : Int) - f.bias - f.fracBits := by
    rw [hd]; rfl
  have hsgn : (decode a).sign = a.sign := by rw [hd]; rfl
  have hfr := Bits.frac_lt a
  have hsl : (decode a).sig < 2 ^ (f.fracBits + 1) := by
    rw [hsig, Nat.pow_succ]; split <;> lia
  by_cases hA : f.bias + f.fracBits ≤ max a.bexp 1
  · have hq0 : 0 ≤ (decode a).qexp := by rw [hqe]; lia
    exact absurd ((isIntI_iff f rm (decode a)).2 (isIntI_of_qexp_nonneg (decode a) hq0)) hne
  · generalize hk : f.bias + f.fracBits - max a.bexp 1 = k
    have hk1 : 1 ≤ k := by lia
    have hqk : (decode a).qexp = -(k : Int) := by rw [hqe]; lia
    obtain ⟨hRI, -⟩ := roundIntI_of_qexp_neg rm (decode a) hqk hk1
    rw [hRI, hsgn]
    generalize ht : (roundDiv rm a.sign (decode a).sig (2 ^ k)).1 = t
    have htb : t ≤ 2 ^ f.fracBits := by
      have : (decode a).sig / 2 ^ k ≤ (decode a).sig / 2 := by
        apply Nat.div_le_div_left _ (by decide)
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
      rw [Nat.pow_succ] at hsl
      have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsl)
      rcases roundDiv_fst_cases rm a.sign (decode a).sig (2 ^ k) with h | h <;> rw [ht] at h <;>
        rw [h] <;> lia
    split <;> simp <;> lia

/-- **`roundIntegralN` is `Spec.roundIntegral`**, for every policy and every
format with `fracBits ≤ bias`. -/
theorem roundIntegralN_eq (P : Policy) (hf : f.WF) (hpe : f.fracBits ≤ f.bias) (rm : RoundingMode)
    (exact : Bool) (a : Bits f) :
    roundIntegralN P f rm exact a = Spec.roundIntegral P f rm exact a := by
  unfold roundIntegralN Spec.roundIntegral
  congr 1; funext a
  cases P.nan.nan1 a with
  | some r => rfl
  | none =>
    dsimp only
    by_cases hm : a.bexp = f.maxBExp
    · rw [ite_eq_left_iff.2 (fun h => absurd hm h)]
      unfold Spec.roundIntegralCore
      have : (decode a).isFinite = false := by
        cases h : a.isFinite
        · simpa [Bits.isFinite] using h
        · exact absurd hm ((Bits.isFinite_iff a).1 h)
      generalize decode a = v at this
      cases v <;> simp_all [Value.isFinite]
    · rw [ite_eq_right hm]; exact roundIntFinN_eq hf hpe rm exact a hm

/-- The `UInt64` range test of the integer conversions decides `toIntRound?`
on a finite operand: when it passes, the rounded integer is in the signed
`w`-bit range.  (Its failing direction is `toIntInRange_false`.) -/
theorem toIntRound?_isSome_of_inRange (P : Policy) {w : Nat} (hf : Good f) (hP : P.flushInput f = none)
    (hI : ∀ (a : Bits f), (P.intInvalid true w a).2.invalid = true) (rm : RoundingMode)
    (h1 : 1 ≤ w) (h2 : w ≤ 64) (a : Bits f) (hm : a.bexp ≠ f.maxBExp)
    (hr : toIntInRange (Consts.of f) rm true w a.toNat.toUInt64 = true) :
    Spec.toIntRound? f rm (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a ≠ none := by
  intro hn
  have hne : (bexpU (Consts.of f) a.toNat.toUInt64 != (Consts.of f).maxBE) = true := by
    rw [maxBE_eq hf]; simp [hm]
  have hg : toIntGuard P f (Consts.of f) rm true w a.toNat.toUInt64 = true := by
    unfold toIntGuard unflushedU
    simp [hne, hr, h1, h2, hP]
  have hu := toIntUP_eq P hf rm true w a
  unfold toIntUP at hu
  rw [ite_eq_left hg, Ref.toInt_eq_spec] at hu
  have h3 := congrArg (fun r => r.2.invalid) hu
  simp only at h3
  have h4 : (toIntFinW (Consts.of f) rm w a.toNat.toUInt64).2.invalid = false := by
    unfold toIntFinW; dsimp only; split <;> rfl
  unfold Spec.toInt Policy.unpack1 at h3
  rw [hP] at h3
  simp only [Bool.cond_true, hn] at h3
  rw [hI a] at h3
  rw [h4] at h3
  cases h3

end Fast
end IEEEFloat
