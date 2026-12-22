/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.C.LibmSpec
public import IEEEFloat.Theory.RoundBasic
public import IEEEFloat.Theory.Tininess
public import IEEEFloat.Ref.BasicCorrect
public import IEEEFloat.Spec.Bijection

@[expose] public section

/-!
# The exactly specified C library functions: scaling

Facts about the specifications of `IEEEFloat/C/LibmSpec.lean` used by the
implementations.

* `floorLog2_sig`: the exponent `⌊log₂ |x|⌋` of a finite nonzero value
  `±sig · 2^qexp` is `log₂ sig + qexp`.
* `scalbn_clamp` (the `scaleB` clamp): `scalbn x n` equals
  `scalbn x (clampScale n)`, so an implementation needs no power of two
  larger than about `2^(emax − emin + 2p)`.  Beyond `±scaleBound` the result
  is the overflow result or the tiny result for every `n`
  (IEEE 754-2019 §7.4, §7.5).
-/

namespace IEEEFloat
namespace Libm

open RatPow

/-- Without output flushing and with underflow only for inexact results, the
policy's rounding is the rounding with its tininess rule. -/
theorem policy_roundBits (P : Policy) (f : Format) (rm : RoundingMode) (q : Rat)
    (hfl : P.flushOutput f = none) (het : P.exactTinyUnderflow = false) :
    P.roundBits f rm q = roundBitsWith P.tininess f rm q := by
  unfold Policy.roundBits Policy.round roundBitsWith
  rw [hfl, het]
  rfl

/-- `⌊log₂ (m · 2^e)⌋ = log₂ m + e` for `m > 0`. -/
theorem floorLog2_natMul (m : Nat) (e : Int) (hm : 0 < m) :
    floorLog2 ((m : Rat) * 2 ^ e) = (Nat.log2 m : Int) + e := by
  obtain ⟨h1, h2⟩ := natCast_bounds_log2 (Nat.pos_iff_ne_zero.mp hm)
  have hp := two_zpow_pos e
  apply floorLog2_eq_of_bounds
  · rw [two_zpow_add]; exact Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
  · rw [show (Nat.log2 m : Int) + e + 1 = ((Nat.log2 m : Int) + 1) + e by lia, two_zpow_add]
    exact Rat.mul_lt_mul_of_pos_right h2 hp

/-- The magnitude of a value is `sig · 2^qexp`. -/
theorem abs_rat {f : Format} (x : Value f) :
    (if x.rat < 0 then -x.rat else x.rat) = (x.sig : Rat) * 2 ^ x.qexp := by
  have hn : (0 : Rat) ≤ (x.sig : Rat) * 2 ^ x.qexp :=
    Rat.mul_nonneg (Rat.natCast_nonneg) (two_zpow_nonneg _)
  rw [Ref.rat_eq x]
  cases x.sign <;> simp only [Value.signRat, ite_true, Bool.false_eq_true, ite_false] <;> grind

/-- `⌊log₂ |x|⌋` of a value with a nonzero significand. -/
theorem floorLog2_abs {f : Format} (x : Value f) (hs : 0 < x.sig) :
    floorLog2 (if x.rat < 0 then -x.rat else x.rat) = (Nat.log2 x.sig : Int) + x.qexp := by
  rw [abs_rat]; exact floorLog2_natMul _ _ hs

/-- A finite value has `sig < 2^p`, and `sig > 0` unless it is zero. -/
theorem sig_lt {f : Format} (hp : 1 ≤ f.p) {s : Bool} {be m : Nat}
    (h : (Value.finite s be m : Value f).Valid) :
    (Value.finite s be m : Value f).sig < 2 ^ f.p := by
  obtain ⟨_, hm⟩ := h
  show (if be = 0 then m else 2 ^ f.fracBits + m) < 2 ^ f.p
  have : 2 ^ f.p = 2 ^ f.fracBits + 2 ^ f.fracBits := by
    unfold Format.fracBits; rw [← Nat.two_mul, ← Nat.pow_succ']; congr 1; lia
  split <;> lia

theorem sig_pos {f : Format} {s : Bool} {be m : Nat}
    (h : (Value.finite s be m : Value f).isZero = false) :
    0 < (Value.finite s be m : Value f).sig := by
  show 0 < (if be = 0 then m else 2 ^ f.fracBits + m)
  have h' : (if be = 0 then (if m = 0 then FpClass.zero else .subnormal) else .normal) ≠ FpClass.zero := by
    intro hc; simp [Value.isZero, Value.cls, hc] at h
  have := Nat.two_pow_pos f.fracBits
  by_cases hb : be = 0
  · by_cases hm : m = 0
    · simp [hb, hm] at h'
    · simp only [hb, ite_true]; lia
  · simp only [hb, ite_false]; lia

/-- The exponent range of a finite value: `emin − fracBits ≤ qexp` and
`qexp + p ≤ emax + 1`. -/
theorem qexp_bounds {f : Format} (hf : f.WF) {s : Bool} {be m : Nat}
    (h : (Value.finite s be m : Value f).Valid) :
    f.emin - f.fracBits ≤ (Value.finite s be m : Value f).qexp ∧
      (Value.finite s be m : Value f).qexp + f.p ≤ f.emax + 1 := by
  obtain ⟨hb, _⟩ := h
  unfold Value.qexp Format.emin Format.emax
  unfold Format.maxBExp at hb
  have hbias : 2 * f.bias + 2 = 2 ^ f.e := by
    unfold Format.bias
    have : 2 ^ f.e = 2 * 2 ^ (f.e - 1) := by rw [← Nat.pow_succ']; congr 1; have := hf.1; lia
    have := Nat.one_le_two_pow (n := f.e - 1); lia
  have : 4 ≤ 2 ^ f.e := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hf.1; simpa using this
  have hp : (f.p : Int) = f.fracBits + 1 := by unfold Format.fracBits; have := hf.2; lia
  constructor <;> lia

/-- A finite nonzero valid value: `2^(emin − p + 1) ≤ sig · 2^qexp < 2^(emax + 1)`. -/
theorem mag_bounds {f : Format} (hf : f.WF) {s : Bool} {be m : Nat}
    (h : (Value.finite s be m : Value f).Valid) (h0 : (Value.finite s be m : Value f).isZero = false) :
    (2 : Rat) ^ (f.emin - f.p + 1) ≤
        ((Value.finite s be m : Value f).sig : Rat) * 2 ^ (Value.finite s be m : Value f).qexp ∧
      ((Value.finite s be m : Value f).sig : Rat) * 2 ^ (Value.finite s be m : Value f).qexp <
        (2 : Rat) ^ (f.emax + 1) := by
  generalize hx : (Value.finite s be m : Value f) = x at h h0 ⊢
  have hs := sig_lt (by have := hf.2; lia) (hx ▸ h)
  have hs0 := sig_pos (hx ▸ h0)
  have hq := qexp_bounds hf (hx ▸ h)
  rw [hx] at hs hs0 hq
  have hp : (f.p : Int) = f.fracBits + 1 := by unfold Format.fracBits; have := hf.2; lia
  constructor
  · calc (2 : Rat) ^ (f.emin - f.p + 1) ≤ 2 ^ x.qexp := two_zpow_le (by lia)
      _ = (1 : Rat) * 2 ^ x.qexp := by rw [Rat.one_mul]
      _ ≤ (x.sig : Rat) * 2 ^ x.qexp :=
        Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hs0) (two_zpow_nonneg _)
  · have h1 : (x.sig : Rat) * 2 ^ x.qexp < ((2 ^ f.p : Nat) : Rat) * 2 ^ x.qexp :=
      Rat.mul_lt_mul_of_pos_right (by exact_mod_cast hs) (two_zpow_pos _)
    have h2 : ((2 ^ f.p : Nat) : Rat) * 2 ^ x.qexp = (2 : Rat) ^ ((f.p : Int) + x.qexp) := by
      rw [two_zpow_add, two_zpow_natCast]
    exact Std.lt_of_lt_of_le (h2 ▸ h1) (two_zpow_le (by lia))

/-- Two rationals of which the rounding is the same and which are tiny
under the same rule round alike with that rule. -/
theorem roundBitsWith_congr (t : Tininess) (f : Format) (rm : RoundingMode) {q1 q2 : Rat}
    (h : round f rm q1 = round f rm q2)
    (ht : (round f rm q1).2.overflow = true ∨ isTinyWith t f rm q1 = isTinyWith t f rm q2) :
    roundBitsWith t f rm q1 = roundBitsWith t f rm q2 := by
  rw [roundBitsWith_eq, roundBitsWith_eq, roundBits_def, roundBits_def]
  simp only [h]
  rcases ht with ht | ht
  · rw [h] at ht; simp [ht]
  · rw [ht]

/-- A tiny value is tiny under either rule. -/
theorem isTinyWith_of_tiny (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (hp : 2 ≤ f.p)
    (he : f.emin ≤ f.emax) {a : Rat} (ha0 : 0 < a) (ha : a < (2 : Rat) ^ (f.emin - f.p)) :
    isTinyWith t f rm (signed neg a) = true := by
  cases t with
  | afterRounding =>
    have h := round_of_tiny f rm neg hp he ha0 ha
    have h2 := congrArg (fun r => r.2.underflow) (roundWith_eq .afterRounding f rm (signed neg a))
    simp only [roundWith_afterRounding, h] at h2
    simp only [isTinyWith]
    rw [← isTinyWith_afterRounding]
    simpa using h2.symm
  | beforeRounding =>
    have : a < (2 : Rat) ^ f.emin := Std.lt_of_lt_of_le ha (two_zpow_le (by lia))
    have habs : (if signed neg a < 0 then -signed neg a else signed neg a) = a := by
      cases neg
      · exact ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt ha0))
      · have : -a < 0 := by rw [Rat.neg_lt_iff, Rat.neg_zero]; exact ha0
        simp only [signed, ite_true]; rw [ite_eq_left this, Rat.neg_neg]
    simp only [isTinyWith, isTinyBefore, habs]
    exact decide_eq_true this

/-- **The `scaleB` clamp.**  For a finite nonzero `x`, scaling by `n` and by
`n` clamped to `[−scaleBound, scaleBound]` give the same result and flags. -/
theorem finite_scale_clamp (P : Policy) {f : Format} (hf : f.WF) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) (rm : RoundingMode) {s : Bool} {be m : Nat}
    (h : (Value.finite s be m : Value f).Valid) (h0 : (Value.finite s be m : Value f).isZero = false)
    (n : Int) :
    P.finite f rm ((Value.finite s be m : Value f).rat * 2 ^ n) s =
      P.finite f rm ((Value.finite s be m : Value f).rat * 2 ^ f.clampScale n) s := by
  obtain ⟨hlo, hhi⟩ := mag_bounds hf h h0
  have hs0 := sig_pos h0
  generalize hx : (Value.finite s be m : Value f) = x at hlo hhi hs0 ⊢
  have hsx : x.sign = s := by rw [← hx]; rfl
  generalize ha : (x.sig : Rat) * 2 ^ x.qexp = a at hlo hhi
  have ha0 : 0 < a := Std.lt_of_lt_of_le (two_zpow_pos _) hlo
  have hr : ∀ k : Int, x.rat * 2 ^ k = signed s (a * 2 ^ k) := by
    intro k; rw [Ref.rat_eq x, hsx, ← ha]
    cases s <;> simp only [signed, Value.signRat, Bool.false_eq_true, ite_true, ite_false] <;> grind
  have hpos : ∀ k : Int, 0 < a * 2 ^ k := fun k => Rat.mul_pos ha0 (two_zpow_pos k)
  have hfin : ∀ k : Int, P.finite f rm (x.rat * 2 ^ k) s = roundBitsWith P.tininess f rm (signed s (a * 2 ^ k)) := by
    intro k
    unfold Policy.finite
    rw [hr k, ite_eq_right (signed_ne_zero (hpos k)), policy_roundBits P f rm _ hfl het]
  rw [hfin, hfin]
  have hp2 : 2 ≤ f.p := by have := hf.2; lia
  have he : f.emin ≤ f.emax := by
    unfold Format.emin Format.emax Format.bias
    have := Nat.one_le_two_pow (n := f.e - 1)
    have : 2 ≤ 2 ^ (f.e - 1) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ f.e - 1 by have := hf.1; lia)
      simpa using this
    lia
  unfold Format.clampScale Format.scaleBound
  by_cases hn1 : f.emax - f.emin + f.p + 1 ≤ n
  · rw [show max (-(f.emax - f.emin + f.p + 1)) (min n (f.emax - f.emin + f.p + 1)) =
      f.emax - f.emin + f.p + 1 by lia]
    have huge : ∀ k : Int, f.emax - f.emin + f.p + 1 ≤ k → (2 : Rat) ^ (f.emax + 1) ≤ a * 2 ^ k := by
      intro k hk
      calc (2 : Rat) ^ (f.emax + 1) ≤ 2 ^ (f.emin - f.p + 1) * 2 ^ k := by
            rw [← two_zpow_add]; exact two_zpow_le (by lia)
        _ ≤ a * 2 ^ k := Rat.mul_le_mul_of_nonneg_right hlo (two_zpow_nonneg _)
    apply roundBitsWith_congr
    · rw [round_of_huge f rm s (huge n hn1), round_of_huge f rm s (huge _ (Int.le_refl _))]
    · left; rw [round_of_huge f rm s (huge n hn1)]
  · by_cases hn2 : n ≤ -(f.emax - f.emin + f.p + 1)
    · rw [show max (-(f.emax - f.emin + f.p + 1)) (min n (f.emax - f.emin + f.p + 1)) =
        -(f.emax - f.emin + f.p + 1) by lia]
      have tiny : ∀ k : Int, k ≤ -(f.emax - f.emin + f.p + 1) → a * 2 ^ k < (2 : Rat) ^ (f.emin - f.p) := by
        intro k hk
        have h1 : a * 2 ^ k < 2 ^ (f.emax + 1) * 2 ^ k := Rat.mul_lt_mul_of_pos_right hhi (two_zpow_pos _)
        rw [← two_zpow_add] at h1
        exact Std.lt_of_lt_of_le h1 (two_zpow_le (by lia))
      apply roundBitsWith_congr
      · rw [round_of_tiny f rm s hp2 he (hpos n) (tiny n hn2),
          round_of_tiny f rm s hp2 he (hpos _) (tiny _ (Int.le_refl _))]
      · right
        rw [isTinyWith_of_tiny _ f rm s hp2 he (hpos n) (tiny n hn2),
          isTinyWith_of_tiny _ f rm s hp2 he (hpos _) (tiny _ (Int.le_refl _))]
    · rw [show max (-(f.emax - f.emin + f.p + 1)) (min n (f.emax - f.emin + f.p + 1)) = n by lia]

/-- **`scalbn` with the clamped scale** is `scalbn`. -/
theorem scalbn_clamp (P : Policy) {f : Format} (hf : f.WF) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) (rm : RoundingMode) (a : Bits f) (n : Int) :
    IEEEFloat.C.scalbn P rm a n = IEEEFloat.C.scalbn P rm a (f.clampScale n) := by
  unfold IEEEFloat.C.scalbn
  cases P.nan.nan1 a with
  | some r => rfl
  | none =>
    simp only
    have hv := decode_valid a
    generalize decode a = x at hv
    rcases x with ⟨s, be, m⟩ | _ | ⟨_, _⟩
    · simp only
      cases h0 : (Value.finite s be m : Value f).isZero
      · simp only [Bool.false_eq_true, ite_false]
        have := finite_scale_clamp P hf hfl het rm hv h0 n
        exact this
      · rfl
    · rfl
    · rfl

end Libm
end IEEEFloat
