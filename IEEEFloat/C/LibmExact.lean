/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.Libm
public import IEEEFloat.Theory.DoubleRounding

@[expose] public section

/-!
# The exactly specified C library functions: exactness, ranges, adjacency

The properties C11 Annex F requires of the functions of
`IEEEFloat/C/LibmSpec.lean`, proved from the specifications.

* **Exactness.**  `fmod` and `remainder` of finite operands with a nonzero
  divisor (`fmod_exact`, `remainder_exact`; F.10.7.1: "the result is exact"
  for `fmod`, IEEE 754-2019 §5.3.1 for `remainder`) and `frexp` of a finite
  value (`frexp_exact`; F.10.3.4) raise no flag, and their results are the
  exact values `x − n·y` and `x · 2^-e`.
* **Ranges.**  `|fmod(x, y)| < |y|` with the sign of `x` (7.12.10.1) and
  `|remainder(x, y)| ≤ |y| / 2` (7.12.10.2); `frexp`'s fraction is in
  `[1/2, 1)` (7.12.6.4).
* **Adjacency** (7.12.11.3).  `Bits.next true a` is the least encoding above
  a non-NaN `a` other than `+∞`, and `Bits.next false a` the greatest below
  one other than `−∞` (`next_up_adjacent`, `next_down_adjacent`): it compares
  above `a`, and no encoding compares strictly between them.
-/

namespace IEEEFloat
namespace Libm

open RatPow

variable {f : Format}

/-! ## Exact rounding -/

/-- The policy's `finite` of a representable value is that value, with no flag. -/
theorem finite_exact (P : Policy) (hf : f.WF) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) (rm : RoundingMode) {q : Rat} (zs : Bool)
    (hq : Representable f q) :
    (P.finite f rm q zs).2 = {} ∧ (decode (P.finite f rm q zs).1).toRat? = some q := by
  unfold Policy.finite
  by_cases h0 : q = 0
  · subst h0
    have hv : (Value.zero zs : Value f).Valid := by
      refine ⟨?_, Nat.two_pow_pos _⟩
      unfold Format.maxBExp
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hf.1; simp at this; lia
    simp only [ite_true, decode_encode hv, true_and]
    simp [Value.zero, Value.toRat?, Value.sig]
  · rw [ite_eq_right h0, policy_roundBits P f rm q hfl het, roundBitsWith_eq, roundBits_def]
    obtain ⟨be, m, h1, hv, hr, hfl0⟩ := round_of_representable hf rm hq h0
    simp only [hfl0]
    refine ⟨rfl, ?_⟩
    rw [decode_encode (h1 ▸ hv)]; exact hr

/-- The magnitude of a signed multiple of a power of two. -/
theorem abs_signRat (s : Bool) (N : Nat) (e : Int) :
    (Value.signRat s * (N : Rat) * 2 ^ e).abs = (N : Rat) * 2 ^ e := by
  have h : (0 : Rat) ≤ (N : Rat) * 2 ^ e := Rat.mul_nonneg Rat.natCast_nonneg (two_zpow_nonneg _)
  cases s
  · simp only [Value.signRat, Bool.false_eq_true, ite_false, Rat.one_mul]; exact Rat.abs_of_nonneg h
  · simp only [Value.signRat, ite_true]
    rw [show (-1 : Rat) * N * 2 ^ e = -((N : Rat) * 2 ^ e) by grind, Rat.abs_neg]
    exact Rat.abs_of_nonneg h

/-- A signed `N · 2^e` is representable when `N ≤ 2^p`, `e ≥ minQuantumExp`
and `N · 2^e < 2^(emax + 1)`. -/
theorem representable_signed (hf : f.WF) (s : Bool) {N : Nat} {e : Int} (hN : N ≤ 2 ^ f.p)
    (he : f.minQuantumExp ≤ e) (hlt : (N : Rat) * 2 ^ e < 2 ^ (f.emax + 1)) :
    Representable f (Value.signRat s * (N : Rat) * 2 ^ e) := by
  have h := representable_natMul hf hN he hlt
  cases s
  · simp only [Value.signRat, Bool.false_eq_true, ite_false, Rat.one_mul]; exact h
  · simp only [Value.signRat, ite_true]
    rw [show (-1 : Rat) * N * 2 ^ e = -((N : Rat) * 2 ^ e) by grind, representable_neg]; exact h

/-- Every valid finite value has magnitude below `2^(emax + 1)`. -/
theorem mag_lt (hf : f.WF) {s : Bool} {be m : Nat} (h : (Value.finite s be m : Value f).Valid) :
    ((Value.finite s be m : Value f).sig : Rat) * 2 ^ (Value.finite s be m : Value f).qexp <
      (2 : Rat) ^ (f.emax + 1) := by
  cases h0 : (Value.finite s be m : Value f).isZero
  · exact (mag_bounds hf h h0).2
  · have : (Value.finite s be m : Value f).sig = 0 := by
      show (if be = 0 then m else 2 ^ f.fracBits + m) = 0
      simp only [Value.isZero, Value.cls, beq_iff_eq] at h0
      split at h0
      · split at h0
        · simp_all
        · simp at h0
      · simp at h0
    rw [this]; simp only [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]; exact two_zpow_pos _

/-! ## Remainders -/

open Fast.Libm in
/-- The remainder's magnitude is at most the dividend's and the divisor's,
below the divisor for `fmod` and at most half of it for `remainder`. -/
theorem remN_bounds (near : Bool) (X Y : Nat) (hY : 0 < Y) :
    (remN near X Y).2 ≤ X ∧ (remN near X Y).2 ≤ Y ∧
      (if near then 2 * (remN near X Y).2 ≤ Y else (remN near X Y).2 < Y) := by
  have h1 := Nat.mod_le X Y
  have h2 := Nat.mod_lt X hY
  unfold remN
  dsimp only
  by_cases hc : (near && (decide (Y < 2 * (X % Y)) || decide (2 * (X % Y) = Y) && X / Y % 2 == 1)) = true
  · rw [ite_eq_left hc]
    have hn : near = true := by cases near <;> simp_all
    have : Y ≤ 2 * (X % Y) := by
      subst hn; simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        beq_iff_eq] at hc; lia
    simp only [hn, ite_true]; refine ⟨by lia, by lia, by lia⟩
  · rw [ite_eq_right hc]
    refine ⟨h1, Nat.le_of_lt h2, ?_⟩
    cases near
    · simp only [Bool.false_eq_true, ite_false]; exact h2
    · simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
        not_or, ite_true] at hc ⊢
      lia

open Fast.Libm in
/-- **The remainders are exact**, with the ranges of 7.12.10.1–2: for finite
`x` and `y ≠ 0` the result is `r = x − n·y` exactly, with no flag, and
`|r| < |y|` (`fmod`, `near = false`) or `|r| ≤ |y| / 2` (`remainder`,
`near = true`). -/
theorem remGen_exact (P : Policy) (hf : f.WF) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) (near : Bool) {a b : Bits f}
    (hn : P.nan.nan2 a b = none) {sx sy : Bool} {bx mx by_ my : Nat}
    (ha : decode a = .finite sx bx mx) (hb : decode b = .finite sy by_ my)
    (hy : (Value.finite sy by_ my : Value f).isZero = false) :
    let x : Value f := .finite sx bx mx
    let y : Value f := .finite sy by_ my
    let r := x.rat - (IEEEFloat.C.remQuot near (x.rat / y.rat) : Rat) * y.rat
    (IEEEFloat.C.remGen P near a b).2 = {} ∧ (decode (IEEEFloat.C.remGen P near a b).1).toRat? = some r ∧
      (if near then 2 * r.abs ≤ y.rat.abs else r.abs < y.rat.abs) := by
  intro x y r
  have hva : x.Valid := by have := decode_valid a; rw [ha] at this; exact this
  have hvb : y.Valid := by have := decode_valid b; rw [hb] at this; exact this
  have hs : 0 < y.sig := sig_pos hy
  have hspec : IEEEFloat.C.remGen P near a b = P.finite f .nearestEven r sx := by
    unfold IEEEFloat.C.remGen; rw [hn]; simp only; rw [ha, hb]; simp only; rw [ite_eq_right (by rw [hy]; decide)]; rfl
  have hR := rem_value near sx sy x.sig y.sig x.qexp y.qexp hs
  dsimp only at hR
  generalize he : min x.qexp y.qexp = e at hR
  generalize hX : x.sig * 2 ^ (x.qexp - e).toNat = X at hR
  generalize hY : y.sig * 2 ^ (y.qexp - e).toNat = Y at hR
  have hr : r = Value.signRat (sx != (remN near X Y).1) * ((remN near X Y).2 : Rat) * 2 ^ e := by
    simp only [r]; rw [rat_sig x, rat_sig y]; exact hR
  have hY0 : 0 < Y := by rw [← hY]; exact Nat.mul_pos hs (Nat.two_pow_pos _)
  obtain ⟨b1, b2, b3⟩ := remN_bounds near X Y hY0
  generalize (remN near X Y).2 = R at hr b1 b2 b3
  have hxs := sig_lt (by have := hf.2; lia) hva
  have hys := sig_lt (by have := hf.2; lia) hvb
  have hRp : R ≤ 2 ^ f.p := by
    by_cases hle : x.qexp ≤ y.qexp
    · have : (x.qexp - e).toNat = 0 := by lia
      rw [this, Nat.pow_zero, Nat.mul_one] at hX; lia
    · have : (y.qexp - e).toNat = 0 := by lia
      rw [this, Nat.pow_zero, Nat.mul_one] at hY; lia
  have hq1 := (qexp_bounds hf hva).1
  have hq2 := (qexp_bounds hf hvb).1
  have hXe : (X : Rat) * 2 ^ e = (x.sig : Rat) * 2 ^ x.qexp := by rw [← hX]; exact scaled_eq _ _ _ (by lia)
  have hYe : (Y : Rat) * 2 ^ e = (y.sig : Rat) * 2 ^ y.qexp := by rw [← hY]; exact scaled_eq _ _ _ (by lia)
  have hRX : (R : Rat) * 2 ^ e ≤ (X : Rat) * 2 ^ e :=
    Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast b1) (two_zpow_nonneg _)
  have hlt : (R : Rat) * 2 ^ e < 2 ^ (f.emax + 1) :=
    Std.lt_of_le_of_lt hRX (hXe ▸ mag_lt hf hva)
  have hrep := representable_signed hf (sx != (remN near X Y).1) hRp
    (by unfold Format.minQuantumExp; lia) hlt
  rw [← hr] at hrep
  rw [hspec]
  obtain ⟨e1, e2⟩ := finite_exact P hf hfl het .nearestEven sx hrep
  refine ⟨e1, e2, ?_⟩
  have hra : r.abs = (R : Rat) * 2 ^ e := by rw [hr, abs_signRat]
  have hya : y.rat.abs = (Y : Rat) * 2 ^ e := by rw [rat_sig y, abs_signRat, hYe]
  rw [hra, hya]
  have hp := two_zpow_pos e
  cases near
  · simp only [Bool.false_eq_true, ite_false] at b3 ⊢
    exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast b3) hp
  · simp only [ite_true] at b3 ⊢
    rw [← Rat.mul_assoc]
    have : ((2 * R : Nat) : Rat) ≤ (Y : Rat) := by exact_mod_cast b3
    rw [Rat.natCast_mul] at this
    exact Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hp)

/-- **`fmod` is exact**, `|fmod(x, y)| < |y|` (7.12.10.1, F.10.7.1). -/
theorem fmod_exact (P : Policy) (hf : f.WF) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) {a b : Bits f}
    (hn : P.nan.nan2 a b = none) {sx sy : Bool} {bx mx by_ my : Nat}
    (ha : decode a = .finite sx bx mx) (hb : decode b = .finite sy by_ my)
    (hy : (Value.finite sy by_ my : Value f).isZero = false) :
    let x : Value f := .finite sx bx mx
    let y : Value f := .finite sy by_ my
    let r := x.rat - (IEEEFloat.C.remQuot false (x.rat / y.rat) : Rat) * y.rat
    (IEEEFloat.C.fmod P a b).2 = {} ∧ (decode (IEEEFloat.C.fmod P a b).1).toRat? = some r ∧ r.abs < y.rat.abs :=
  remGen_exact P hf hfl het false hn ha hb hy

/-- **`remainder` is exact**, `|remainder(x, y)| ≤ |y| / 2` (7.12.10.2,
F.10.7.2). -/
theorem remainder_exact (P : Policy) (hf : f.WF) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) {a b : Bits f}
    (hn : P.nan.nan2 a b = none) {sx sy : Bool} {bx mx by_ my : Nat}
    (ha : decode a = .finite sx bx mx) (hb : decode b = .finite sy by_ my)
    (hy : (Value.finite sy by_ my : Value f).isZero = false) :
    let x : Value f := .finite sx bx mx
    let y : Value f := .finite sy by_ my
    let r := x.rat - (IEEEFloat.C.remQuot true (x.rat / y.rat) : Rat) * y.rat
    (IEEEFloat.C.remainder P a b).2 = {} ∧ (decode (IEEEFloat.C.remainder P a b).1).toRat? = some r ∧
      2 * r.abs ≤ y.rat.abs :=
  remGen_exact P hf hfl het true hn ha hb hy

/-! ## `frexp` -/

/-- **`frexp` is exact** (7.12.6.4, F.10.3.4): for a finite nonzero `x` the
exponent is `e = ⌊log₂ |x|⌋ + 1`, and the fraction is `x / 2^e` exactly, with
no flag, of magnitude in `[1/2, 1)`.  This needs `1/2` to be a normal number,
`emin ≤ −1`, which holds for at least three exponent bits. -/
theorem frexp_exact (P : Policy) (hf : f.WF) (he : 3 ≤ f.e) (hfl : P.flushOutput f = none)
    (het : P.exactTinyUnderflow = false) {a : Bits f} (hn : P.nan.nan1 a = none) {s : Bool}
    {be m : Nat} (ha : decode a = .finite s be m) (h0 : (Value.finite s be m : Value f).isZero = false) :
    let x : Value f := .finite s be m
    let e := (IEEEFloat.C.frexp P a).2
    let r := x.rat / 2 ^ e
    e = floorLog2 (if x.rat < 0 then -x.rat else x.rat) + 1 ∧
      (IEEEFloat.C.frexp P a).1.2 = {} ∧ (decode (IEEEFloat.C.frexp P a).1.1).toRat? = some r ∧
      1 / 2 ≤ r.abs ∧ r.abs < 1 := by
  intro x e r
  have hv : x.Valid := by have := decode_valid a; rw [ha] at this; exact this
  have hs : 0 < x.sig := sig_pos h0
  have hspec : IEEEFloat.C.frexp P a =
      (P.finite f .nearestEven (x.rat / 2 ^ (floorLog2 (if x.rat < 0 then -x.rat else x.rat) + 1)) s,
        floorLog2 (if x.rat < 0 then -x.rat else x.rat) + 1) := by
    unfold IEEEFloat.C.frexp; rw [hn]; simp only; rw [ha]; simp only; rw [ite_eq_right (by rw [h0]; decide)]; rfl
  have he' : e = floorLog2 (if x.rat < 0 then -x.rat else x.rat) + 1 := by simp only [e, hspec]
  refine ⟨he', ?_⟩
  rw [floorLog2_abs x hs] at he'
  generalize hL : Nat.log2 x.sig = L at he'
  have hr : r = Value.signRat s * (x.sig : Rat) * 2 ^ (-(L : Int) - 1) := by
    simp only [r]; rw [he', Fast.Libm.rat_sig x]
    rw [show -(L : Int) - 1 = x.qexp - ((L : Int) + x.qexp + 1) by lia, two_zpow_sub, Rat.div_def,
      Rat.div_def]
    simp only [Rat.mul_assoc]; rfl
  obtain ⟨l1, l2⟩ := natCast_bounds_log2 (Nat.pos_iff_ne_zero.mp hs)
  rw [hL] at l1 l2
  have hp := two_zpow_pos (-(L : Int) - 1)
  have hlo : (1 / 2 : Rat) ≤ (x.sig : Rat) * 2 ^ (-(L : Int) - 1) := by
    have := Rat.mul_le_mul_of_nonneg_right l1 (Rat.le_of_lt hp)
    rw [← two_zpow_add, show (L : Int) + (-(L : Int) - 1) = -1 by lia, two_zpow_neg_one] at this
    exact this
  have hhi : (x.sig : Rat) * 2 ^ (-(L : Int) - 1) < 1 := by
    have := Rat.mul_lt_mul_of_pos_right l2 hp
    rw [← two_zpow_add, show (L : Int) + 1 + (-(L : Int) - 1) = 0 by lia] at this
    exact this
  have hsl : x.sig < 2 ^ f.p := sig_lt (by have := hf.2; lia) hv
  have hLp : L < f.p := by rw [← hL]; exact (Nat.log2_lt (Nat.pos_iff_ne_zero.mp hs)).mpr hsl
  have hbias : 3 ≤ f.bias := by
    unfold Format.bias
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ f.e - 1 by lia); simp at this; lia
  have hrep := representable_signed hf s (Nat.le_of_lt hsl)
    (by unfold Format.minQuantumExp Format.emin Format.fracBits; lia)
    (Std.lt_of_lt_of_le hhi (by
      have := two_zpow_le (show (0 : Int) ≤ f.emax + 1 by unfold Format.emax; lia); exact this))
  rw [← hr] at hrep
  have hfe : (IEEEFloat.C.frexp P a).1 = P.finite f .nearestEven r s := by
    rw [hspec]; simp only [r, e, hspec]
  rw [hfe]
  obtain ⟨e1, e2⟩ := finite_exact P hf hfl het .nearestEven s hrep
  refine ⟨e1, e2, ?_, ?_⟩ <;> rw [hr, abs_signRat]
  · exact hlo
  · exact hhi

/-! ## Adjacency of `nextafter`'s steps -/

/-- The magnitude field `bexp · 2^fb + frac` is the encoding below the sign bit. -/
theorem mag_eq (a : Bits f) :
    a.bexp * 2 ^ f.fracBits + a.frac = a.toNat % 2 ^ (f.e + f.fracBits) := by
  unfold Bits.bexp Bits.frac
  rw [Nat.pow_add, Nat.mul_comm (2 ^ f.e), Nat.mod_mul, Nat.add_comm, Nat.mul_comm]

/-- A number with sign `s` above a magnitude `M`. -/
theorem split_div (s : Bool) {M D : Nat} (hM : M < D) :
    ((if s then D else 0) + M) / D = (if s then 1 else 0) ∧ ((if s then D else 0) + M) % D = M := by
  cases s
  · simp [Nat.div_eq_of_lt hM, Nat.mod_eq_of_lt hM]
  · simp only [ite_true]
    rw [Nat.add_comm, Nat.add_div_right _ (by lia), Nat.add_mod_right, Nat.div_eq_of_lt hM,
      Nat.mod_eq_of_lt hM]
    simp

theorem width_eq (f : Format) : f.width = f.e + f.fracBits + 1 := by unfold Format.width; lia

/-- An encoding is its sign bit above its magnitude. -/
theorem toNat_split (a : Bits f) :
    a.toNat = (if a.sign then 2 ^ (f.e + f.fracBits) else 0) + a.toNat % 2 ^ (f.e + f.fracBits) := by
  have hw : 2 ^ f.width = 2 ^ (f.e + f.fracBits) * 2 := by rw [width_eq, Nat.pow_succ]
  have hlt : a.toNat < 2 ^ (f.e + f.fracBits) * 2 := Nat.lt_of_lt_of_eq a.isLt hw
  have hd : a.toNat / 2 ^ (f.e + f.fracBits) < 2 := Nat.div_lt_of_lt_mul (by lia)
  have h := Nat.div_add_mod a.toNat (2 ^ (f.e + f.fracBits))
  unfold Bits.sign
  rw [Nat.mod_eq_of_lt hd]
  by_cases h1 : a.toNat / 2 ^ (f.e + f.fracBits) = 1
  · simp only [h1, beq_self_eq_true, ite_true]; rw [h1, Nat.mul_one] at h; lia
  · have h0 : a.toNat / 2 ^ (f.e + f.fracBits) = 0 := by lia
    simp only [h0, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    rw [h0, Nat.mul_zero] at h; lia

/-- The sign and magnitude of the encoding of `(if s then 2^W else 0) + M`. -/
theorem fields_ofNat (s : Bool) {M : Nat} (hM : M < 2 ^ (f.e + f.fracBits)) :
    Bits.sign (f := f) (BitVec.ofNat f.width ((if s then 2 ^ (f.e + f.fracBits) else 0) + M)) = s ∧
      (BitVec.ofNat f.width ((if s then 2 ^ (f.e + f.fracBits) else 0) + M)).toNat %
        2 ^ (f.e + f.fracBits) = M := by
  have hN : (if s then 2 ^ (f.e + f.fracBits) else 0) + M < 2 ^ f.width := by
    rw [width_eq, Nat.pow_succ]; cases s <;> simp <;> lia
  have ht : (BitVec.ofNat f.width ((if s then 2 ^ (f.e + f.fracBits) else 0) + M)).toNat =
      (if s then 2 ^ (f.e + f.fracBits) else 0) + M := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  obtain ⟨d1, d2⟩ := split_div s hM
  unfold Bits.sign
  rw [ht, d1, d2]
  cases s <;> simp

/-- The classes of an encoding, read from its magnitude `M`: NaN above
`maxBExp · 2^fb`, infinite at it, zero at `0`. -/
theorem classes_mag (he : 1 ≤ f.e) (a : Bits f) :
    a.isNaN = decide (f.maxBExp * 2 ^ f.fracBits < a.toNat % 2 ^ (f.e + f.fracBits)) ∧
      a.isInf = decide (a.toNat % 2 ^ (f.e + f.fracBits) = f.maxBExp * 2 ^ f.fracBits) ∧
      a.isZero = decide (a.toNat % 2 ^ (f.e + f.fracBits) = 0) := by
  rw [← mag_eq]
  unfold Bits.isNaN Bits.isInf Bits.isZero
  rw [decode_eq_decodeFields]
  unfold decodeFields
  have hb := a.bexp_lt
  have hfr := a.frac_lt
  have hmx : f.maxBExp + 1 = 2 ^ f.e := by
    unfold Format.maxBExp; have := Nat.one_le_two_pow (n := f.e); lia
  have hf0 := Nat.two_pow_pos f.fracBits
  have hm1 : 1 ≤ f.maxBExp := by
    unfold Format.maxBExp; have := Nat.pow_le_pow_right (show 0 < 2 by decide) he; simp at this; lia
  by_cases h : a.bexp = f.maxBExp
  · rw [ite_eq_left h]; rw [h]
    have : 2 ^ f.fracBits ≤ f.maxBExp * 2 ^ f.fracBits := by
      have := Nat.mul_le_mul_right (2 ^ f.fracBits) hm1; lia
    by_cases h2 : a.frac = 0
    · rw [ite_eq_left h2, h2]; simp [Value.isNaN, Value.isInf, Value.isZero, Value.cls]; lia
    · rw [ite_eq_right h2]; simp [Value.isNaN, Value.isInf, Value.isZero, Value.cls]; lia
  · rw [ite_eq_right h]
    have hlt : a.bexp * 2 ^ f.fracBits + 2 ^ f.fracBits ≤ f.maxBExp * 2 ^ f.fracBits := by
      have := Nat.mul_le_mul_right (2 ^ f.fracBits) (show a.bexp + 1 ≤ f.maxBExp by lia)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    simp only [Value.isNaN, Value.isInf, Value.isZero, Value.cls]
    refine ⟨by simp; lia, by simp; lia, ?_⟩
    by_cases h0 : a.bexp = 0
    · rw [ite_eq_left h0, h0]
      by_cases h3 : a.frac = 0
      · simp [h3]
      · simp [h3]
    · rw [ite_eq_right h0]
      have : 2 ^ f.fracBits ≤ a.bexp * 2 ^ f.fracBits := by
        have := Nat.mul_le_mul_right (2 ^ f.fracBits) (show 1 ≤ a.bexp by lia); lia
      simp; lia

/-- The comparison of two non-NaN encodings is the order of their keys. -/
theorem cmp_keyB (he : 2 ≤ f.e) {a c : Bits f} (ha : a.isNaN = false) (hc : c.isNaN = false) :
    Spec.cmp f a c =
      if Fast.keyB a < Fast.keyB c then .lt else if Fast.keyB c < Fast.keyB a then .gt else .eq := by
  rw [← Ref.cmp_eq_spec, ← Fast.cmpKeyB_eq he]
  unfold Fast.cmpKeyB
  simp [ha, hc]

/-- The key in terms of the sign and the magnitude. -/
theorem keyB_eq (a : Bits f) :
    Fast.keyB a = if a.sign then -((a.toNat % 2 ^ (f.e + f.fracBits) : Nat) : Int)
      else ((a.toNat % 2 ^ (f.e + f.fracBits) : Nat) : Int) := by
  unfold Fast.keyB; rw [mag_eq]

/-- **A step moves the key by one**: from a non-NaN `a` that is not the
infinity of the direction, `Bits.next up a` is not a NaN, and its key is
`a`'s plus one (`up`) or minus one. -/
theorem next_key (he : 2 ≤ f.e) (hp : 2 ≤ f.p) (up : Bool) (a : Bits f) (hna : a.isNaN = false)
    (hni : ¬(a.isInf = true ∧ a.sign = !up)) :
    (Bits.next up a).isNaN = false ∧
      Fast.keyB (Bits.next up a) = Fast.keyB a + (if up then 1 else -1) := by
  obtain ⟨c1, c2, c3⟩ := classes_mag (by lia) a
  have hW : f.maxBExp * 2 ^ f.fracBits + 2 ^ f.fracBits = 2 ^ (f.e + f.fracBits) := by
    unfold Format.maxBExp
    rw [Nat.pow_add, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel Nat.one_le_two_pow]
  have hfb : 1 ≤ f.fracBits := by unfold Format.fracBits; lia
  have hf2 : 2 ≤ 2 ^ f.fracBits := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hfb; simpa using this
  have hsplit := toNat_split a
  rw [keyB_eq a]
  generalize hM : a.toNat % 2 ^ (f.e + f.fracBits) = M at c1 c2 c3 hsplit
  have hMle : M ≤ f.maxBExp * 2 ^ f.fracBits := by
    rw [hna] at c1; simp at c1; lia
  unfold Bits.next
  by_cases hz : a.isZero = true
  · rw [ite_eq_left hz]
    have hM0 : M = 0 := by rw [hz] at c3; simpa using c3.symm
    have hv : (Value.finite (!up) 0 1 : Value f).Valid := ⟨by
        unfold Format.maxBExp; have := Nat.pow_le_pow_right (show 0 < 2 by decide) he; simp at this; lia,
      by lia⟩
    have hd := decode_encode hv
    have he' : (encode (Value.finite (!up) 0 1) : Bits f) =
        BitVec.ofNat f.width ((if !up then 2 ^ (f.e + f.fracBits) else 0) + 1) := by
      rw [encode_eq_encodeFields]; simp only [encodeFields, Bits.ofFields, Nat.zero_mul, Nat.add_zero]
    obtain ⟨g1, g2⟩ := fields_ofNat (f := f) (!up) (M := 1) (by lia)
    refine ⟨?_, ?_⟩
    · unfold Bits.isNaN; rw [hd]; rfl
    · rw [keyB_eq, he', g1, g2, hM0]; cases up <;> simp
  · rw [ite_eq_right hz]
    have hM1 : 1 ≤ M := by
      have : M ≠ 0 := by intro h; rw [h] at c3; simp at c3; exact hz c3
      lia
    by_cases hs : (a.sign != up) = true
    · rw [ite_eq_left hs]
      have hsu : a.sign = !up := by cases h1 : a.sign <;> cases up <;> simp_all
      have hMi : M < f.maxBExp * 2 ^ f.fracBits := by
        have : M ≠ f.maxBExp * 2 ^ f.fracBits := by
          intro h; apply hni; refine ⟨?_, hsu⟩; rw [c2, h]; simp
        lia
      have hN : a.toNat + 1 = (if !up then 2 ^ (f.e + f.fracBits) else 0) + (M + 1) := by
        rw [← hsu]; lia
      obtain ⟨g1, g2⟩ := fields_ofNat (f := f) (!up) (M := M + 1) (by lia)
      obtain ⟨d1, _, _⟩ := classes_mag (by lia) (BitVec.ofNat f.width (a.toNat + 1) : Bits f)
      rw [hN] at d1 ⊢
      refine ⟨by rw [d1, g2]; simp; lia, ?_⟩
      rw [keyB_eq, g1, g2, hsu]; cases up <;> simp <;> lia
    · rw [ite_eq_right hs]
      have hsu : a.sign = up := by cases h1 : a.sign <;> cases up <;> simp_all
      have hN : a.toNat - 1 = (if up then 2 ^ (f.e + f.fracBits) else 0) + (M - 1) := by
        rw [← hsu]; lia
      obtain ⟨g1, g2⟩ := fields_ofNat (f := f) up (M := M - 1) (by lia)
      obtain ⟨d1, _, _⟩ := classes_mag (by lia) (BitVec.ofNat f.width (a.toNat - 1) : Bits f)
      rw [hN] at d1 ⊢
      refine ⟨by rw [d1, g2]; simp; lia, ?_⟩
      rw [keyB_eq, g1, g2, hsu]; cases up <;> simp <;> lia

/-- **`nextafter` steps to the neighbour** (7.12.11.3): for a non-NaN `a`
other than the infinity of the direction, `Bits.next up a` compares above `a`
(`up`) or below it, and no non-NaN encoding compares strictly between them. -/
theorem next_adjacent (he : 2 ≤ f.e) (hp : 2 ≤ f.p) (up : Bool) (a : Bits f) (hna : a.isNaN = false)
    (hni : ¬(a.isInf = true ∧ a.sign = !up)) :
    let o : Spec.Cmp := if up then .lt else .gt
    Spec.cmp f a (Bits.next up a) = o ∧
      ∀ c : Bits f, c.isNaN = false → ¬(Spec.cmp f a c = o ∧ Spec.cmp f c (Bits.next up a) = o) := by
  intro o
  obtain ⟨n1, n2⟩ := next_key he hp up a hna hni
  refine ⟨?_, ?_⟩
  · rw [cmp_keyB he hna n1, n2]
    cases up <;> simp only [o, Bool.false_eq_true, ite_true, ite_false] <;> split <;> (try split) <;>
      first | rfl | (exfalso; lia)
  · intro c hc ⟨h1, h2⟩
    rw [cmp_keyB he hna hc] at h1
    rw [cmp_keyB he hc n1, n2] at h2
    cases up <;> simp only [o, Bool.false_eq_true, ite_true, ite_false] at h1 h2 <;>
      (split at h1 <;> (try split at h1) <;> split at h2 <;> (try split at h2) <;>
        first | lia | (simp_all; done) | contradiction)

end Libm
end IEEEFloat
