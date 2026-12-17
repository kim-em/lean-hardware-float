/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.ToInt
public import IEEEFloat.Literal.ConvertCorrect
public import IEEEFloat.Core.Compare
public import IEEEFloat.Theory.RoundInterval

@[expose] public section

/-!
# Core's decimal conversion against `ofDecimal`

* `pack_ofScientific`: core's model conversion `UnpackedFloat.ofScientific m e`,
  packed, is `ofDecimal f .nearestEven m e`, the correctly rounded `m · 10^e`
  (IEEE 754-2019 §5.12.2), for every format with `p ≤ 2^e`.  (Core rounds
  every exponent below `-(2^e + log₂ m)` to zero; for a format whose
  significand is much wider than its exponent range that cut-off would be
  too early.  binary64 and binary32 are far from it.)
* `float64_ofScientific`, `float32_ofScientific`: `Float.ofScientific m s e`
  and `Float32.ofScientific m s e` are `ofDecimal` at `binary64`/`binary32`
  of `m · 10^(±e)`.  This covers both of core's paths: the fast path, which
  multiplies or divides the exactly represented `m` by an exactly
  represented power of ten from a table (one rounding of the exact value,
  `pack_fast`), and the model fallback (`pack_ofScientific`).
* `float64_ofNat`, `float64_ofInt` (and for `Float32`): `Float.ofNat n` is the
  rounding of `n`, and `Float.ofNat`/`Float.ofInt` are the generic
  `Spec.ofInt` under any policy without output flushing.

None of these results is a NaN, so no canonicalisation is involved.
-/

namespace IEEEFloat
namespace Core

open Float.Model UnpackedFloat RatPow LitConv

variable {f : Format} [hf : f.IsWF]

omit hf in
theorem finite_ne_zero {q : Rat} (hq : q ≠ 0) (zs : Bool) :
    (Spec.finite f .nearestEven q zs).1 = (roundBits f .nearestEven q).1 := by
  unfold Spec.finite; rw [ite_eq_right hq]

theorem natCast_ne_zero {n : Nat} (h : n ≠ 0) : (n : Rat) ≠ 0 := by exact_mod_cast h

theorem dec_ne_zero {m : Nat} (hm : m ≠ 0) (e : Int) : (m : Rat) * (10 : Rat) ^ e ≠ 0 :=
  Rat.ne_of_gt (Rat.mul_pos (by exact_mod_cast (show 0 < m by lia)) (ten_zpow_pos e))

theorem pack_ofScientific (hpe : f.p ≤ 2 ^ f.e) (m : Nat) (e : Int) :
    (pack f.toCore (UnpackedFloat.ofScientific f.toCore m e) : Bits f) = (ofDecimal f .nearestEven m e).1 := by
  have hwf := hf.wf
  have hE : 2 ^ (f.e - 1) ≤ 2 ^ f.e := Nat.pow_le_pow_right (by decide) (by lia)
  have hE1 : 1 ≤ 2 ^ (f.e - 1) := Nat.one_le_two_pow
  have hp3 : 3 ≤ f.p := hwf.2
  unfold UnpackedFloat.ofScientific
  split
  · rename_i hm
    subst hm
    rw [show (Sign.positive) = sgn false from rfl, pack_zero_eq]
    unfold ofDecimal
    rw [show ((0 : Nat) : Rat) * (10 : Rat) ^ e = 0 by rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul],
      roundBits_zero]
  rename_i hm
  split
  · rename_i he
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e by lia)
    rw [show (Sign.positive) = sgn false from rfl, pack_infinity_eq,
      ofDecimal_of_huge f .nearestEven (huge_of_estimate hm ?_)]
    · rfl
    · rw [Format.toCore_exponentBits] at he
      unfold Format.emax Format.bias
      have : ((2 ^ f.e : Nat) : Int) = (2 : Int) ^ f.e := by push_cast; rfl
      lia
  split
  · rename_i _ he
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -e by lia)
    rw [show e = -(t : Int) by lia, show (Sign.positive) = sgn false from rfl, pack_zero_eq,
      ofDecimal_of_tiny f .nearestEven hwf hm (tiny_of_nat hwf ?_)]
    · rfl
    · rw [Format.toCore_exponentBits] at he
      have hts : (tinyShift f : Int) = f.p - f.emin := tinyShift_eq hwf
      have hemin : f.emin = 1 - ((2 ^ (f.e - 1) - 1 : Nat) : Int) := rfl
      have h2 : ((2 ^ f.e : Nat) : Int) = (2 : Int) ^ f.e := by push_cast; rfl
      have hL : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
      have hlt : m * 2 ^ tinyShift f < 2 ^ (3 * t) := by
        calc m * 2 ^ tinyShift f < 2 ^ (m.log2 + 1) * 2 ^ tinyShift f :=
              Nat.mul_lt_mul_of_pos_right hL (Nat.two_pow_pos _)
          _ = 2 ^ (m.log2 + 1 + tinyShift f) := by rw [← Nat.pow_add]
          _ ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by decide) (by lia)
      exact Nat.lt_of_lt_of_le hlt (eight_pow_le_ten_pow t)
  split
  · rename_i _ _ he
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le he
    have hmb : f.toCore.mantissaBits = f.p := by
      show 1 + f.fracBits = f.p; unfold Format.fracBits; lia
    show (pack f.toCore (roundWithAccuracy f.toCore (Sign.positive * Sign.positive)
      ((m <<< f.toCore.mantissaBits) * 10 ^ (t : Int).toNat) (-(f.toCore.mantissaBits : Int) + 0) .exact) : Bits f) = _
    rw [hmb, show (t : Int).toNat = t by lia, show (Sign.positive * Sign.positive) = sgn false from rfl]
    have hn : 0 < (m <<< f.p) * 10 ^ t := by
      rw [Nat.shiftLeft_eq]; exact Nat.mul_pos (Nat.mul_pos (by lia) (Nat.two_pow_pos _)) (Nat.pow_pos (by decide))
    have hk : -(f.p : Int) + 0 ≤ f.quantumExp (Ref.log2 ((m <<< f.p) * 10 ^ t) 1 (-(f.p : Int) + 0)) := by
      rw [log2_of_div hn Nat.one_pos _ (by simpa using hn), Nat.div_one]
      have : f.p ≤ ((m <<< f.p) * 10 ^ t).log2 := (Nat.le_log2 (by lia)).2 (by
        rw [Nat.shiftLeft_eq]
        calc 2 ^ f.p ≤ m * 2 ^ f.p := Nat.le_mul_of_pos_left _ (by lia)
          _ ≤ m * 2 ^ f.p * 10 ^ t := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
      unfold Format.quantumExp Format.fracBits
      lia
    have h := pack_roundWithAccuracy (f := f) false hn Nat.one_pos hk
    rw [Nat.div_one, Nat.mod_one, accuracyOfFraction_zero] at h
    rw [h, ref_round_eq_finite false hn Nat.one_pos _ (q := (m : Rat) * (10 : Rat) ^ (t : Int)) ?_ false,
      finite_ne_zero (dec_ne_zero hm _)]
    · rfl
    · rw [Nat.shiftLeft_eq, Rat.natCast_mul, Rat.natCast_mul, ten_zpow_natCast, natCast_two_pow,
        show Value.signRat false = 1 from rfl, Rat.one_mul, Rat.div_def,
        show ((1 : Nat) : Rat)⁻¹ = 1 from Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1), Rat.mul_one,
        Int.add_zero]
      have h2 : (2 : Rat) ^ (f.p : Int) * 2 ^ (-(f.p : Int)) = 1 := by
        rw [← two_zpow_add, show (f.p : Int) + -(f.p : Int) = 0 by lia]; rfl
      rw [Rat.mul_assoc ((m : Rat) * 2 ^ (f.p : Int)), Rat.mul_comm (((10 ^ t : Nat) : Rat)) (2 ^ (-(f.p : Int))),
        ← Rat.mul_assoc ((m : Rat) * 2 ^ (f.p : Int)), Rat.mul_assoc (m : Rat) (2 ^ (f.p : Int)), h2, Rat.mul_one]
  · rename_i _ _ he
    show (pack f.toCore (UnpackedFloat.div f.toCore (.finite (sgn false) m 0 _)
      (.finite (sgn false) (10 ^ (-e).toNat) 0 _)) : Bits f) = _
    simp only [UnpackedFloat.div]
    have hq : (Value.signRat false * (m : Rat) * 2 ^ (0 : Int)) /
        (Value.signRat false * ((10 ^ (-e).toNat : Nat) : Rat) * 2 ^ (0 : Int)) = (m : Rat) * (10 : Rat) ^ e := by
      rw [show (10 : Rat) ^ e = 10 ^ (-(((-e).toNat : Nat) : Int)) by congr 1; lia, Rat.zpow_neg, ten_zpow_natCast,
        show Value.signRat false = 1 from rfl, Rat.one_mul, Rat.one_mul,
        show (2 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one, Rat.mul_one, Rat.div_def]
    rw [pack_div_finite (by lia) (Nat.pow_pos (by decide)) false, hq, finite_ne_zero (dec_ne_zero hm _)]
    rfl

/-! ## Exact operands -/

omit hf in
/-- With zero sign `+`, the finite result is the rounding of the rational. -/
theorem finite_false (q : Rat) : (Spec.finite f .nearestEven q false).1 = (roundBits f .nearestEven q).1 := by
  by_cases hq : q = 0
  · subst hq; unfold Spec.finite; rw [ite_eq_left rfl, roundBits_zero]
  · exact finite_ne_zero hq false

/-- Core's conversion of a natural number is its rounding. -/
theorem pack_ofInt_nat (n : Nat) :
    (pack f.toCore (UnpackedFloat.ofInt f.toCore (n : Int)) : Bits f) = (roundBits f .nearestEven (n : Rat)).1 := by
  unfold UnpackedFloat.ofInt
  rw [show (Sign.positive) = sgn false from rfl, pack_normalize, finite_false,
    show ((n : Int) : Rat) * 2 ^ (0 : Int) = (n : Rat) by
      rw [show (2 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one, Rat.intCast_natCast]]

/-- The encoding of a positive representable rational decodes to a finite nonzero value of it. -/
theorem decode_exact {q : Rat} (hrep : Representable f q) (hq : 0 < q) :
    ∃ be mm, decode (roundBits f .nearestEven q).1 = .finite false be mm ∧
      (Value.finite false be mm : Value f).Valid ∧ (Value.finite false be mm : Value f).sig ≠ 0 ∧
      (Value.finite false be mm : Value f).rat = q := by
  have hq0 : q ≠ 0 := Rat.ne_of_gt hq
  obtain ⟨be, mm, h1, hv, h3, -⟩ := round_of_representable hf.wf .nearestEven hrep hq0
  have hneg : decide (q < 0) = false := decide_eq_false (fun h => Rat.lt_irrefl (Std.lt_of_lt_of_le h (Rat.le_of_lt hq)))
  rw [hneg] at h1 hv
  have hd : decode (roundBits f .nearestEven q).1 = .finite false be mm := by
    show decode (encode (round f .nearestEven q).1) = _
    rw [h1]; exact decode_encode hv
  rw [h1, Value.toRat?_finite, Option.some.injEq] at h3
  have hrat : (Value.finite false be mm : Value f).rat = q := by rw [rat_finite]; exact h3
  refine ⟨be, mm, hd, hv, fun h0 => hq0 ?_, hrat⟩
  obtain ⟨rfl, rfl⟩ := sig_eq_zero.1 h0
  rw [← hrat, rat_zero]

/-- Core's product of the encodings of a representable `x ≥ 0` and a positive representable `y`
is the rounding of `x · y`. -/
theorem pack_mul_exact {x y : Rat} (hx : Representable f x) (hx0 : 0 ≤ x) (hy : Representable f y)
    (hy0 : 0 < y) :
    (pack f.toCore (UnpackedFloat.mul f.toCore (unpack f.toCore (roundBits f .nearestEven x).1)
      (unpack f.toCore (roundBits f .nearestEven y).1)) : Bits f) = (roundBits f .nearestEven (x * y)).1 := by
  obtain ⟨be', m', hdy, hvy, hsy, hry⟩ := decode_exact hy hy0
  rw [unpack_eq, unpack_eq, hdy, ofValue_finite hsy]
  by_cases hxz : x = 0
  · subst hxz
    rw [roundBits_zero, Rat.zero_mul, roundBits_zero]
    show (pack f.toCore (UnpackedFloat.mul f.toCore (ofValue (decode (encode (Value.finite false 0 0 : Value f)))) _) : Bits f) = _
    rw [decode_encode (by exact ⟨by unfold Format.maxBExp; have : 2 ^ 1 ≤ 2 ^ f.e := Nat.pow_le_pow_right (by decide) (by have := hf.wf.1; lia); lia, Nat.two_pow_pos f.fracBits⟩),
      ofValue_zero]
    simp only [UnpackedFloat.mul, sgn_mul]
    exact pack_zero_eq false
  · have hx0 : 0 < x := Std.lt_of_le_of_ne hx0 (Ne.symm hxz)
    obtain ⟨be, m, hdx, hvx, hsx, hrx⟩ := decode_exact hx hx0
    rw [hdx, ofValue_finite hsx]
    simp only [UnpackedFloat.mul]
    rw [pack_mul_finite hvx hvy hsx hsy false, hrx, hry, finite_false]

/-- The same for the quotient. -/
theorem pack_div_exact {x y : Rat} (hx : Representable f x) (hx0 : 0 ≤ x) (hy : Representable f y)
    (hy0 : 0 < y) :
    (pack f.toCore (UnpackedFloat.div f.toCore (unpack f.toCore (roundBits f .nearestEven x).1)
      (unpack f.toCore (roundBits f .nearestEven y).1)) : Bits f) = (roundBits f .nearestEven (x / y)).1 := by
  obtain ⟨be', m', hdy, hvy, hsy, hry⟩ := decode_exact hy hy0
  rw [unpack_eq, unpack_eq, hdy, ofValue_finite hsy]
  by_cases hxz : x = 0
  · subst hxz
    rw [roundBits_zero, rat_zero_div, roundBits_zero]
    show (pack f.toCore (UnpackedFloat.div f.toCore (ofValue (decode (encode (Value.finite false 0 0 : Value f)))) _) : Bits f) = _
    rw [decode_encode (by exact ⟨by unfold Format.maxBExp; have : 2 ^ 1 ≤ 2 ^ f.e := Nat.pow_le_pow_right (by decide) (by have := hf.wf.1; lia); lia, Nat.two_pow_pos f.fracBits⟩),
      ofValue_zero]
    simp only [UnpackedFloat.div, sgn_div]
    exact pack_zero_eq false
  · have hx0 : 0 < x := Std.lt_of_le_of_ne hx0 (Ne.symm hxz)
    obtain ⟨be, m, hdx, hvx, hsx, hrx⟩ := decode_exact hx hx0
    rw [hdx, ofValue_finite hsx]
    simp only [UnpackedFloat.div]
    rw [pack_div_finite (Nat.pos_of_ne_zero hsx) (Nat.pos_of_ne_zero hsy) false, ← rat_finite, ← rat_finite,
      hrx, hry, finite_false]

omit hf in
theorem emin_nonpos (hwf : f.WF) : f.emin ≤ 0 := by
  unfold Format.emin Format.bias
  unfold Format.WF at hwf
  have : 2 ^ 1 ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by lia)
  lia

/-- `a · 2^k` is representable when `a ≤ 2^p`, `0 ≤ k` and `p + k ≤ emax`. -/
theorem representable_natMul {a k : Nat} (ha : a ≤ 2 ^ f.p) (hk : (f.p : Int) + k ≤ f.emax) :
    Representable f ((a * 2 ^ k : Nat) : Rat) := by
  have hwf := hf.wf
  have hQ : f.minQuantumExp ≤ (k : Int) := by
    have := emin_nonpos hwf
    unfold Format.minQuantumExp; lia
  have hq : ((a * 2 ^ k : Nat) : Rat) = (a : Rat) * 2 ^ (k : Int) := by
    rw [Rat.natCast_mul, two_zpow_natCast]
  rw [hq]
  apply representable_of_onGrid hwf (Grid.onGrid_natMul hwf ha hQ)
  rw [Rat.abs_of_nonneg (Grid.natMul_pow_nonneg _ _)]
  have h1 : (a : Rat) * 2 ^ (k : Int) ≤ (2 : Rat) ^ ((f.p : Int) + k) := by
    rw [two_zpow_add, two_zpow_natCast f.p]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ha) (Rat.le_of_lt (two_zpow_pos _))
  exact Rat.le_trans h1 (Rat.le_trans (two_zpow_le_two_zpow hk) (Grid.pow_emax_le_maxFiniteRat hwf))

theorem representable_nat {a : Nat} (ha : a ≤ 2 ^ f.p) (hp : (f.p : Int) ≤ f.emax) :
    Representable f (a : Rat) := by
  have := representable_natMul (f := f) (k := 0) ha (by lia)
  simpa using this

theorem representable_ten_pow {k : Nat} (h5 : 5 ^ k ≤ 2 ^ f.p) (hk : (f.p : Int) + k ≤ f.emax) :
    Representable f ((10 ^ k : Nat) : Rat) := by
  rw [ten_pow_split]; exact representable_natMul h5 hk

/-- Core's fast path: the product or quotient of the encodings of `m` and `10^k` when both are
exactly representable. -/
theorem pack_fast (m k : Nat) (hm : m ≤ 2 ^ f.p) (h5 : 5 ^ k ≤ 2 ^ f.p) (hk : (f.p : Int) + k ≤ f.emax)
    (s : Bool) :
    (pack f.toCore ((bif s then UnpackedFloat.div f.toCore else UnpackedFloat.mul f.toCore)
      (unpack f.toCore (roundBits f .nearestEven (m : Rat)).1)
      (unpack f.toCore (roundBits f .nearestEven ((10 ^ k : Nat) : Rat)).1)) : Bits f) =
      (ofDecimal f .nearestEven m (if s then -(k : Int) else k)).1 := by
  have hrm := representable_nat (f := f) hm (by lia)
  have hr10 := representable_ten_pow (f := f) h5 hk
  have h0 : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
  have h10 : (0 : Rat) < ((10 ^ k : Nat) : Rat) := by exact_mod_cast Nat.pow_pos (by decide)
  unfold ofDecimal
  cases s
  · rw [Bool.cond_false, pack_mul_exact hrm h0 hr10 h10]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ten_zpow_natCast]
  · rw [Bool.cond_true, pack_div_exact hrm h0 hr10 h10]
    simp only [↓reduceIte]
    rw [Rat.zpow_neg, ten_zpow_natCast, Rat.div_def]

/-- Rounding never gives a NaN. -/
theorem isNaN_roundBits (q : Rat) : (roundBits f .nearestEven q).1.isNaN = false := by
  rw [RoundInterval.roundBits_fst]
  unfold Bits.isNaN
  rw [decode_encode (round_valid hf.wf .nearestEven q)]
  exact round_not_nan hf.wf .nearestEven q

/-- Core's negation of a rounded value is the rounding of the negation. -/
theorem pack_neg_roundBits {q : Rat} (hq : q ≠ 0) :
    (pack f.toCore (UnpackedFloat.neg (unpack f.toCore (roundBits f .nearestEven q).1)) : Bits f) =
      (roundBits f .nearestEven (-q)).1 := by
  rw [← neg_eq, canon_of_not_isNaN (by rw [Spec.isNaN_neg]; exact isNaN_roundBits q),
    RoundInterval.roundBits_ne_neg hf.wf hq]

omit hf in
theorem ofDecimal_zero_fst (n : Nat) :
    (ofDecimal f .nearestEven n 0).1 = (roundBits f .nearestEven (n : Rat)).1 := by
  unfold ofDecimal; rw [show (10 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one]

/-- Under a policy without output flushing, `Spec.ofInt` of a natural number is its rounding. -/
theorem spec_ofInt_nat {P : Policy} (hP : P.flushOutput f = none) (n : Nat) :
    (Spec.ofInt P f .nearestEven (n : Int)).1 = (roundBits f .nearestEven (n : Rat)).1 := by
  rw [ofInt_eq hP, pack_ofInt_nat]

theorem spec_ofInt_negSucc {P : Policy} (hP : P.flushOutput f = none) (n : Nat) :
    (Spec.ofInt P f .nearestEven (Int.negSucc n)).1 =
      (pack f.toCore (UnpackedFloat.neg (unpack f.toCore (roundBits f .nearestEven ((n + 1 : Nat) : Rat)).1)) : Bits f) := by
  rw [pack_neg_roundBits (natCast_ne_zero (by lia)), ofInt_eq hP]
  unfold UnpackedFloat.ofInt
  rw [show (Sign.positive) = sgn false from rfl, pack_normalize, finite_false]
  congr 2
  rw [show (2 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one, Int.negSucc_eq, Rat.intCast_neg,
    show ((n : Int) + 1 : Int) = ((n + 1 : Nat) : Int) by lia, Rat.intCast_natCast]

/-! ## `Float` and `Float32` -/

theorem tab64 : ∀ i, i < 23 → Float.exactlyRepresentablePowersOfTen[i]?.map (·.toBits) =
    some (UInt64.ofBitVec (pack Format.binary64.toCore (UnpackedFloat.ofInt Format.binary64.toCore ((10 ^ i : Nat) : Int)))) := by
  decide +kernel

theorem tab32 : ∀ i, i < 11 → Float32.exactlyRepresentablePowersOfTen[i]?.map (·.toBits) =
    some (UInt32.ofBitVec (pack Format.binary32.toCore (UnpackedFloat.ofInt Format.binary32.toCore ((10 ^ i : Nat) : Int)))) := by
  decide +kernel

/-- Core's `Float.ofScientific` (both the exact-power fast path and the model) is `ofDecimal` at
`binary64` in round to nearest even. -/
theorem float64_ofScientific (m : Nat) (s : Bool) (e : Nat) :
    (Float.ofScientific m s e).toBits.toBitVec =
      (ofDecimal Format.binary64 .nearestEven m (if s then -(e : Int) else e)).1 := by
  unfold Float.ofScientific
  split
  · rename_i h
    have hA : (m.toUInt64.toFloat).toBits.toBitVec = (roundBits Format.binary64 .nearestEven (m : Rat)).1 := by
      rw [← pack_ofInt_nat]
      show pack Format.binary64.toCore (UnpackedFloat.ofInt Format.binary64.toCore (m.toUInt64.toNat : Int)) = _
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by lia)]
    have hlt : e < Float.exactlyRepresentablePowersOfTen.size := by
      simp only [Float.exactlyRepresentablePowersOfTen, List.size_toArray, List.length_cons, List.length_nil]; lia
    have hB : (Float.exactlyRepresentablePowersOfTen[e]'hlt).toBits.toBitVec =
        (roundBits Format.binary64 .nearestEven ((10 ^ e : Nat) : Rat)).1 := by
      have := tab64 e (by lia)
      rw [Array.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at this
      rw [this, ← pack_ofInt_nat]
    have := pack_fast (f := Format.binary64) m e (by show m ≤ 2 ^ 53; lia)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) h.2) (by decide : 5 ^ 22 ≤ 2 ^ 53))
      (by show (53 : Int) + e ≤ 1023; lia) s
    cases s
    · show pack Format.binary64.toCore (UnpackedFloat.mul Format.binary64.toCore
        (unpack Format.binary64.toCore (m.toUInt64.toFloat).toBits.toBitVec)
        (unpack Format.binary64.toCore (Float.exactlyRepresentablePowersOfTen[e]'hlt).toBits.toBitVec)) = _
      rw [hA, hB]; exact this
    · show pack Format.binary64.toCore (UnpackedFloat.div Format.binary64.toCore
        (unpack Format.binary64.toCore (m.toUInt64.toFloat).toBits.toBitVec)
        (unpack Format.binary64.toCore (Float.exactlyRepresentablePowersOfTen[e]'hlt).toBits.toBitVec)) = _
      rw [hA, hB]; exact this
  · cases s
    · exact pack_ofScientific (f := Format.binary64) (by decide) m _
    · exact pack_ofScientific (f := Format.binary64) (by decide) m _

/-- Core's `Float.ofNat` is the rounding of `n` at `binary64` in round to nearest even. -/
theorem float64_ofNat (n : Nat) :
    (Float.ofNat n).toBits.toBitVec = (roundBits Format.binary64 .nearestEven (n : Rat)).1 := by
  rw [← ofDecimal_zero_fst]
  exact float64_ofScientific n false 0

/-- Core's `Float.ofNat` is the generic `Spec.ofInt` under a policy without output flushing. -/
theorem float64_ofNat_spec {P : Policy} (hP : P.flushOutput Format.binary64 = none) (n : Nat) :
    (Float.ofNat n).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n).1 := by
  rw [float64_ofNat, spec_ofInt_nat hP]

/-- Core's `Float.ofInt` is the generic `Spec.ofInt` under a policy without output flushing. -/
theorem float64_ofInt {P : Policy} (hP : P.flushOutput Format.binary64 = none) (n : Int) :
    (Float.ofInt n).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n).1 := by
  cases n with
  | ofNat n => exact float64_ofNat_spec hP n
  | negSucc n =>
    rw [spec_ofInt_negSucc hP, ← float64_ofNat]
    rfl

/-- Core's `Float32.ofScientific` (both the exact-power fast path and the model) is `ofDecimal` at
`binary32` in round to nearest even. -/
theorem float32_ofScientific (m : Nat) (s : Bool) (e : Nat) :
    (Float32.ofScientific m s e).toBits.toBitVec =
      (ofDecimal Format.binary32 .nearestEven m (if s then -(e : Int) else e)).1 := by
  unfold Float32.ofScientific
  split
  · rename_i h
    have hA : (m.toUInt64.toFloat32).toBits.toBitVec = (roundBits Format.binary32 .nearestEven (m : Rat)).1 := by
      rw [← pack_ofInt_nat]
      show pack Format.binary32.toCore (UnpackedFloat.ofInt Format.binary32.toCore (m.toUInt64.toNat : Int)) = _
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by lia)]
    have hlt : e < Float32.exactlyRepresentablePowersOfTen.size := by
      simp only [Float32.exactlyRepresentablePowersOfTen, List.size_toArray, List.length_cons, List.length_nil]; lia
    have hB : (Float32.exactlyRepresentablePowersOfTen[e]'hlt).toBits.toBitVec =
        (roundBits Format.binary32 .nearestEven ((10 ^ e : Nat) : Rat)).1 := by
      have := tab32 e (by lia)
      rw [Array.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at this
      rw [this, ← pack_ofInt_nat]
    have := pack_fast (f := Format.binary32) m e (by show m ≤ 2 ^ 24; lia)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) h.2) (by decide : 5 ^ 10 ≤ 2 ^ 24))
      (by show (24 : Int) + e ≤ 127; lia) s
    cases s
    · show pack Format.binary32.toCore (UnpackedFloat.mul Format.binary32.toCore
        (unpack Format.binary32.toCore (m.toUInt64.toFloat32).toBits.toBitVec)
        (unpack Format.binary32.toCore (Float32.exactlyRepresentablePowersOfTen[e]'hlt).toBits.toBitVec)) = _
      rw [hA, hB]; exact this
    · show pack Format.binary32.toCore (UnpackedFloat.div Format.binary32.toCore
        (unpack Format.binary32.toCore (m.toUInt64.toFloat32).toBits.toBitVec)
        (unpack Format.binary32.toCore (Float32.exactlyRepresentablePowersOfTen[e]'hlt).toBits.toBitVec)) = _
      rw [hA, hB]; exact this
  · cases s
    · exact pack_ofScientific (f := Format.binary32) (by decide) m _
    · exact pack_ofScientific (f := Format.binary32) (by decide) m _

/-- Core's `Float32.ofNat` is the rounding of `n` at `binary32` in round to nearest even. -/
theorem float32_ofNat (n : Nat) :
    (Float32.ofNat n).toBits.toBitVec = (roundBits Format.binary32 .nearestEven (n : Rat)).1 := by
  rw [← ofDecimal_zero_fst]
  exact float32_ofScientific n false 0

/-- Core's `Float32.ofNat` is the generic `Spec.ofInt` under a policy without output flushing. -/
theorem float32_ofNat_spec {P : Policy} (hP : P.flushOutput Format.binary32 = none) (n : Nat) :
    (Float32.ofNat n).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n).1 := by
  rw [float32_ofNat, spec_ofInt_nat hP]

/-- Core's `Float32.ofInt` is the generic `Spec.ofInt` under a policy without output flushing. -/
theorem float32_ofInt {P : Policy} (hP : P.flushOutput Format.binary32 = none) (n : Int) :
    (Float32.ofInt n).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n).1 := by
  cases n with
  | ofNat n => exact float32_ofNat_spec hP n
  | negSucc n =>
    rw [spec_ofInt_negSucc hP, ← float32_ofNat]
    rfl

end Core
end IEEEFloat
