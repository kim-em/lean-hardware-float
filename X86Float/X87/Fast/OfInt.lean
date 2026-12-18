/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Round

open IEEEFloat

@[expose] public section

/-!
# Fast x87 integer conversions: `fild` and `ofInt`

Every integer of magnitude below `2^64` is a normal x87 value, converted
exactly: the magnitude is shifted to put its leading one at bit 63, and the
biased exponent is `⌊log₂ |n|⌋ + 16383` (`roundBitsP_exact`).  A magnitude
in `[2^64, 2^128)` (the 128-bit conversions) is an exact `U128` input of the
rounding `rndX` (`rndX_correct`).  A larger magnitude, which only
`X87.ofInt` and a `fild` wider than 128 bits can give, takes the reference.
Each conversion is proved equal to its reference on every input.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-! ## From integers -/

/-- The x87 encoding of `(-1)^neg · mag`, exact. -/
@[inline] def ofMag (neg : Bool) (mag : UInt64) : Ext :=
  if mag == 0 then (⟨0, 0⟩ : Ext) else ofSigExp neg mag 0

/-- A natural number below `2^128` as a `U128`. -/
@[inline] def u128Of (N : Nat) : U128 := ⟨(N / 2 ^ 64).toUInt64, (N % 2 ^ 64).toUInt64⟩

theorem u128Of_toNat (N : Nat) (h : N < 2 ^ 128) : (u128Of N).toNat = N := by
  unfold u128Of U128.toNat
  have h1 : N / 2 ^ 64 < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by lia)
  have h2 : N % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have := Nat.div_add_mod N (2 ^ 64)
  rw [Nat.mul_comm] at this
  lia

/-- Integer to x87 for a magnitude in `[2^64, 2^128)`: the exact magnitude,
rounded by `rndX` (which is never `none` for a nonzero input). -/
@[noinline] def ofIntBig (rm : RoundingMode) (n : Int) : Ext × Status :=
  match rndX rm (decide (n < 0)) (u128Of n.natAbs) 0 with
  | some r => r
  | none => ((⟨0, 0⟩ : Ext), {})

open RatPow in
theorem ofIntBig_eq_ref (rm : RoundingMode) (n : Int) (h0 : n ≠ 0) (h : n.natAbs < 2 ^ 128) :
    ofIntBig rm n = Ext.lift (Ref.ofInt rm n) := by
  have hc := u128Of_toNat n.natAbs h
  have hpos : 0 < (u128Of n.natAbs).toNat := by rw [hc]; lia
  obtain ⟨⟨F, st⟩, hr⟩ : ∃ r, rndX rm (decide (n < 0)) (u128Of n.natAbs) 0 = some r := by
    unfold rndX
    split
    · exact ⟨_, rfl⟩
    · rw [ite_eq_right (by rw [U128.isZero_eq]; simp; lia)]
      exact ⟨_, rfl⟩
  have hcor := rndX_correct rm (decide (n < 0)) (u128Of n.natAbs) 0 n.natAbs 1 0 Nat.one_pos
    (by rw [hc]; unfold rtoAt; rw [scale_eq]; simp [rto_eq, Nat.mod_one])
    (Or.inr (by rw [scale_eq]; simp [Nat.mod_one])) F st hr
  unfold ofIntBig Ref.ofInt IEEEFloat.Ref.ofInt finiteIntP
  rw [hr, ite_eq_right h0]
  simp only
  rw [hcor]
  have hq : Value.signRat (decide (n < 0)) * ((n.natAbs : Rat) / ((1 : Nat) : Rat)) * 2 ^ (0 : Int) =
      (n : Rat) := by
    rw [Rat.div_def, show ((1 : Nat) : Rat)⁻¹ = 1 by decide +kernel, Rat.mul_one,
      show (2 : Rat) ^ (0 : Int) = 1 by decide +kernel, Rat.mul_one]
    unfold Value.signRat
    have hn' : ((n.natAbs : Nat) : Rat) = ((n.natAbs : Int) : Rat) := (Rat.intCast_natCast _).symm
    rw [hn']
    by_cases hn : n < 0
    · simp only [hn, decide_true, ite_true]
      rw [Int.ofNat_natAbs_of_nonpos (by lia), Rat.intCast_neg, Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
    · simp only [hn, decide_false]
      rw [Int.natAbs_of_nonneg (by lia), show (if false = true then (-1 : Rat) else 1) = 1 from rfl,
        Rat.one_mul]
  rw [hq]
  rfl

/-- Integer to x87 in mode `rm` for a magnitude below `2^128`: exact,
raising nothing, below `2^64`, and `ofIntBig` above. -/
@[inline] def ofIntW (rm : RoundingMode) (n : Int) : Ext × Status :=
  if n.natAbs < 2 ^ 64 then (ofMag (decide (n < 0)) n.natAbs.toUInt64, {})
  else ofIntBig rm n

/-- Integer to x87 for a magnitude below `2^64` (exact, raising nothing). -/
@[inline] def ofIntS (n : Int) : Ext × Status := (ofMag (decide (n < 0)) n.natAbs.toUInt64, {})

theorem ofIntS_eq (rm : RoundingMode) (n : Int) (h : n.natAbs < 2 ^ 64) : ofIntS n = ofIntW rm n := by
  unfold ofIntS ofIntW; rw [ite_eq_left h]

theorem ofIntW_eq_ref (rm : RoundingMode) (n : Int) (hn : n.natAbs < 2 ^ 128) :
    ofIntW rm n = Ext.lift (Ref.ofInt rm n) := by
  unfold ofIntW
  split
  · rename_i h
    unfold Ref.ofInt IEEEFloat.Ref.ofInt finiteIntP
    by_cases h0 : n = 0
    · subst h0
      simp only [ite_true]
      have : ofMag (decide ((0 : Int) < 0)) (Int.natAbs 0).toUInt64 = (⟨0, 0⟩ : Ext) := rfl
      rw [this, show (⟨0, 0⟩ : Ext) = (⟨0, if false then 0x8000 else 0⟩ : Ext) from rfl, zero_eq]
      rfl
    · rw [ite_eq_right h0]
      have hm := toNat_toUInt64_of_lt h
      have hpos : 0 < n.natAbs.toUInt64.toNat := by rw [hm]; lia
      have hL : Nat.log2 n.natAbs.toUInt64.toNat < 64 :=
        (Nat.log2_lt (by lia)).2 n.natAbs.toUInt64.toNat_lt
      have hr := roundBitsP_exact x87Policy rfl rfl rfl rm (decide (n < 0)) _ 0 hpos
        (by lia) (by lia) (by lia)
      rw [hm] at hr
      rw [hr]
      unfold ofMag
      rw [ite_eq_right (by rw [beq_zero]; simp; lia), ofSigExp_eq _ _ _ hpos (by lia) (by lia), hm]
      rfl
  · rename_i h1
    exact ofIntBig_eq_ref rm n (by rintro rfl; simp at h1) hn

/-- Integer to x87 in mode `rm`: `ofIntW` for a magnitude below `2^128`, the
reference otherwise. -/
@[inline] def ofInt (rm : RoundingMode) (n : Int) : Ext × Status :=
  if n.natAbs < 2 ^ 128 then ofIntW rm n else Ext.lift (Ref.ofInt rm n)

theorem ofInt_eq_ref (rm : RoundingMode) (n : Int) : ofInt rm n = Ext.lift (Ref.ofInt rm n) := by
  unfold ofInt
  split
  · rename_i h; exact ofIntW_eq_ref rm n h
  · rfl

theorem natAbs_toInt_lt {w : Nat} (h : w ≤ 128) (n : BitVec w) : n.toInt.natAbs < 2 ^ 128 := by
  have h1 := @BitVec.le_two_mul_toInt w n
  have h2 := @BitVec.two_mul_toInt_lt w n
  have h3 : (2 : Int) ^ w ≤ 2 ^ 128 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    exact_mod_cast this
  have : (n.toInt.natAbs : Int) < 2 ^ 128 := by
    rcases Int.natAbs_eq n.toInt with e | e <;> lia
  exact_mod_cast this

theorem natAbs_int64_lt (n : Int64) : n.toInt.natAbs < 2 ^ 64 := by
  have h1 := Int64.le_toInt n
  have h2 := Int64.toInt_lt n
  have : (n.toInt.natAbs : Int) < 2 ^ 64 := by
    rcases Int.natAbs_eq n.toInt with e | e <;> lia
  exact_mod_cast this

theorem natAbs_toInt_lt64 {w : Nat} (h : w ≤ 64) (n : BitVec w) : n.toInt.natAbs < 2 ^ 64 := by
  have h1 := @BitVec.le_two_mul_toInt w n
  have h2 := @BitVec.two_mul_toInt_lt w n
  have h3 : (2 : Int) ^ w ≤ 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    exact_mod_cast this
  have : (n.toInt.natAbs : Int) < 2 ^ 64 := by
    rcases Int.natAbs_eq n.toInt with e | e <;> lia
  exact_mod_cast this

/-- `fild` (exact).  At 64 bits the operand is read as an `Int64`, which
avoids the `2^64` of `BitVec.toInt`; up to 64 bits it is `ofIntS`, up to
128 bits `ofIntW`. -/
@[inline] def fild (w : Nat) (n : BitVec w) : Ext × Status :=
  if h : w = 64 then ofIntS (Int64.ofBitVec (h ▸ n)).toInt
  else if w ≤ 64 then ofIntS n.toInt
  else if w ≤ 128 then ofIntW .nearestEven n.toInt
  else ofInt .nearestEven n.toInt

theorem fild_eq_ref (w : Nat) (n : BitVec w) : fild w n = Ext.lift (Ref.fild w n) := by
  unfold fild Ref.fild
  split
  · rename_i h
    subst h
    have hn := natAbs_int64_lt (Int64.ofBitVec n)
    rw [ofIntS_eq .nearestEven _ hn, ofIntW_eq_ref _ _ (Nat.lt_trans hn (by decide)),
      Int64.toInt_ofBitVec]
  · split
    · rename_i h
      have hn := natAbs_toInt_lt64 h n
      rw [ofIntS_eq .nearestEven _ hn, ofIntW_eq_ref _ _ (Nat.lt_trans hn (by decide))]
    · split
      · rename_i h; rw [ofIntW_eq_ref _ _ (natAbs_toInt_lt h n)]
      · rw [ofInt_eq_ref]

@[inline] def ofInt64 (n : Int64) : Ext := (ofIntS n.toInt).1
@[inline] def ofUInt64 (n : UInt64) : Ext := ofMag false n
@[inline] def ofInt128With (rm : RoundingMode) (n : BitVec 128) : Ext × Status := ofIntW rm n.toInt
@[inline] def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : Ext × Status := ofIntW rm n.toNat

theorem ofInt64_eq_ref (n : Int64) : ofInt64 n = Ext.ofBits (Ref.ofInt64 n) := by
  have hn := natAbs_int64_lt n
  unfold ofInt64 Ref.ofInt64
  rw [ofIntS_eq .nearestEven _ hn, ofIntW_eq_ref _ _ (Nat.lt_trans hn (by decide))]
  rfl
theorem ofUInt64_eq_ref (n : UInt64) : ofUInt64 n = Ext.ofBits (Ref.ofUInt64 n) := by
  unfold Ref.ofUInt64
  rw [← Ext.lift_fst, ← ofIntW_eq_ref _ _ (by simpa using Nat.lt_trans n.toNat_lt (by decide))]
  unfold ofIntW ofUInt64
  rw [ite_eq_left (by simpa using n.toNat_lt)]
  simp only [Int.natAbs_natCast, show decide ((n.toNat : Int) < 0) = false by simp]
  congr
  simp [Nat.toUInt64]
theorem ofInt128With_eq_ref (rm : RoundingMode) (n : BitVec 128) : ofInt128With rm n = Ext.lift (Ref.ofInt128With rm n) :=
  ofIntW_eq_ref rm _ (natAbs_toInt_lt (Nat.le_refl _) n)
theorem ofUInt128With_eq_ref (rm : RoundingMode) (n : BitVec 128) : ofUInt128With rm n = Ext.lift (Ref.ofUInt128With rm n) :=
  ofIntW_eq_ref rm _ (by simpa using n.isLt)

end Fast
end X87
end X86Float
