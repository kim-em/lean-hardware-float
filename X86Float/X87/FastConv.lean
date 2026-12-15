/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.FastBasic
public import IEEEFloat.Fast.Conv

open IEEEFloat

@[expose] public section

/-!
# Fast x87 loads: `fld m32fp`, `fld m64fp`, `fild` and the integer conversions

Every finite binary32 and binary64 value and every integer of magnitude
below `2^64` is a normal x87 value, so these conversions are exact: the
significand is shifted to put its leading one at bit 63 (one leading-zero
count, `log2U`), and the biased exponent is `⌊log₂ |x|⌋ + 16383`
(`roundBitsP_exact`).  The loads take the fast path for finite sources
(the denormal-operand flag for a subnormal one) and the reference for
infinities and NaNs; the integer conversions take it for magnitudes below
`2^64` and the reference otherwise.  Each is proved equal to its reference
on every input.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-! ## Exact rounding into the x87 format -/

/-- The x87 encoding of a canonical value from its fields. -/
theorem ofCanon_ofFields_toNat (s : Bool) (be m : Nat) (hbe : be < 2 ^ 15) (hm : m < 2 ^ 63) :
    (ofCanon (Bits.ofFields s be m : Bits fmt)).toNat =
      ((if s then 2 ^ 15 else 0) + be) * 2 ^ 64 + (if be = 0 then 0 else 2 ^ 63) + m := by
  unfold ofCanon XBits.ofCanon XBits.impliedJ
  rw [Explicit.toNat_insertJ, Bits.bexp_ofFields hbe hm, Bits.toNat_ofFields hbe hm, fracBits_eq]
  show (((if s then 2 ^ (15 + 63) else 0) + be * 2 ^ 63 + m) / 2 ^ 63 * (2 * 2 ^ 63) + _ +
    ((if s then 2 ^ (15 + 63) else 0) + be * 2 ^ 63 + m) % 2 ^ 63) = _
  have e1 : ((if s then 2 ^ (15 + 63) else 0) + be * 2 ^ 63 + m) =
      m + ((if s then 2 ^ 15 else 0) + be) * 2 ^ 63 := by
    cases s <;> simp <;> lia
  rw [e1, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hm, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  by_cases h : be = 0 <;> simp [h] <;> lia

/-- An exactly representable value: rounding `(-1)^neg · c · 2^j`, with
`0 < c < 2^64` and `⌊log₂⌋` in the normal range, gives the normal with
significand `c` shifted to 64 bits and no flags, under any policy that rounds
like x86 (tininess after rounding, no exact-tiny underflow, no output
flushing). -/
theorem roundBitsP_exact (P : Policy) (hfl : P.flushOutput fmt = none)
    (ht : P.tininess = .afterRounding) (he : P.exactTinyUnderflow = false)
    (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) (hc : 0 < c) (hc64 : c < 2 ^ 64)
    (hlo : -16382 ≤ (Nat.log2 c : Int) + j) (hhi : (Nat.log2 c : Int) + j ≤ 16383) :
    roundBitsP P fmt rm neg c 1 j =
      (Bits.ofFields neg ((Nat.log2 c : Int) + j + 16383).toNat (c * 2 ^ (63 - Nat.log2 c) - 2 ^ 63),
        {}) := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hc)
  have hL2 := @Nat.lt_log2_self c
  have hL63 : Nat.log2 c < 64 := (Nat.log2_lt (Nat.ne_of_gt hc)).2 hc64
  obtain ⟨L, hL⟩ : ∃ L, Nat.log2 c = L := ⟨_, rfl⟩
  rw [hL] at hL1 hL2 hL63 hlo hhi ⊢
  have hN1 : 2 ^ 63 ≤ c * 2 ^ (63 - L) := by
    have := Nat.mul_le_mul_right (2 ^ (63 - L)) hL1
    rw [← Nat.pow_add, show L + (63 - L) = 63 by lia] at this; exact this
  have hN2 : c * 2 ^ (63 - L) < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos (63 - L))
    rw [← Nat.pow_add, show L + 1 + (63 - L) = 64 by lia] at this; exact this
  unfold roundBitsP roundP tinyP
  rw [hfl, ht, he]
  simp only [roundT, Bool.false_and, Bool.cond_false]
  unfold Ref.round
  have hc0 : c ≠ 0 := Nat.ne_of_gt hc
  have hE : log2 c 1 j = (L : Int) + j := by rw [log2_c c j hc, hL]
  have hQ : fmt.quantumExp ((L : Int) + j) = (L : Int) + j - 63 := by
    unfold Format.quantumExp; rw [Int.max_eq_left (by show (-16382 : Int) ≤ _; lia)]; rfl
  have hs : scale c 1 (j - ((L : Int) + j - 63)) = (c * 2 ^ (63 - L), 1) := by
    unfold scale
    rw [ite_eq_left (by lia), show (j - ((L : Int) + j - 63)).toNat = 63 - L by lia]
  simp only [hc0, ite_false, hE, hQ, hs, roundDiv_one]
  have hne : c * 2 ^ (63 - L) ≠ 2 ^ fmt.p := by show _ ≠ 2 ^ 64; lia
  have hov : ¬ fmt.maxQuantumExp < (L : Int) + j - 63 := by
    show ¬ ((16383 : Nat) : Int) - (63 : Nat) < _; lia
  have hsub : ¬ c * 2 ^ (63 - L) < 2 ^ fmt.fracBits := by rw [fracBits_eq]; lia
  simp only [hne, ite_false, hov, Bool.false_and, hsub]
  rw [encode_eq_encodeFields, fracBits_eq]
  show (Bits.ofFields neg _ _, _) = _
  congr 2
  · show ((L : Int) + j - 63 - (((1 : Int) - ((16383 : Nat) : Int)) - ((63 : Nat) : Int)) + 1).toNat = _
    lia

/-! ## The normal encoding of `(-1)^neg · s · 2^q` -/

/-- The x87 encoding of `(-1)^neg · s · 2^q` (`s ≠ 0`, `⌊log₂⌋` in the
normal range): the leading one of `s` moved to bit 63. -/
@[inline] def ofSigExp (neg : Bool) (s : UInt64) (q : Int) : F80 :=
  let L := log2U s
  mk ((if neg then 0x8000 else 0) + (((L.toNat : Nat) : Int) + q + 16383).toNat.toUInt16)
    (s <<< (63 - L))

theorem sgn_toNat16 (neg : Bool) :
    (if neg then (0x8000 : UInt16) else 0).toNat = if neg then 2 ^ 15 else 0 := by
  cases neg <;> rfl

/-- The shifted significand. -/
theorem shl_norm (mag : UInt64) (h0 : 0 < mag.toNat) :
    (mag <<< (63 - log2U mag)).toNat = mag.toNat * 2 ^ (63 - Nat.log2 mag.toNat) ∧
      2 ^ 63 ≤ mag.toNat * 2 ^ (63 - Nat.log2 mag.toNat) ∧
      mag.toNat * 2 ^ (63 - Nat.log2 mag.toNat) < 2 ^ 64 := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have hL2 := @Nat.lt_log2_self mag.toNat
  have hL63 : Nat.log2 mag.toNat < 64 := (Nat.log2_lt (Nat.ne_of_gt h0)).2 mag.toNat_lt
  have hN1 : 2 ^ 63 ≤ mag.toNat * 2 ^ (63 - Nat.log2 mag.toNat) := by
    have := Nat.mul_le_mul_right (2 ^ (63 - Nat.log2 mag.toNat)) hL1
    rw [← Nat.pow_add, show Nat.log2 mag.toNat + (63 - Nat.log2 mag.toNat) = 63 by lia] at this
    exact this
  have hN2 : mag.toNat * 2 ^ (63 - Nat.log2 mag.toNat) < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos (63 - Nat.log2 mag.toNat))
    rw [← Nat.pow_add, show Nat.log2 mag.toNat + 1 + (63 - Nat.log2 mag.toNat) = 64 by lia] at this
    exact this
  have hs : (63 - log2U mag) = (63 - Nat.log2 mag.toNat).toUInt64 := by
    apply UInt64.toNat_inj.1
    rw [sub_toNat_of_le _ _ (by rw [toNat_log2U]; simp; lia), toNat_log2U,
      toNat_toUInt64_of_lt (by lia)]; rfl
  refine ⟨?_, hN1, hN2⟩
  rw [hs, shl_toNat _ _ (by lia) hN2]

/-- The upper word of a normal result. -/
theorem hi_toNat (neg : Bool) (E : Int) (hhi : E ≤ 16383) :
    ((if neg then (0x8000 : UInt16) else 0) + (E + 16383).toNat.toUInt16).toNat =
      (if neg then 2 ^ 15 else 0) + (E + 16383).toNat := by
  have h1 : ((E + 16383).toNat.toUInt16).toNat = (E + 16383).toNat := by
    simp only [Nat.toUInt16]; exact Nat.mod_eq_of_lt (by lia)
  rw [UInt16.toNat_add, sgn_toNat16, h1]
  apply Nat.mod_eq_of_lt
  cases neg <;> simp <;> lia

theorem ofSigExp_eq (neg : Bool) (s : UInt64) (q : Int) (h0 : 0 < s.toNat)
    (hlo : -16382 ≤ (Nat.log2 s.toNat : Int) + q) (hhi : (Nat.log2 s.toNat : Int) + q ≤ 16383) :
    ofSigExp neg s q = ofCanon (Bits.ofFields neg ((Nat.log2 s.toNat : Int) + q + 16383).toNat
      (s.toNat * 2 ^ (63 - Nat.log2 s.toNat) - 2 ^ 63)) := by
  obtain ⟨e1, e2, e3⟩ := shl_norm s h0
  apply BitVec.eq_of_toNat_eq
  rw [ofCanon_ofFields_toNat _ _ _ (by lia) (by lia)]
  unfold ofSigExp
  rw [mk_toNat, e1, toNat_log2U, hi_toNat neg _ hhi]
  rw [ite_eq_right (show ¬ (((Nat.log2 s.toNat : Int) + q + 16383).toNat = 0) by lia)]
  lia

theorem zero_eq (neg : Bool) :
    mk (if neg then 0x8000 else 0) 0 = ofCanon (encode (Value.zero neg : Value fmt)) := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_eq_encodeFields]
  show _ = (ofCanon (Bits.ofFields neg 0 0 : Bits fmt)).toNat
  rw [ofCanon_ofFields_toNat _ _ _ (by decide) (by decide), mk_toNat, sgn_toNat16]
  simp

/-! ## `fld m32fp`, `fld m64fp` -/

/-- `fld` of a finite encoding `ua` of the source format (constants `Cs`). -/
@[inline] def fldFin (Cs : Consts) (ua : UInt64) : F80 × Status :=
  let be := bexpU Cs ua
  let s := sigU Cs be (fracU Cs ua)
  let neg := signU Cs ua
  if s == 0 then (mk (if neg then 0x8000 else 0) 0, {})
  else (ofSigExp neg s (qexpU Cs be), { flags := { denormal := be == 0 } })

theorem empty_or (a : Flags) : ({} : Flags) ||| a = a := rfl

/-- The fast load of a finite source is the reference load. -/
theorem fldFin_eq {src : Format} (hs : Good src) (a : Bits src)
    (h : (bexpU (Consts.of src) a.toNat.toUInt64 != (Consts.of src).maxBE) = true) :
    fldFin (Consts.of src) a.toNat.toUInt64 = Ref.fldFrom src a := by
  rw [maxBE_eq hs] at h
  have hm : a.bexp ≠ src.maxBExp := by simpa using h
  have hda := decode_finite hm
  have hsig := sigU_toNat hs a a.sign
  have hq := qexpU_eq hs a a.sign
  have hsl := sigU_lt hs a
  unfold fldFin Ref.fldFrom IEEEFloat.Ref.convert
  rw [show x87Policy.convertHook .nearestEven src fmt a = none from rfl]
  simp only
  rw [unpack1_keep x87Policy _ a (Or.inl rfl)]
  simp only [hda, signU_eq hs]
  have hfb := hs.fb_le
  have hp := hs.p_eq
  by_cases h0 : (Value.finite a.sign a.bexp a.frac : Value src).sig = 0
  · have hz : (sigU (Consts.of src) (bexpU (Consts.of src) a.toNat.toUInt64)
        (fracU (Consts.of src) a.toNat.toUInt64) == 0) = true := by
      rw [beq_zero, hsig, h0]; rfl
    rw [ite_eq_left hz, ite_eq_left h0]
    have hb0 : a.bexp = 0 ∧ a.frac = 0 := by
      unfold Value.sig at h0; split at h0 <;> lia
    simp only [hb0]
    rw [zero_eq]
    rfl
  · have hz : (sigU (Consts.of src) (bexpU (Consts.of src) a.toNat.toUInt64)
        (fracU (Consts.of src) a.toNat.toUInt64) == 0) = false := by
      rw [beq_zero, hsig]; simpa using h0
    rw [ite_eq_right (by simp [hz]), ite_eq_right h0]
    have hpos : 0 < (Value.finite a.sign a.bexp a.frac : Value src).sig := Nat.pos_of_ne_zero h0
    rw [← hsig] at hpos h0
    rw [← hsig, ← hq]
    generalize hS : sigU (Consts.of src) (bexpU (Consts.of src) a.toNat.toUInt64)
      (fracU (Consts.of src) a.toNat.toUInt64) = S at hpos hsl h0
    -- the exponent range of a finite source value
    have hbe := Bits.bexp_lt a
    have hmb : a.bexp < 2 ^ src.e - 1 := by unfold Format.maxBExp at hm; lia
    have hL : Nat.log2 S.toNat < src.p := (Nat.log2_lt (by lia)).2 hsl
    have hbias : 2 ^ src.e = 2 * (src.bias + 1) := by
      unfold Format.bias
      have : 1 ≤ 2 ^ (src.e - 1) := Nat.one_le_two_pow
      rw [Nat.sub_add_cancel this, ← Nat.pow_succ']; congr 1; have := hs.e2; lia
    have hb1024 : src.bias + 1 ≤ 1024 := by
      unfold Format.bias
      have : 2 ^ (src.e - 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by have := hs.e11; lia)
      have : 1 ≤ 2 ^ (src.e - 1) := Nat.one_le_two_pow
      lia
    have hqv : (Value.finite a.sign a.bexp a.frac : Value src).qexp =
        ((max a.bexp 1 : Nat) : Int) - src.bias - src.fracBits := rfl
    have hlo : -16382 ≤ (Nat.log2 S.toNat : Int) + qexpU (Consts.of src)
        (bexpU (Consts.of src) a.toNat.toUInt64) := by
      rw [hq, hqv]; lia
    have hhi : (Nat.log2 S.toNat : Int) + qexpU (Consts.of src)
        (bexpU (Consts.of src) a.toNat.toUInt64) ≤ 16383 := by
      rw [hq, hqv]
      have : max a.bexp 1 ≤ 2 ^ src.e - 2 := by
        have : 4 ≤ 2 ^ src.e := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs.e2)
        lia
      lia
    rw [roundBitsP_exact x87Policy rfl rfl rfl _ _ _ _ hpos (by lia) hlo hhi]
    simp only
    rw [ofSigExp_eq _ _ _ hpos hlo hhi]
    congr 2
    rw [empty_or]
    unfold Policy.denormalValue
    simp only [show x87Policy.denormalOperand = true from rfl, Bool.cond_true]
    rw [isSubnormal_finite_nz (by
      have : a.bexp ≠ 0 ∨ a.frac ≠ 0 := by
        rw [← hS, hsig] at h0; unfold Value.sig at h0; split at h0 <;> lia
      exact this), beq_zero, bexpU_toNat hs]

/-- `fld m32fp`: the fast path for finite sources, the reference otherwise. -/
@[inline] def fld32 (a : BitVec 32) : F80 × Status :=
  let ua := u64Of a.toNat
  if bexpU (Consts.of Format.binary32) ua != (Consts.of Format.binary32).maxBE then
    fldFin (Consts.of Format.binary32) ua
  else Ref.fld32 a

/-- `fld m64fp`: the fast path for finite sources, the reference otherwise. -/
@[inline] def fld64 (a : BitVec 64) : F80 × Status :=
  let ua := u64Of a.toNat
  if bexpU (Consts.of Format.binary64) ua != (Consts.of Format.binary64).maxBE then
    fldFin (Consts.of Format.binary64) ua
  else Ref.fld64 a

theorem fld32_eq (a : BitVec 32) : fld32 a = Ref.fld32 a := by
  unfold fld32
  rw [u64Of_eq]
  dsimp only
  split
  · exact fldFin_eq (src := Format.binary32) good_binary32 a (by assumption)
  · rfl

theorem fld64_eq (a : BitVec 64) : fld64 a = Ref.fld64 a := by
  unfold fld64
  rw [u64Of_eq]
  dsimp only
  split
  · exact fldFin_eq (src := Format.binary64) good_binary64 a (by assumption)
  · rfl

/-! ## From integers -/

/-- The x87 encoding of `(-1)^neg · mag`, exact. -/
@[inline] def ofMag (neg : Bool) (mag : UInt64) : F80 :=
  if mag == 0 then mk 0 0 else ofSigExp neg mag 0

/-- Integer to x87 in mode `rm`: exact, raising nothing, for magnitudes below
`2^64`; the reference otherwise. -/
@[inline] def ofInt (rm : RoundingMode) (n : Int) : F80 × Status :=
  if n.natAbs < 2 ^ 64 then (ofMag (decide (n < 0)) n.natAbs.toUInt64, {}) else Ref.ofInt rm n

theorem ofInt_eq (rm : RoundingMode) (n : Int) : ofInt rm n = Ref.ofInt rm n := by
  unfold ofInt
  split
  · rename_i h
    unfold Ref.ofInt IEEEFloat.Ref.ofInt finiteIntP
    by_cases h0 : n = 0
    · subst h0
      simp only [ite_true]
      have : ofMag (decide ((0 : Int) < 0)) (Int.natAbs 0).toUInt64 = mk 0 0 := rfl
      rw [this, show (mk 0 0 : F80) = mk (if false then 0x8000 else 0) 0 from rfl, zero_eq]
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
  · rfl

/-- `fild` (any width; exact).  At 64 bits the operand is read as an
`Int64`, which avoids the `2^64` of `BitVec.toInt`. -/
@[inline] def fild (w : Nat) (n : BitVec w) : F80 × Status :=
  if h : w = 64 then ofInt .nearestEven (Int64.ofBitVec (h ▸ n)).toInt
  else ofInt .nearestEven n.toInt

theorem fild_eq (w : Nat) (n : BitVec w) : fild w n = Ref.fild w n := by
  unfold fild Ref.fild
  split
  · rename_i h
    subst h
    rw [Int64.toInt_ofBitVec, ofInt_eq]
  · rw [ofInt_eq]

@[inline] def ofInt64 (n : Int64) : F80 := (ofInt .nearestEven n.toInt).1
@[inline] def ofUInt64 (n : UInt64) : F80 := ofMag false n
@[inline] def ofInt128 (rm : RoundingMode) (n : BitVec 128) : F80 × Status := ofInt rm n.toInt
@[inline] def ofUInt128 (rm : RoundingMode) (n : BitVec 128) : F80 × Status := ofInt rm n.toNat

theorem ofInt64_eq (n : Int64) : ofInt64 n = Ref.ofInt64 n := by
  unfold ofInt64 Ref.ofInt64; rw [ofInt_eq]
theorem ofUInt64_eq (n : UInt64) : ofUInt64 n = Ref.ofUInt64 n := by
  unfold Ref.ofUInt64
  rw [← ofInt_eq]
  unfold ofInt ofUInt64
  rw [ite_eq_left (by simpa using n.toNat_lt)]
  simp only [Int.natAbs_natCast, show decide ((n.toNat : Int) < 0) = false by simp]
  congr
  simp [Nat.toUInt64]
theorem ofInt128_eq (rm : RoundingMode) (n : BitVec 128) : ofInt128 rm n = Ref.ofInt128 rm n :=
  ofInt_eq rm _
theorem ofUInt128_eq (rm : RoundingMode) (n : BitVec 128) : ofUInt128 rm n = Ref.ofUInt128 rm n :=
  ofInt_eq rm _

end Fast
end X87
end X86Float
