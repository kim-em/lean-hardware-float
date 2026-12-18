/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Basic
public import IEEEFloat.Fast.Conv

open IEEEFloat

@[expose] public section

/-!
# Fast x87 loads: `fld m32fp` and `fld m64fp`

Every finite binary32 and binary64 value is a normal x87 value, so these
loads are exact: the significand is shifted to put its leading one at bit
63 (one leading-zero count, `log2U`), and the biased exponent is
`⌊log₂ |x|⌋ + 16383` (`roundBitsP_exact`).  The loads take the fast path
for finite sources (the denormal-operand flag for a subnormal one) and
`fldMax` for infinities and NaNs (the infinity, or `NaN.convert`).  Each is
proved equal to its reference on every input.  The integer conversions are
in `X87/Fast/OfInt.lean`.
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
@[inline] def ofSigExp (neg : Bool) (s : UInt64) (q : Int) : Ext :=
  let L := log2U s
  ⟨s <<< (63 - L), (if neg then 0x8000 else 0) + (((L.toNat : Nat) : Int) + q + 16383).toNat.toUInt16⟩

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
    ofSigExp neg s q = Ext.ofBits (ofCanon (Bits.ofFields neg ((Nat.log2 s.toNat : Int) + q + 16383).toNat
      (s.toNat * 2 ^ (63 - Nat.log2 s.toNat) - 2 ^ 63))) := by
  obtain ⟨e1, e2, e3⟩ := shl_norm s h0
  apply Ext.eq_ofBits_iff.2
  apply BitVec.eq_of_toNat_eq
  rw [ofCanon_ofFields_toNat _ _ _ (by lia) (by lia)]
  unfold ofSigExp
  rw [Ext.toNat_mk, e1, toNat_log2U, hi_toNat neg _ hhi]
  rw [ite_eq_right (show ¬ (((Nat.log2 s.toNat : Int) + q + 16383).toNat = 0) by lia)]
  lia

theorem zero_eq (neg : Bool) :
    (⟨0, if neg then 0x8000 else 0⟩ : Ext) = Ext.ofBits (ofCanon (encode (Value.zero neg : Value fmt))) := by
  apply Ext.eq_ofBits_iff.2
  apply BitVec.eq_of_toNat_eq
  rw [encode_eq_encodeFields]
  show _ = (ofCanon (Bits.ofFields neg 0 0 : Bits fmt)).toNat
  rw [ofCanon_ofFields_toNat _ _ _ (by decide) (by decide), Ext.toNat_mk, sgn_toNat16]
  simp

/-! ## `fld m32fp`, `fld m64fp` -/

/-- `fld` of a finite encoding `ua` of the source format (constants `Cs`). -/
@[inline] def fldFin (Cs : Consts) (ua : UInt64) : Ext × Status :=
  let be := bexpU Cs ua
  let s := sigU Cs be (fracU Cs ua)
  let neg := signU Cs ua
  if s == 0 then (⟨0, if neg then 0x8000 else 0⟩, {})
  else (ofSigExp neg s (qexpU Cs be), { flags := { denormal := be == 0 } })

/-- The fast load of a finite source is the reference load. -/
theorem fldFin_eq_ref {src : Format} (hs : Good src) (a : Bits src)
    (h : (bexpU (Consts.of src) a.toNat.toUInt64 != (Consts.of src).maxBE) = true) :
    fldFin (Consts.of src) a.toNat.toUInt64 = Ext.lift (Ref.fldFrom src a) := by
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
      simp only [Value.sig] at h0; split at h0 <;> lia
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
    rw [Flags.empty_or]
    unfold Policy.denormalValue
    simp only [show x87Policy.denormalOperand = true from rfl, Bool.cond_true]
    rw [isSubnormal_finite_nz (by
      have : a.bexp ≠ 0 ∨ a.frac ≠ 0 := by
        rw [← hS, hsig] at h0; simp only [Value.sig] at h0; split at h0 <;> lia
      exact this), beq_zero, bexpU_toNat hs]

/-- The load of an infinity or a NaN source (all-ones biased exponent): the
x87 infinity of its sign, or the NaN conversion of `NaN.convert`. -/
def fldMax (src : Format) (a : Bits src) : F80 × Status :=
  if a.frac = 0 then (ofCanon (encode (Value.inf a.sign)), {})
  else
    let r := NaN.convert src fmt a
    (ofCanon r.1, { flags := r.2 })

theorem Ref.fldFrom_max (src : Format) (a : Bits src) (h : a.bexp = src.maxBExp) :
    Ref.fldFrom src a = fldMax src a := by
  unfold Ref.fldFrom IEEEFloat.Ref.convert fldMax
  rw [show x87Policy.convertHook .nearestEven src fmt a = none from rfl]
  simp only
  rw [unpack1_keep x87Policy _ a (Or.inl rfl), decode_eq_decodeFields]
  unfold decodeFields
  rw [ite_eq_left h]
  by_cases h0 : a.frac = 0
  · simp only [h0, ite_true]
  · simp only [h0, ite_false]
    rfl

/-- `fld m32fp`: the fast path for finite sources, `fldMax` otherwise. -/
@[inline] def fld32 (a : F32) : Ext × Status :=
  let ua := F32.Fast.word a
  if bexpU (Consts.of Format.binary32) ua != (Consts.of Format.binary32).maxBE then
    fldFin (Consts.of Format.binary32) ua
  else Ext.lift (fldMax Format.binary32 a.toBits)

/-- `fld m64fp`: the fast path for finite sources, `fldMax` otherwise. -/
@[inline] def fld64 (a : F64) : Ext × Status :=
  let ua := F64.Fast.word a
  if bexpU (Consts.of Format.binary64) ua != (Consts.of Format.binary64).maxBE then
    fldFin (Consts.of Format.binary64) ua
  else Ext.lift (fldMax Format.binary64 a.toBits)

theorem fld32_eq_ref (a : F32) : fld32 a = Ext.lift (Ref.fld32 a.toBits) := by
  unfold fld32
  rw [← F32.Fast.word_eq]
  dsimp only
  split
  · exact fldFin_eq_ref (src := Format.binary32) good_binary32 a.toBits (by assumption)
  · rename_i h
    have h' : (Bits.bexp (f := Format.binary32) a.toBits != Format.binary32.maxBExp) = false :=
      (maxBE_eq (f := Format.binary32) good_binary32 a.toBits).symm.trans (Bool.eq_false_of_ne_true h)
    exact congrArg Ext.lift (Ref.fldFrom_max Format.binary32 (show Bits Format.binary32 from a.toBits)
      (by simpa using h')).symm

theorem fld64_eq_ref (a : F64) : fld64 a = Ext.lift (Ref.fld64 a.toBits) := by
  unfold fld64
  rw [← F64.Fast.word_eq]
  dsimp only
  split
  · exact fldFin_eq_ref (src := Format.binary64) good_binary64 a.toBits (by assumption)
  · rename_i h
    have h' : (Bits.bexp (f := Format.binary64) a.toBits != Format.binary64.maxBExp) = false :=
      (maxBE_eq (f := Format.binary64) good_binary64 a.toBits).symm.trans (Bool.eq_false_of_ne_true h)
    exact congrArg Ext.lift (Ref.fldFrom_max Format.binary64 (show Bits Format.binary64 from a.toBits)
      (by simpa using h')).symm

end Fast
end X87
end X86Float
