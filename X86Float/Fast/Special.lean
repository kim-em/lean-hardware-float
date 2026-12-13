/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Basic

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
-- END GENERATED ALIASES

/-!
# NaN operands and the default NaN in `UInt64`

`nan2U` / `nan1U` / `nan3U` compute `NaN.propagate` (the first NaN operand,
quieted; invalid iff some operand is signalling) on `UInt64` encodings, and
`defNaNU` is the default NaN.
-/

namespace X86Float
namespace Fast

/-- The quiet bit `2^(fb-1)`. -/
@[inline] def qbitU (C : Consts) : UInt64 := C.hidden >>> 1
@[inline] def isNaNU (C : Consts) (u : UInt64) : Bool := bexpU C u == C.maxBE && fracU C u != 0
@[inline] def isSNaNU (C : Consts) (u : UInt64) : Bool := isNaNU C u && fracU C u < qbitU C
@[inline] def quietU (C : Consts) (u : UInt64) : UInt64 := u ||| qbitU C
/-- The default NaN. -/
@[inline] def defNaNU (C : Consts) : UInt64 := C.signBit + C.infBits + qbitU C

@[inline] def nan1U (C : Consts) (ua : UInt64) : UInt64 × Flags :=
  (quietU C ua, { invalid := isSNaNU C ua })
@[inline] def nan2U (C : Consts) (ua ub : UInt64) : UInt64 × Flags :=
  (if isNaNU C ua then quietU C ua else quietU C ub, { invalid := isSNaNU C ua || isSNaNU C ub })
@[inline] def nan3U (C : Consts) (ua ub uc : UInt64) : UInt64 × Flags :=
  (if isNaNU C ua then quietU C ua else if isNaNU C ub then quietU C ub else quietU C uc,
    { invalid := isSNaNU C ua || isSNaNU C ub || isSNaNU C uc })

section
variable {f : Format}

theorem qbitU_toNat (hf : Good f) : (qbitU (Consts.of f)).toNat = Value.quietBit f := by
  unfold qbitU Value.quietBit
  rw [UInt64.toNat_shiftRight, hidden_toNat hf]
  simp only [UInt64.toNat_one, Nat.one_mod, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have : f.fracBits = (f.fracBits - 1) + 1 := by have := hf.p3; unfold Format.fracBits; omega
  conv => lhs; rw [this, Nat.pow_succ]
  simp

theorem isNaNU_eq (hf : Good f) (a : Bits f) : isNaNU (Consts.of f) a.toNat.toUInt64 = a.isNaN := by
  unfold isNaNU
  rw [beq_toNat, bne_zero, bexpU_toNat hf, fracU_toNat hf, maxBE_toNat hf]
  cases h : a.isNaN
  · have := mt (Bits.isNaN_iff a).2 (by simp [h])
    simp only [Format.maxBExp] at this
    by_cases h1 : a.bexp = 2 ^ f.e - 1 <;> simp_all
  · have := (Bits.isNaN_iff a).1 h
    simp only [Format.maxBExp] at this
    simp [this.1, this.2]

theorem isSNaNU_eq (hf : Good f) (a : Bits f) : isSNaNU (Consts.of f) a.toNat.toUInt64 = a.isSNaN := by
  unfold isSNaNU
  rw [isNaNU_eq hf]
  have hq := qbitU_toNat hf (f := f)
  have hl := Bits.frac_lt a
  have h2 : 2 ^ f.fracBits = 2 * Value.quietBit f := by
    unfold Value.quietBit; rw [← Nat.pow_succ']; congr 1; have := hf.p3; unfold Format.fracBits; omega
  have hqp : 0 < Value.quietBit f := Nat.two_pow_pos _
  cases h : a.isSNaN
  · have hs := mt (Bits.isSNaN_iff a).2 (by simp [h])
    cases hn : a.isNaN
    · rfl
    · have := (Bits.isNaN_iff a).1 hn
      simp only [Bool.true_and, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, fracU_toNat hf, hq]
      intro hlt
      apply hs
      refine ⟨this.1, this.2, ?_⟩
      rw [Nat.div_eq_of_lt hlt]
  · have := (Bits.isSNaN_iff a).1 h
    have hn : a.isNaN = true := (Bits.isNaN_iff a).2 ⟨this.1, this.2.1⟩
    simp only [hn, Bool.true_and, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, fracU_toNat hf, hq]
    have h3 := this.2.2
    false_or_by_contra; rename_i hge
    have : a.frac / Value.quietBit f = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    omega

theorem quietU_eq (hf : Good f) (a : Bits f) :
    BitVec.ofNat f.width (quietU (Consts.of f) a.toNat.toUInt64).toNat = NaN.quiet a := by
  unfold quietU NaN.quiet Bits.quiet Bits.quietMask
  apply BitVec.eq_of_toNat_eq
  have hq : Value.quietBit f < 2 ^ f.width := by
    unfold Value.quietBit Format.width
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,
    UInt64.toNat_or, toU_toNat hf, qbitU_toNat hf]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt hq)

theorem defNaNU_eq (hf : Good f) :
    BitVec.ofNat f.width (defNaNU (Consts.of f)).toNat = NaN.default f := by
  unfold defNaNU NaN.default Bits.defaultNaN Value.defaultNaN
  simp only [encode, ofFields_eq]
  have hq := qbitU_toNat hf (f := f)
  have hi := infBits_lt hf
  have h2 := hf.two_pow_e_fb
  have hql : Value.quietBit f < 2 ^ f.fracBits := by
    unfold Value.quietBit; exact Nat.pow_lt_pow_right (by decide) (by have := hf.p3; unfold Format.fracBits; omega)
  congr 1
  rw [add_toNat_of_lt, add_toNat_of_lt, signBit_toNat hf, infBits_toNat hf, hq]
  · simp [Format.maxBExp]
  · rw [signBit_toNat hf, infBits_toNat hf]; omega
  · rw [add_toNat_of_lt, signBit_toNat hf, infBits_toNat hf, hq]
    · have : (2 ^ f.e - 1) * 2 ^ f.fracBits + Value.quietBit f < 2 ^ (f.e + f.fracBits) := by
        rw [Nat.pow_add, Nat.sub_mul, Nat.one_mul]
        have : 2 ^ f.fracBits ≤ 2 ^ f.e * 2 ^ f.fracBits :=
          Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
        omega
      omega
    · rw [signBit_toNat hf, infBits_toNat hf]; omega

theorem invalid_eq (hf : Good f) :
    (BitVec.ofNat f.width (defNaNU (Consts.of f)).toNat, ({ invalid := true } : Flags)) = NaN.invalid f := by
  rw [defNaNU_eq hf]; rfl

theorem propagate1_some (hf : Good f) (a : Bits f) (h : a.isNaN = true) :
    NaN.propagate [a] = some ((BitVec.ofNat f.width (nan1U (Consts.of f) a.toNat.toUInt64).1.toNat,
      (nan1U (Consts.of f) a.toNat.toUInt64).2)) := by
  simp [NaN.propagate, List.find?, h, nan1U, quietU_eq hf, isSNaNU_eq hf]

theorem propagate2_some (hf : Good f) (a b : Bits f) (h : (a.isNaN || b.isNaN) = true) :
    NaN.propagate [a, b] = some ((BitVec.ofNat f.width (nan2U (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (nan2U (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64).2)) := by
  unfold nan2U
  rw [isNaNU_eq hf, isSNaNU_eq hf, isSNaNU_eq hf]
  cases ha : a.isNaN
  · have hb : b.isNaN = true := by simpa [ha] using h
    simp [NaN.propagate, List.find?, ha, hb, quietU_eq hf]
  · simp [NaN.propagate, List.find?, ha, quietU_eq hf]

theorem propagate3_some (hf : Good f) (a b c : Bits f)
    (h : (a.isNaN || b.isNaN || c.isNaN) = true) :
    NaN.propagate [a, b, c] = some ((BitVec.ofNat f.width
      (nan3U (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 c.toNat.toUInt64).1.toNat,
      (nan3U (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 c.toNat.toUInt64).2)) := by
  unfold nan3U
  rw [isNaNU_eq hf, isNaNU_eq hf, isSNaNU_eq hf, isSNaNU_eq hf, isSNaNU_eq hf]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · have hc : c.isNaN = true := by simpa [ha, hb] using h
      simp [NaN.propagate, List.find?, ha, hb, hc, quietU_eq hf, Bool.or_assoc]
    · simp [NaN.propagate, List.find?, ha, hb, quietU_eq hf, Bool.or_assoc]
  · simp [NaN.propagate, List.find?, ha, quietU_eq hf, Bool.or_assoc]

end

end Fast
end X86Float
