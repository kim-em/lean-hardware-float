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
# Fast x87 stores: `fst`/`fstp m32fp` and `m64fp`

A supported finite x87 operand is `(-1)^s · lo · 2^q` with a 64-bit
significand `lo` (`Fast/Basic.lean`).  Rounding it to binary32 or binary64 is the
core's fixed-width rounding `roundCore` after a round-to-odd halving when
`lo ≥ 2^63` (63 bits are at least `p + 2`, the compression theorem
`roundBitsP_of_rto`; `roundStore`), at any exponent.  The status bit `C1`
(inexact and rounded up in magnitude) compares the result with the exact
value in integers (`dyLt`, two dyadic numbers by their leading-bit
positions and one aligned comparison).  Unsupported encodings give the
default NaN with invalid; infinities and NaNs take the reference.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-! ## Rounding a 64-bit significand -/

/-- Round `(-1)^neg · c · 2^j` (`0 < c < 2^64`) to the format of `C`, with the
x86 rounding choices: directly below `2^63`, after halving to odd above. -/
@[inline] def roundStore (C : Consts) (rm : RoundingMode) (neg : Bool) (c : UInt64) (j : Int) :
    UInt64 × Flags :=
  if c < 0x8000000000000000 then roundCore C rm neg c j
  else roundCore C rm neg ((c >>> 1) ||| (c &&& 1)) (j + 1)

theorem roundStore_eq (P : Policy) (ht : P.tininess = .afterRounding)
    (he : P.exactTinyUnderflow = false) {f : Format} (hfl : P.flushOutput f = none) (hf : Good f)
    (rm : RoundingMode) (neg : Bool) (c : UInt64) (j : Int) (h0 : 0 < c.toNat) :
    (BitVec.ofNat f.width (roundStore (Consts.of f) rm neg c j).1.toNat,
      (roundStore (Consts.of f) rm neg c j).2) = roundBitsP P f rm neg c.toNat 1 j := by
  have hw : ∀ (c : UInt64) (j : Int), roundCore (Consts.of f) rm neg c j =
      roundCoreWith (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) rm neg c j := by
    intro c j; rw [ht, he, hfl]; rfl
  unfold roundStore
  split
  · rename_i hlt
    rw [UInt64.lt_iff_toNat_lt] at hlt
    rw [hw]
    exact roundCoreWith_eqP P f hf rm neg c j h0 (by simpa using hlt)
  · rename_i hge
    rw [UInt64.lt_iff_toNat_lt] at hge
    simp only [UInt64.toNat_ofNat] at hge
    have hc : ((c >>> 1) ||| (c &&& 1)).toNat = rto c.toNat 2 := by
      rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_and, Nat.shiftRight_eq_div_pow]
      simp only [UInt64.toNat_one]
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact lor_and_one _
    have hlt := c.toNat_lt
    have hc1 : 2 ^ 62 ≤ rto c.toNat 2 := by
      have := (rto_even c.toNat 2 (2 ^ 62) (by decide) (by decide)).1
      false_or_by_contra; rename_i h; have := this.2 (by lia); lia
    have hc2 : rto c.toNat 2 < 2 ^ 63 := by
      have := (rto_even c.toNat 2 (2 ^ 63) (by decide) (by decide)).1
      exact this.1 (by lia)
    rw [roundBitsP_of_rto P f rm neg c.toNat 1 (rto c.toNat 2) j (j + 1) Nat.one_pos
      (by have := hf.p3; lia) (by unfold rtoAt; rw [scale_eq]; simp [show j - (j + 1) = -1 by lia])
      (Or.inl (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by have := hf.p53; lia)) hc1))]
    rw [← hc, hw]
    exact roundCoreWith_eqP P f hf rm neg _ _ (by rw [hc]; lia) (by rw [hc]; exact hc2)

/-! ## Comparing two dyadic numbers -/

/-- `a · 2^ja < b · 2^jb`, for 64-bit `a` and `b`. -/
@[inline] def dyLt (a : UInt64) (ja : Int) (b : UInt64) (jb : Int) : Bool :=
  if b == 0 then false else if a == 0 then true else
  let ea : Int := ((log2U a).toNat : Int) + ja
  let eb : Int := ((log2U b).toNat : Int) + jb
  if ea < eb then true else if eb < ea then false
  else if jb ≤ ja then a <<< (ja - jb).toNat.toUInt64 < b
  else a < b <<< (jb - ja).toNat.toUInt64

open RatPow in
/-- `c · 2^j` against powers of two: `2^L ≤ c < 2^(L+1)`. -/
theorem dy_bounds (c : Nat) (j : Int) (hc : 0 < c) :
    (2 : Rat) ^ ((Nat.log2 c : Int) + j) ≤ (c : Rat) * 2 ^ j ∧
      (c : Rat) * 2 ^ j < 2 ^ ((Nat.log2 c : Int) + j + 1) := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hc)
  have hL2 := @Nat.lt_log2_self c
  have e1 : (2 : Rat) ^ ((Nat.log2 c : Int) + j) = ((2 ^ Nat.log2 c : Nat) : Rat) * 2 ^ j := by
    rw [two_zpow_add, two_zpow_natCast]
  have e2 : (2 : Rat) ^ ((Nat.log2 c : Int) + j + 1) = ((2 ^ (Nat.log2 c + 1) : Nat) : Rat) * 2 ^ j := by
    rw [show (Nat.log2 c : Int) + j + 1 = ((Nat.log2 c + 1 : Nat) : Int) + j by lia, two_zpow_add,
      two_zpow_natCast]
  rw [e1, e2, mul_zpow_lt_iff]
  have hj := two_zpow_pos j
  refine ⟨Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hL1) (Rat.le_of_lt hj), ?_⟩
  exact_mod_cast hL2

open RatPow in
theorem dyLt_eq (a : UInt64) (ja : Int) (b : UInt64) (jb : Int) :
    dyLt a ja b jb = decide ((a.toNat : Rat) * 2 ^ ja < (b.toNat : Rat) * 2 ^ jb) := by
  unfold dyLt
  have hpa := two_zpow_pos ja
  have hpb := two_zpow_pos jb
  by_cases hb : b.toNat = 0
  · have : (b == 0) = true := by rw [beq_zero, hb]; rfl
    rw [ite_eq_left this, hb]
    have : (0 : Rat) ≤ (a.toNat : Rat) * 2 ^ ja :=
      Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt hpa)
    rw [show ((0 : Nat) : Rat) = 0 by simp, Rat.zero_mul]
    exact (decide_eq_false (by grind)).symm
  have hb' : (b == 0) = false := by rw [beq_zero]; simpa using hb
  rw [ite_eq_right (by simp [hb'])]
  have hbpos : (0 : Rat) < (b.toNat : Rat) * 2 ^ jb :=
    Rat.mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hb) hpb
  by_cases ha : a.toNat = 0
  · have : (a == 0) = true := by rw [beq_zero, ha]; rfl
    rw [ite_eq_left this, ha]
    rw [show ((0 : Nat) : Rat) = 0 by simp, Rat.zero_mul]
    exact (decide_eq_true hbpos).symm
  have ha' : (a == 0) = false := by rw [beq_zero]; simpa using ha
  rw [ite_eq_right (by simp [ha'])]
  simp only [toNat_log2U]
  obtain ⟨a1, a2⟩ := dy_bounds a.toNat ja (Nat.pos_of_ne_zero ha)
  obtain ⟨b1, b2⟩ := dy_bounds b.toNat jb (Nat.pos_of_ne_zero hb)
  have hLa := (Nat.log2_lt (by lia)).2 a.toNat_lt
  have hLb := (Nat.log2_lt (by lia)).2 b.toNat_lt
  have hLa1 := Nat.log2_self_le (n := a.toNat) (by lia)
  have hLb1 := Nat.log2_self_le (n := b.toNat) (by lia)
  have hLa2 := @Nat.lt_log2_self a.toNat
  have hLb2 := @Nat.lt_log2_self b.toNat
  split
  · rename_i h
    have := two_zpow_le (show (Nat.log2 a.toNat : Int) + ja + 1 ≤ (Nat.log2 b.toNat : Int) + jb by lia)
    exact (decide_eq_true (by grind)).symm
  split
  · rename_i h1 h
    have := two_zpow_le (show (Nat.log2 b.toNat : Int) + jb + 1 ≤ (Nat.log2 a.toNat : Int) + ja by lia)
    exact (decide_eq_false (by grind)).symm
  rename_i h1 h2
  split
  · rename_i h3
    have hd : ((ja - jb).toNat : Int) = ja - jb := by lia
    have hfit : a.toNat * 2 ^ (ja - jb).toNat < 2 ^ 64 := by
      have := Nat.mul_lt_mul_of_pos_right hLa2 (Nat.two_pow_pos (ja - jb).toNat)
      rw [← Nat.pow_add] at this
      have : 2 ^ (Nat.log2 a.toNat + 1 + (ja - jb).toNat) ≤ 2 ^ 64 :=
        Nat.pow_le_pow_right (by decide) (by lia)
      lia
    simp only [UInt64.lt_iff_toNat_lt]
    rw [shl_toNat _ _ (by lia) hfit]
    have e : (a.toNat : Rat) * 2 ^ ja = ((a.toNat * 2 ^ (ja - jb).toNat : Nat) : Rat) * 2 ^ jb := by
      rw [Rat.natCast_mul, two_zpow_toNat (by lia), Rat.mul_assoc, ← two_zpow_add]
      congr 2; lia
    rw [decide_eq_decide, e, mul_zpow_lt_iff]
    exact_mod_cast Iff.rfl
  · rename_i h3
    have hfit : b.toNat * 2 ^ (jb - ja).toNat < 2 ^ 64 := by
      have := Nat.mul_lt_mul_of_pos_right hLb2 (Nat.two_pow_pos (jb - ja).toNat)
      rw [← Nat.pow_add] at this
      have : 2 ^ (Nat.log2 b.toNat + 1 + (jb - ja).toNat) ≤ 2 ^ 64 :=
        Nat.pow_le_pow_right (by decide) (by lia)
      lia
    simp only [UInt64.lt_iff_toNat_lt]
    rw [shl_toNat _ _ (by lia) hfit]
    have e : (b.toNat : Rat) * 2 ^ jb = ((b.toNat * 2 ^ (jb - ja).toNat : Nat) : Rat) * 2 ^ ja := by
      rw [Rat.natCast_mul, two_zpow_toNat (by lia), Rat.mul_assoc, ← two_zpow_add]
      congr 2; lia
    rw [decide_eq_decide, e, mul_zpow_lt_iff]
    exact_mod_cast Iff.rfl

/-! ## The result's fields on any 64-bit word -/

section
variable {f : Format}

private theorem bexpU_ofNat (hf : Good f) (u : UInt64) :
    (bexpU (Consts.of f) u).toNat = Bits.bexp (BitVec.ofNat f.width u.toNat : Bits f) := by
  unfold bexpU Bits.bexp
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, fbU_toNat hf, maxBE_toNat hf,
    Nat.mod_eq_of_lt (by have := hf.fb_le; lia), Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have e : 2 ^ f.width = 2 ^ f.fracBits * 2 ^ (1 + f.e) := by
    rw [← Nat.pow_add]; unfold Format.width; congr 1; lia
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by lia))]

private theorem fracU_ofNat (hf : Good f) (u : UInt64) :
    (fracU (Consts.of f) u).toNat = Bits.frac (BitVec.ofNat f.width u.toNat : Bits f) := by
  unfold fracU Bits.frac
  rw [UInt64.toNat_and, fracMask_toNat hf, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by unfold Format.width; lia))]

end

/-- `C1` of a store: the result `u` (an encoding of the format of `C`) is an
infinity, or a finite value above the exact `c · 2^j` in magnitude. -/
@[inline] def c1Of (C : Consts) (c : UInt64) (j : Int) (u : UInt64) : Bool :=
  let be := bexpU C u
  if be == C.maxBE then fracU C u == 0
  else dyLt c j (sigU C be (fracU C u)) (qexpU C be)

theorem c1Of_eq {f : Format} (hf : Good f) (neg : Bool) (c : UInt64) (j : Int) (u : UInt64)
    (fl : Flags) :
    roundedUp (Value.signRat neg * (c.toNat : Rat) * 2 ^ j)
        (decode (BitVec.ofNat f.width u.toNat : Bits f)) fl =
      (fl.precision && c1Of (Consts.of f) c j u) := by
  unfold roundedUp c1Of
  congr 1
  rw [decode_eq_decodeFields]
  unfold decodeFields
  obtain ⟨A, hA⟩ : ∃ A : Bits f, (BitVec.ofNat f.width u.toNat : Bits f) = A := ⟨_, rfl⟩
  rw [hA]
  have hbe : (bexpU (Consts.of f) u).toNat = A.bexp := by rw [← hA]; exact bexpU_ofNat hf u
  have hfr : (fracU (Consts.of f) u).toNat = A.frac := by rw [← hA]; exact fracU_ofNat hf u
  have hmx : (bexpU (Consts.of f) u == (Consts.of f).maxBE) = (A.bexp == f.maxBExp) := by
    rw [beq_toNat, hbe, maxBE_toNat hf]; rfl
  dsimp only
  rw [hmx]
  by_cases hm : A.bexp = f.maxBExp
  · rw [ite_eq_left hm]
    simp only [hm, beq_self_eq_true, ite_true]
    rw [beq_zero, hfr]
    by_cases h0 : A.frac = 0 <;> simp [h0]
  · rw [ite_eq_right hm]
    simp only [show (A.bexp == f.maxBExp) = false by simpa using hm, Bool.false_eq_true, ite_false]
    have hsg : (sigU (Consts.of f) (bexpU (Consts.of f) u) (fracU (Consts.of f) u)).toNat =
        (Value.finite A.sign A.bexp A.frac : Value f).sig := by
      unfold sigU Value.sig
      have hlt := Bits.frac_lt A
      by_cases h0 : A.bexp = 0
      · have : bexpU (Consts.of f) u = 0 := UInt64.toNat_inj.1 (by rw [hbe, h0]; rfl)
        simp [this, h0, hfr]
      · have : ¬ bexpU (Consts.of f) u = 0 := fun h' => h0 (by rw [← hbe, h']; rfl)
        simp only [this, h0, ite_false]
        rw [add_toNat_of_lt, hfr, hidden_toNat hf, Nat.add_comm]
        rw [hfr, hidden_toNat hf]
        have := pow_lt_pow64 (k := f.fracBits + 1) (by have := hf.fb_le; lia)
        rw [Nat.pow_succ] at this; lia
    have hqx : qexpU (Consts.of f) (bexpU (Consts.of f) u) =
        (Value.finite A.sign A.bexp A.frac : Value f).qexp := by
      unfold qexpU Value.qexp
      simp only [Consts.of_biasFb]
      by_cases h0 : A.bexp = 0
      · have : bexpU (Consts.of f) u = 0 := UInt64.toNat_inj.1 (by rw [hbe, h0]; rfl)
        simp [this, h0]; lia
      · have : ¬ bexpU (Consts.of f) u = 0 := fun h' => h0 (by rw [← hbe, h']; rfl)
        simp only [this, ite_false, hbe]; lia
    rw [dyLt_eq, hsg, hqx]
    have hv : (Value.finite A.sign A.bexp A.frac : Value f).rat =
        Value.signRat A.sign * ((Value.finite A.sign A.bexp A.frac : Value f).sig : Rat) *
          2 ^ (Value.finite A.sign A.bexp A.frac : Value f).qexp := rat_eq _
    rw [hv, Rat.mul_assoc, Rat.mul_assoc, abs_signRat, abs_signRat]
    · exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (RatPow.two_zpow_pos _))
    · exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (RatPow.two_zpow_pos _))

/-! ## The stores -/

/-- The store of a supported finite operand: `(-1)^neg · lo · 2^q` rounded to
the format of `C` (with constants `C`). -/
@[inline] def fstFin (C : Consts) (rm : RoundingMode) (neg : Bool) (lo : UInt64) (q : Int) :
    UInt64 × Status :=
  if lo == 0 then (if neg then C.signBit else 0, {})
  else
    let r := roundStore C rm neg lo q
    (r.1, { flags := r.2, c1 := r.2.precision && c1Of C lo q r.1 })

/-- The store of an infinity or a NaN register (all-ones biased exponent):
the infinity of its sign, or the NaN conversion of `NaN.convert` (`C1`
clear). -/
def fstMax (dst : Format) (x : F80) : Bits dst × Status :=
  if x.dropJ.frac = 0 then (encode (Value.inf x.dropJ.sign), {})
  else
    let r := NaN.convert fmt dst x.dropJ
    (r.1, { flags := r.2 })

theorem Ref.fstTo_max (dst : Format) (rm : RoundingMode) (x : F80) (hu : ¬ unsupported x)
    (hmx : x.dropJ.bexp = 32767) : Ref.fstTo dst rm x = fstMax dst x := by
  unfold Ref.fstTo
  rw [Ref.fstToX_some dst rm x _ _ (operand_some x hu), opBits_max x hmx]
  have hv := decode_dropJ x
  rw [ite_eq_left hmx] at hv
  unfold IEEEFloat.Ref.convert fstMax
  rw [show x87StorePolicy.convertHook rm fmt dst x.dropJ = none from rfl]
  simp only
  rw [unpack1_keep x87StorePolicy _ _ (Or.inl rfl), hv]
  by_cases h0 : x.dropJ.frac = 0
  · simp only [h0, ite_true]
    rfl
  · simp only [h0, ite_false]
    rfl

/-- `fstTo` on the words: unsupported encodings give the default NaN with
invalid, infinities and NaNs `fstMax`. -/
@[inline] def fstTo (dst : Format) (C : Consts) (rm : RoundingMode) (x : Ext) : Bits dst × Status :=
  let hi := x.se
  let lo := x.sig
  let be := beU hi
  if be != 0 && !jU lo then (NaN.default dst, { flags := { invalid := true } })
  else if be == 0x7FFF then fstMax dst x.toBits
  else
    let r := fstFin C rm (sgnU hi) lo (((max be.toNat 1 : Nat) : Int) - 16446)
    (BitVec.ofNat dst.width r.1.toNat, r.2)

private theorem fstFin_eq {dst : Format} (hd : Good dst) (rm : RoundingMode) (b : Bits fmt) (s : Bool)
    (be fr : Nat) (lo : UInt64) (q : Int) (hdec : decode b = .finite s be fr)
    (hsig : (Value.finite s be fr : Value fmt).sig = lo.toNat)
    (hq : (Value.finite s be fr : Value fmt).qexp = q) :
    (BitVec.ofNat dst.width (fstFin (Consts.of dst) rm s lo q).1.toNat,
        (fstFin (Consts.of dst) rm s lo q).2) =
      ((IEEEFloat.Ref.convert x87StorePolicy rm fmt dst b).1,
        { flags := (IEEEFloat.Ref.convert x87StorePolicy rm fmt dst b).2,
          c1 := roundedUp (decode b).rat (decode (IEEEFloat.Ref.convert x87StorePolicy rm fmt dst b).1)
            (IEEEFloat.Ref.convert x87StorePolicy rm fmt dst b).2 }) := by
  unfold IEEEFloat.Ref.convert
  rw [show x87StorePolicy.convertHook rm fmt dst b = none from rfl]
  simp only
  rw [unpack1_keep x87StorePolicy _ _ (Or.inl rfl)]
  rw [hdec]
  simp only
  have hs1 : (Value.finite s be fr : Value fmt).sign = s := by rw [Value.sign]
  rw [hs1, hsig, ← hq]
  have hden : ∀ v : Value fmt, x87StorePolicy.denormalValue v = {} := fun _ => rfl
  rw [hden]
  unfold fstFin
  by_cases h0 : lo.toNat = 0
  · rw [ite_eq_left (by rw [beq_zero, h0]; rfl), ite_eq_left h0]
    simp only
    congr 1
    rw [encode_eq_encodeFields]
    cases s <;> simp [encodeFields, Value.zero, ofFields_eq, signBit_toNat hd]
  · rw [ite_eq_right (by rw [beq_zero]; simpa using h0), ite_eq_right h0]
    rw [← roundStore_eq x87StorePolicy rfl rfl rfl hd rm _ _ _ (Nat.pos_of_ne_zero h0)]
    simp only [Flags.or_empty]
    congr 2
    have hv : (Value.finite s be fr : Value fmt).rat =
        Value.signRat s * (lo.toNat : Rat) * 2 ^ (Value.finite s be fr : Value fmt).qexp := by
      rw [rat_eq, hs1, hsig]
    rw [hv, c1Of_eq hd]

theorem fstTo_eq_ref {dst : Format} (hd : Good dst) (rm : RoundingMode) (x : Ext) :
    fstTo dst (Consts.of dst) rm x = Ref.fstTo dst rm x.toBits := by
  unfold fstTo
  simp only
  by_cases hu : unsupported x.toBits
  · rw [ite_eq_left ((unsupported_iff x).2 hu)]
    unfold Ref.fstTo; rw [Ref.fstToX_none dst rm x.toBits (operand_none x.toBits hu)]
  rw [ite_eq_right (fun h => hu ((unsupported_iff x).1 h))]
  split
  · rename_i hmx
    rw [beU_beq] at hmx
    rw [Ref.fstTo_max dst rm x.toBits hu (by simpa using hmx)]
  rename_i hmx
  have hmx' : x.toBits.dropJ.bexp ≠ 32767 := by
    rw [beU_beq] at hmx; simpa using hmx
  unfold Ref.fstTo
  rw [Ref.fstToX_some dst rm x.toBits _ _ (operand_some x.toBits hu)]
  have hdec := decode_opBits_finite x.toBits hu hmx'
  have hsig := sig_opBits x hu hmx'
  have hq := qexp_opBits x.toBits hu hmx'
  rw [hdec] at hsig hq
  rw [beU_toNat, sgnU_eq]
  exact fstFin_eq hd rm (opBits x.toBits) _ _ _ _ _ hdec hsig hq

theorem f32_ofBits_ofNat (u : UInt64) : F32.ofBits (BitVec.ofNat 32 u.toNat) = ⟨u.toUInt32⟩ := by
  apply F32.ext
  rw [F32.toBits_ofBits, F32.toBits_mk]
  apply BitVec.eq_of_toNat_eq
  simp

theorem f64_ofBits_ofNat (u : UInt64) : F64.ofBits (BitVec.ofNat 64 u.toNat) = ⟨u⟩ := by
  apply F64.ext
  rw [F64.toBits_ofBits, F64.toBits_mk]
  apply BitVec.eq_of_toNat_eq
  simp

/-- `fst`/`fstp m32fp`, with the result as a word. -/
@[inline] def fst32 (rm : RoundingMode) (x : Ext) : F32 × Status :=
  let hi := x.se
  let lo := x.sig
  let be := beU hi
  if be != 0 && !jU lo then (F32.ofBits (NaN.default Format.binary32), { flags := { invalid := true } })
  else if be == 0x7FFF then
    let r := fstMax Format.binary32 x.toBits
    (F32.ofBits r.1, r.2)
  else
    let r := fstFin (Consts.of Format.binary32) rm (sgnU hi) lo (((max be.toNat 1 : Nat) : Int) - 16446)
    (⟨r.1.toUInt32⟩, r.2)

/-- `fst`/`fstp m64fp`, with the result as a word. -/
@[inline] def fst64 (rm : RoundingMode) (x : Ext) : F64 × Status :=
  let hi := x.se
  let lo := x.sig
  let be := beU hi
  if be != 0 && !jU lo then (F64.ofBits (NaN.default Format.binary64), { flags := { invalid := true } })
  else if be == 0x7FFF then
    let r := fstMax Format.binary64 x.toBits
    (F64.ofBits r.1, r.2)
  else
    let r := fstFin (Consts.of Format.binary64) rm (sgnU hi) lo (((max be.toNat 1 : Nat) : Int) - 16446)
    (⟨r.1⟩, r.2)

theorem fst32_eq_ref (rm : RoundingMode) (x : Ext) :
    fst32 rm x = (F32.ofBits (Ref.fst32 rm x.toBits).1, (Ref.fst32 rm x.toBits).2) := by
  rw [Ref.fst32, ← fstTo_eq_ref good_binary32]
  unfold fst32 fstTo
  simp only
  split
  · rfl
  split
  · rfl
  · exact Prod.ext (f32_ofBits_ofNat _).symm rfl

theorem fst64_eq_ref (rm : RoundingMode) (x : Ext) :
    fst64 rm x = (F64.ofBits (Ref.fst64 rm x.toBits).1, (Ref.fst64 rm x.toBits).2) := by
  rw [Ref.fst64, ← fstTo_eq_ref good_binary64]
  unfold fst64 fstTo
  simp only
  split
  · rfl
  split
  · rfl
  · exact Prod.ext (f64_ofBits_ofNat _).symm rfl

end Fast
end X87
end X86Float
