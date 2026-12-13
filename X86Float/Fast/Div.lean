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
# Fast division

Both operands finite and nonzero: the significands are normalised to
`X, Y ∈ [2^52, 2^53)` and the quotient `⌊X · 2^60 / Y⌋` is computed by
long division in six chunks of ten bits (`divLoop`).  Each step shifts the
remainder `r < Y < 2^53` left by ten bits, which stays below `2^63`, so
`UInt64` division is exact.  The invariant is `q · Y + r = X · 2^(10 i)`
with `r < Y`, so at the end `q = ⌊X · 2^60 / Y⌋` and `r = X · 2^60 mod Y`.

**Sticky bit.**  The value handed to the rounding core is `q` with its last
bit set when `r ≠ 0` (and `q` even): exactly the round-to-odd `rto` of the
exact quotient `X · 2^60 / Y`.  Since `q ≥ 2^59` has far more than `p + 2`
bits, the compression theorem `roundBits_of_rto` says rounding it gives the
same result and flags as rounding the exact quotient, in every mode; the
remainder being nonzero is exactly the information "strictly between two
multiples of the last kept bit" that every rounding mode needs.

Everything else falls back to `Ref.div`.
-/

namespace X86Float
namespace Fast

open Ref

/-- Long division in ten-bit chunks. -/
def divLoop (Y : UInt64) : Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, q, r => (q, r)
  | n + 1, q, r =>
    let r' := r <<< 10
    divLoop Y n ((q <<< 10) + r' / Y) (r' % Y)

/-- The quotient significand with its sticky bit, for significands
`0 < sa, sb < 2^53`: round-to-odd of `X · 2^60 / Y` with `X, Y` the
significands normalised to `[2^52, 2^53)`. -/
@[inline] def divSig (sa sb : UInt64) : UInt64 :=
  let X := sa <<< (52 - log2U sa)
  let Y := sb <<< (52 - log2U sb)
  let qr := divLoop Y 6 (X / Y) (X % Y)
  if qr.2 != 0 && qr.1 % 2 == 0 then qr.1 + 1 else qr.1

/-- Division on `UInt64` encodings. -/
@[inline] def divFin (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  let bea := bexpU C ua
  let fra := fracU C ua
  let beb := bexpU C ub
  let frb := fracU C ub
  let sa := sigU C bea fra
  let sb := sigU C beb frb
  let c := divSig sa sb
  let j : Int := (qexpU C bea - ((52 - (log2U sa).toNat : Nat) : Int)) -
    (qexpU C beb - ((52 - (log2U sb).toNat : Nat) : Int)) - 60
  let res := roundCore C rm (signU C ua != signU C ub) c j
  (res.1, res.2 ||| { denormal := (bea == 0) || (beb == 0) })

def divU (f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  if finNZ C (bexpU C ua) (fracU C ua) && finNZ C (bexpU C ub) (fracU C ub) then
    divFin C rm ua ub
  else
    let r := Ref.div f rm (BitVec.ofNat _ ua.toNat) (BitVec.ofNat _ ub.toNat)
    (r.1.toNat.toUInt64, r.2)

/-! ## The long division -/

theorem div_step (N Y : Nat) (hY : 0 < Y) :
    N / Y * 2 ^ 10 + N % Y * 2 ^ 10 / Y = N * 2 ^ 10 / Y ∧
      N % Y * 2 ^ 10 % Y = N * 2 ^ 10 % Y := by
  have e : N * 2 ^ 10 = N % Y * 2 ^ 10 + Y * (N / Y * 2 ^ 10) := by
    have := Nat.div_add_mod N Y
    calc N * 2 ^ 10 = (Y * (N / Y) + N % Y) * 2 ^ 10 := by rw [this]
      _ = _ := by grind
  rw [e, Nat.add_mul_div_left _ _ hY, Nat.add_mul_mod_self_left]
  exact ⟨Nat.add_comm _ _, rfl⟩

theorem shl10 (q : UInt64) (h : q.toNat * 2 ^ 10 < 2 ^ 64) : (q <<< 10).toNat = q.toNat * 2 ^ 10 := by
  rw [UInt64.toNat_shiftLeft, show (10 : UInt64).toNat = 10 from rfl, Nat.shiftLeft_eq,
    show 10 % 64 = 10 from rfl, Nat.mod_eq_of_lt h]

theorem divLoop_spec (Y : UInt64) (hY : 0 < Y.toNat) (hY53 : Y.toNat < 2 ^ 53) :
    ∀ (n N : Nat) (q r : UInt64), q.toNat = N / Y.toNat → r.toNat = N % Y.toNat →
      N * 2 ^ (10 * n) / Y.toNat < 2 ^ 61 →
      (divLoop Y n q r).1.toNat = N * 2 ^ (10 * n) / Y.toNat ∧
        (divLoop Y n q r).2.toNat = N * 2 ^ (10 * n) % Y.toNat := by
  intro n
  induction n with
  | zero => intro N q r hq hr _; simp [divLoop, hq, hr]
  | succ n ih =>
    intro N q r hq hr hb
    have hr' := Nat.mod_lt N hY
    have hmono : N * 2 ^ 10 / Y.toNat ≤ N * 2 ^ (10 * (n + 1)) / Y.toNat := by
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have ⟨s1, s2⟩ := div_step N Y.toNat hY
    have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hrs : (r <<< 10).toNat = N % Y.toNat * 2 ^ 10 :=
      shl10 r (by rw [hr]; have : N % Y.toNat * 2 ^ 10 < 2 ^ 53 * 2 ^ 10 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
                  have : (2 : Nat) ^ 53 * 2 ^ 10 = 2 ^ 63 := by decide
                  omega) |>.trans (by rw [hr])
    have hqs : (q <<< 10).toNat = N / Y.toNat * 2 ^ 10 :=
      shl10 q (by
        rw [hq]
        have e0 := Nat.zero_le (N % Y.toNat * 2 ^ 10 / Y.toNat)
        have : N / Y.toNat * 2 ^ 10 ≤ N * 2 ^ 10 / Y.toNat := by omega
        have : (2 : Nat) ^ 61 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
        omega) |>.trans (by rw [hq])
    have hd : ((r <<< 10) / Y).toNat = N % Y.toNat * 2 ^ 10 / Y.toNat := by
      rw [UInt64.toNat_div, hrs]
    have hbd : (q <<< 10).toNat + ((r <<< 10) / Y).toNat < 2 ^ 64 := by
      rw [hqs, hd, s1]
      have : (2 : Nat) ^ 61 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    have hq' : ((q <<< 10) + (r <<< 10) / Y).toNat = N * 2 ^ 10 / Y.toNat := by
      rw [add_toNat_of_lt _ _ hbd, hqs, hd, s1]
    have hr'' : ((r <<< 10) % Y).toNat = N * 2 ^ 10 % Y.toNat := by
      rw [UInt64.toNat_mod, hrs, s2]
    have e : N * 2 ^ 10 * 2 ^ (10 * n) = N * 2 ^ (10 * (n + 1)) := by
      rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    have := ih (N * 2 ^ 10) _ _ hq' hr'' (by rw [e]; exact hb)
    simp only [divLoop]
    rw [e] at this; exact this

theorem shl_norm (s : UInt64) (hs : 0 < s.toNat) (hs53 : s.toNat < 2 ^ 53) :
    (s <<< (52 - log2U s)).toNat = s.toNat * 2 ^ (52 - Nat.log2 s.toNat) ∧
      2 ^ 52 ≤ s.toNat * 2 ^ (52 - Nat.log2 s.toNat) ∧
      s.toNat * 2 ^ (52 - Nat.log2 s.toNat) < 2 ^ 53 := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hs)
  have hL2 := @Nat.lt_log2_self s.toNat
  have hL : Nat.log2 s.toNat < 53 := (Nat.log2_lt (Nat.ne_of_gt hs)).2 hs53
  have hl : (log2U s).toNat = Nat.log2 s.toNat := toNat_log2U s
  generalize Nat.log2 s.toNat = L at hL1 hL2 hL hl
  have hsub : ((52 : UInt64) - log2U s).toNat = 52 - L := by
    rw [sub_toNat_of_le _ _ (by simp; omega), hl]; rfl
  have b1 : 2 ^ 52 ≤ s.toNat * 2 ^ (52 - L) := by
    calc 2 ^ 52 = 2 ^ L * 2 ^ (52 - L) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hL1
  have b2 : s.toNat * 2 ^ (52 - L) < 2 ^ 53 := by
    calc s.toNat * 2 ^ (52 - L) < 2 ^ (L + 1) * 2 ^ (52 - L) :=
          Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
      _ = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
  refine ⟨?_, b1, b2⟩
  have h64 : (2 : Nat) ^ 53 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
  rw [UInt64.toNat_shiftLeft, hsub, Nat.mod_eq_of_lt (show 52 - L < 64 by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show s.toNat * 2 ^ (52 - L) < 2 ^ 64 by omega)]

/-- The quotient with its sticky bit is the round-to-odd of `X · 2^60 / Y`. -/
theorem div_quot (X Y : UInt64) (hX1 : 2 ^ 52 ≤ X.toNat) (hX2 : X.toNat < 2 ^ 53)
    (hY1 : 2 ^ 52 ≤ Y.toNat) (hY2 : Y.toNat < 2 ^ 53) :
    let qr := divLoop Y 6 (X / Y) (X % Y)
    let c := if qr.2 != 0 && qr.1 % 2 == 0 then qr.1 + 1 else qr.1
    c.toNat = rto (X.toNat * 2 ^ 60) Y.toNat ∧ 2 ^ 59 ≤ c.toNat ∧ c.toNat < 2 ^ 63 := by
  intro qr c
  have hY : 0 < Y.toNat := by omega
  have hlo : 2 ^ 59 ≤ X.toNat * 2 ^ 60 / Y.toNat := by
    rw [Nat.le_div_iff_mul_le hY]
    calc 2 ^ 59 * Y.toNat ≤ 2 ^ 59 * 2 ^ 53 := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ 52 * 2 ^ 60 := by decide
      _ ≤ _ := Nat.mul_le_mul_right _ hX1
  have hhi : X.toNat * 2 ^ 60 / Y.toNat < 2 ^ 61 := by
    rw [Nat.div_lt_iff_lt_mul hY]
    calc X.toNat * 2 ^ 60 < 2 ^ 53 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right hX2 (by decide)
      _ = 2 ^ 61 * 2 ^ 52 := by decide
      _ ≤ _ := Nat.mul_le_mul_left _ hY1
  have hs := divLoop_spec Y hY hY2 6 X.toNat (X / Y) (X % Y) (UInt64.toNat_div _ _)
    (UInt64.toNat_mod _ _) (by simpa using hhi)
  simp only [show 10 * 6 = 60 from rfl] at hs
  have h1 : qr.1.toNat = X.toNat * 2 ^ 60 / Y.toNat := hs.1
  have h2 : qr.2.toNat = X.toNat * 2 ^ 60 % Y.toNat := hs.2
  have hmod : (qr.1 % 2 == 0) = (qr.1.toNat % 2 == 0) := by
    rw [beq_toNat, UInt64.toNat_mod]; rfl
  have hc : c.toNat = rto (X.toNat * 2 ^ 60) Y.toNat := by
    show (if qr.2 != 0 && qr.1 % 2 == 0 then qr.1 + 1 else qr.1).toNat = _
    rw [rto_eq, bne_zero, hmod, h1, h2]
    have h63 : (2 : Nat) ^ 61 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
    generalize X.toNat * 2 ^ 60 / Y.toNat = Q at *
    generalize X.toNat * 2 ^ 60 % Y.toNat = R at *
    by_cases hr : R = 0
    · simp [hr, h1]
    · by_cases hq : Q % 2 = 1
      · have : (Q % 2 == 0) = false := by simp; omega
        simp [hr, hq, this, h1]
      · have : (Q % 2 == 0) = true := by simp; omega
        have hr' : (R != 0) = true := by simp [hr]
        rw [hr', this, Bool.and_self, if_pos rfl, if_neg (by omega), add_toNat_of_lt, h1] <;>
          simp [h1] <;> omega
  refine ⟨hc, ?_, ?_⟩ <;> rw [hc, rto_eq] <;> split <;> omega

end Fast
end X86Float

namespace X86Float
namespace Fast
open Ref

theorem sig_pos {f : Format} {s : Bool} {be m : Nat} (h : be ≠ 0 ∨ m ≠ 0) :
    0 < (Value.finite s be m : Value f).sig := by
  have := Nat.two_pow_pos f.fracBits
  unfold Value.sig; split <;> omega

theorem isZero_finite_false {f : Format} {s : Bool} {be m : Nat} (h : be ≠ 0 ∨ m ≠ 0) :
    (Value.finite s be m : Value f).isZero = false := by
  simp only [Value.isZero, Value.cls]
  cases be <;> cases m <;> simp_all <;> decide

theorem divU_eq (f : Format) (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (divU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (divU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.div f rm a b := by
  unfold divU divFin
  by_cases h : (finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
      (fracU (Consts.of f) a.toNat.toUInt64) && finNZ (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64)
      (fracU (Consts.of f) b.toNat.toUInt64)) = true
  · simp only [h, ite_true]
    rw [Bool.and_eq_true] at h
    obtain ⟨hda, hfa, hnza⟩ := finNZ_spec hf a h.1
    obtain ⟨hdb, hfb, hnzb⟩ := finNZ_spec hf b h.2
    have hsa := sigU_toNat hf a a.sign
    have hsb := sigU_toNat hf b b.sign
    have hla := sigU_lt hf a
    have hlb := sigU_lt hf b
    have hqa := qexpU_eq hf a a.sign
    have hqb := qexpU_eq hf b b.sign
    have hdn : ({ denormal := (bexpU (Consts.of f) a.toNat.toUInt64 == 0) ||
        (bexpU (Consts.of f) b.toNat.toUInt64 == 0) } : Flags) = Spec.denormalFlag f [a, b] := by
      simp only [Spec.denormalFlag, List.any, isSubnormal_of_finite hda, isSubnormal_of_finite hdb,
        subn_eq hf a hnza, subn_eq hf b hnzb, Bool.or_false]
    rw [hdn, signU_eq hf a, signU_eq hf b]
    -- the reference side
    have hxs := sig_pos (f := f) (s := a.sign) hnza
    have hys := sig_pos (f := f) (s := b.sign) hnzb
    unfold Ref.div
    rw [propagate2_none (isNaN_of_finite hda) (isNaN_of_finite hdb)]
    simp only [hda, hdb, isZero_finite_false hnzb, Nat.ne_of_gt hxs, ite_false, Bool.false_eq_true]
    rw [hqa, hqb, toNat_log2U, toNat_log2U]
    generalize sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
      (fracU (Consts.of f) a.toNat.toUInt64) = sa at *
    generalize sigU (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64)
      (fracU (Consts.of f) b.toNat.toUInt64) = sb at *
    rw [← hsa, ← hsb]
    rw [← hsa] at hxs; rw [← hsb] at hys
    have h53 : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
    obtain ⟨hXe, hX1, hX2⟩ := shl_norm sa hxs (by omega)
    obtain ⟨hYe, hY1, hY2⟩ := shl_norm sb hys (by omega)
    obtain ⟨hc, hc1, hc2⟩ := div_quot _ _ (hXe ▸ hX1) (hXe ▸ hX2) (hYe ▸ hY1) (hYe ▸ hY2)
    have hcd : divSig sa sb = (let X := sa <<< (52 - log2U sa)
        let Y := sb <<< (52 - log2U sb)
        let qr := divLoop Y 6 (X / Y) (X % Y)
        if qr.2 != 0 && qr.1 % 2 == 0 then qr.1 + 1 else qr.1) := rfl
    rw [← hcd] at hc hc1 hc2
    generalize divSig sa sb = c at hc hc1 hc2 ⊢
    rw [hXe, hYe] at hc
    generalize Nat.log2 sa.toNat = La at *
    generalize Nat.log2 sb.toNat = Lb at *
    generalize (Value.finite a.sign a.bexp a.frac : Value f).qexp = qa
    generalize (Value.finite b.sign b.bexp b.frac : Value f).qexp = qb
    have hcr : c.toNat = rtoAt sa.toNat sb.toNat
        (qa - qb - (qa - ((52 - La : Nat) : Int) - (qb - ((52 - Lb : Nat) : Int)) - 60)) := by
      rw [hc]; unfold rtoAt
      apply rto_ratio (by omega) (scale_den_pos _ _ _ hys)
      rw [scale_eq]
      have et : qa - qb - (qa - ((52 - La : Nat) : Int) - (qb - ((52 - Lb : Nat) : Int)) - 60) =
          ((60 + (52 - La) - (52 - Lb) : Nat) : Int) := by omega
      rw [et]
      simp only [Int.toNat_natCast, Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one]
      have ep : 2 ^ (52 - La) * 2 ^ 60 = 2 ^ (60 + (52 - La) - (52 - Lb)) * 2 ^ (52 - Lb) := by
        rw [← Nat.pow_add, ← Nat.pow_add,
          show 52 - La + 60 = 60 + (52 - La) - (52 - Lb) + (52 - Lb) by omega]
      calc sa.toNat * 2 ^ (52 - La) * 2 ^ 60 * sb.toNat
          = sa.toNat * sb.toNat * (2 ^ (52 - La) * 2 ^ 60) := by grind
        _ = sa.toNat * sb.toNat * (2 ^ (60 + (52 - La) - (52 - Lb)) * 2 ^ (52 - Lb)) := by rw [ep]
        _ = _ := by grind
    rw [roundBits_of_rto f rm _ sa.toNat sb.toNat c.toNat _ _ hys (by have := hf.p3; omega) hcr
      (Or.inl (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by have := hf.p53; omega)) hc1)),
      ← roundCore_eq f hf rm _ c _ (by omega) hc2]
  · simp only [h, Bool.false_eq_true, ite_false, toU_toNat hf, ofNat_toNat_bits]

end Fast
end X86Float
