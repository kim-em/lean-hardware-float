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
# Fast square root

Digit-by-digit (two bits at a time) restoring integer square root on
`UInt64`.  The radicand `N = A · 4^z` (`A < 2^54`) of up to 108 bits is fed
two bits at a time from `A`, then zeros; the state is the root `m` of the
prefix consumed so far and the remainder `rem = prefix - m²`, which never
exceeds `2m` and so stays far below `2^64`.  The root is then chosen by
direction from `(m, rem)`: exactness is `rem = 0`, and the nearest root is
`m` iff `rem ≤ m` (equivalently `4N < (2m+1)²`).
-/

namespace X86Float
namespace Fast

open Ref

/-- Process bit pairs `i - 1, …, 0` of `N = A · 4^z`. -/
def sqrtLoop (A : UInt64) (z : Nat) : Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, m, r => (m, r)
  | i + 1, m, r =>
    let b : UInt64 := if z ≤ i then (A >>> (2 * (i - z)).toUInt64) &&& 3 else 0
    let r' := 4 * r + b
    let t := 4 * m + 1
    if t ≤ r' then sqrtLoop A z i (2 * m + 1) (r' - t) else sqrtLoop A z i (2 * m) r'

/-- The loop invariant: `m` is the integer square root of `M` and `r` the remainder. -/
def SqrtInv (M m r : Nat) : Prop := m * m ≤ M ∧ M < (m + 1) * (m + 1) ∧ M = m * m + r

theorem sqrt_step (M m r b : Nat) (hb : b < 4) (h : SqrtInv M m r) :
    (4 * m + 1 ≤ 4 * r + b → SqrtInv (4 * M + b) (2 * m + 1) (4 * r + b - (4 * m + 1))) ∧
    (¬ 4 * m + 1 ≤ 4 * r + b → SqrtInv (4 * M + b) (2 * m) (4 * r + b)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun hc => ⟨?_, ?_, ?_⟩, fun hc => ⟨?_, ?_, ?_⟩⟩
  · subst h3; grind
  · have : M + 1 ≤ (m + 1) * (m + 1) := h2
    grind
  · subst h3; grind
  · subst h3; grind
  · grind
  · subst h3; grind

theorem sqrtInv_bound {M m r : Nat} (h : SqrtInv M m r) (hM : M < 2 ^ 108) :
    m < 2 ^ 54 ∧ r ≤ 2 * m := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor
  · false_or_by_contra; rename_i hc
    have : 2 ^ 54 * 2 ^ 54 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    have : (2 : Nat) ^ 54 * 2 ^ 54 = 2 ^ 108 := by rw [← Nat.pow_add]
    omega
  · grind

theorem pow4 (k : Nat) : 4 ^ k = 2 ^ (2 * k) := by
  rw [Nat.pow_mul]

/-- The bit pair fed at index `i`. -/
theorem pair_eq (A : UInt64) (z i : Nat) (hi : i < z + 32) :
    ((if z ≤ i then (A >>> (2 * (i - z)).toUInt64) &&& 3 else 0 : UInt64)).toNat =
      A.toNat * 4 ^ z / 4 ^ i % 4 := by
  split
  · rename_i h
    have e : A.toNat * 4 ^ z / 4 ^ i = A.toNat / 4 ^ (i - z) := by
      have : 4 ^ i = 4 ^ z * 4 ^ (i - z) := by rw [← Nat.pow_add]; congr 1; omega
      rw [this, Nat.mul_comm, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]
    rw [e, UInt64.toNat_and, UInt64.toNat_shiftRight]
    rw [show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, pow4, toNat_toUInt64_of_lt (by omega),
      Nat.mod_eq_of_lt (show 2 * (i - z) < 64 by omega)]
  · rename_i h
    have : 4 ^ z = 4 ^ i * 4 ^ (z - i) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, ← Nat.mul_assoc, Nat.mul_comm _ (4 ^ i), Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    have : 4 ^ (z - i) = 4 * 4 ^ (z - i - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [this]; simp [Nat.mul_mod, Nat.mul_left_comm]

theorem mul_add_toNat (k a b : UInt64) (h : k.toNat * a.toNat + b.toNat < 2 ^ 64) :
    (k * a + b).toNat = k.toNat * a.toNat + b.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (a := k.toNat * a.toNat) (by omega),
    Nat.mod_eq_of_lt h]

theorem mul_toNat' (k a : UInt64) (h : k.toNat * a.toNat < 2 ^ 64) :
    (k * a).toNat = k.toNat * a.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem div_four_succ (N i : Nat) : N / 4 ^ i = 4 * (N / 4 ^ (i + 1)) + N / 4 ^ i % 4 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod _ _).symm

theorem sqrtLoop_spec (A : UInt64) (z N : Nat) (hN : N = A.toNat * 4 ^ z) (hNb : N < 2 ^ 108) :
    ∀ i, i ≤ z + 27 → ∀ m r : UInt64, SqrtInv (N / 4 ^ i) m.toNat r.toNat →
      SqrtInv N (sqrtLoop A z i m r).1.toNat (sqrtLoop A z i m r).2.toNat := by
  intro i
  induction i with
  | zero => intro _ m r h; simpa [sqrtLoop] using h
  | succ i ih =>
    intro hi m r h
    have hM : N / 4 ^ (i + 1) < 2 ^ 108 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hNb
    obtain ⟨hm, hr⟩ := sqrtInv_bound h hM
    have hb := pair_eq A z i (by omega)
    rw [← hN] at hb
    have hb4 : N / 4 ^ i % 4 < 4 := Nat.mod_lt _ (by decide)
    have e := div_four_succ N i
    have st := sqrt_step _ _ _ _ hb4 h
    rw [← e] at st
    generalize hbU : (if z ≤ i then (A >>> (2 * (i - z)).toUInt64) &&& 3 else 0 : UInt64) = bU at hb
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have hr' : (4 * r + bU).toNat = 4 * r.toNat + N / 4 ^ i % 4 := by
      rw [mul_add_toNat, h4, hb]; rw [h4, hb]; omega
    have ht : (4 * m + 1).toNat = 4 * m.toNat + 1 := by
      rw [mul_add_toNat, h4, h1]; rw [h4, h1]; omega
    simp only [sqrtLoop, hbU]
    split
    · rename_i hc
      rw [UInt64.le_iff_toNat_le, hr', ht] at hc
      apply ih (by omega)
      have e1 : (2 * m + 1).toNat = 2 * m.toNat + 1 := by
        rw [mul_add_toNat, h2, h1]; rw [h2, h1]; omega
      have e2 : (4 * r + bU - (4 * m + 1)).toNat = 4 * r.toNat + N / 4 ^ i % 4 - (4 * m.toNat + 1) := by
        rw [sub_toNat_of_le _ _ (by rw [hr', ht]; exact hc), hr', ht]
      rw [e1, e2]; exact st.1 hc
    · rename_i hc
      rw [UInt64.le_iff_toNat_le, hr', ht] at hc
      apply ih (by omega)
      have e1 : (2 * m).toNat = 2 * m.toNat := by rw [mul_toNat', h2]; rw [h2]; omega
      rw [e1, hr']; exact st.2 hc

theorem sqrt_of_inv {N m r : Nat} (h : SqrtInv N m r) : Nat.sqrt N = m := by
  obtain ⟨h1, h2, _⟩ := h
  have a := X86Float.Ref.le_natSqrt h1
  have b := Nat.sqrt_le N
  false_or_by_contra; rename_i hc
  have : (m + 1) * (m + 1) ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The root chosen by direction from `m = ⌊√N⌋` and `rem = N - m²`. -/
@[inline] def sqrtPick (rm : RoundingMode) (m rem : UInt64) : UInt64 :=
  if rem == 0 then m else
  match rm with
  | .nearestEven | .nearestAway => if rem ≤ m then m else m + 1
  | .towardZero | .down => m
  | .up => m + 1
  | .odd => if m % 2 = 1 then m else m + 1

theorem sqrtPick_eq (rm : RoundingMode) (sig : Nat) (qexp Q : Int) (N : Nat) (mU rU : UInt64)
    (hs : scale sig 1 (qexp - 2 * Q) = (N, 1)) (hinv : SqrtInv N mU.toNat rU.toNat)
    (hm : mU.toNat < 2 ^ 54) :
    (sqrtPick rm mU rU).toNat = (sqrtChoose rm sig qexp Q).1 ∧
      (sqrtChoose rm sig qexp Q).2 = (rU == 0) := by
  have hsq := sqrt_of_inv hinv
  obtain ⟨_, _, h3⟩ := hinv
  have h1 : (mU + 1).toNat = mU.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; rw [Nat.mod_eq_of_lt (by omega)]
  have hz : (rU == 0) = decide (rU.toNat = 0) := by rw [beq_zero]; rfl
  have hex : (mU.toNat * mU.toNat = N) ↔ rU.toNat = 0 := by omega
  have hnear : (4 * N < (2 * mU.toNat + 1) * (2 * mU.toNat + 1)) ↔ rU.toNat ≤ mU.toNat := by
    subst h3; constructor <;> intro h <;> grind
  have hodd : (mU % 2 = 1) ↔ mU.toNat % 2 = 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod]; simp
  unfold sqrtChoose sqrtPick
  rw [hs]
  simp only [Nat.div_one, Nat.mul_one, hsq, hz]
  refine ⟨?_, by simp [hex]⟩
  by_cases h0 : rU.toNat = 0
  · simp [h0, hex.2 h0]
  · have : ¬ mU.toNat * mU.toNat = N := fun h => h0 (hex.1 h)
    simp only [h0, this, decide_false, ite_false, Bool.false_eq_true]
    cases rm <;> simp only [hnear, UInt64.le_iff_toNat_le, hodd] <;> (try split) <;> simp_all

theorem sqrtPick_le (rm : RoundingMode) (m rem : UInt64) :
    (sqrtPick rm m rem).toNat ≤ m.toNat + 1 := by
  have h1 : (m + 1).toNat ≤ m.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_refl _)
  unfold sqrtPick
  split
  · omega
  · cases rm <;> simp only <;> (try split) <;> omega

/-- Fast square root on the `UInt64` image of an encoding. -/
def sqrtU (f : Format) (C : Consts) (rm : RoundingMode) (ua : UInt64) : UInt64 × Flags :=
  let be := bexpU C ua
  let fr := fracU C ua
  if finNZ C be fr && !signU C ua then
    let sig := sigU C be fr
    let qx := qexpU C be
    let E : Int := (((log2U sig).toNat : Int) + qx) / 2
    if C.emin ≤ E then
      let Q := E - C.fb
      let s := (qx - 2 * Q).toNat
      let z := s / 2
      let res := sqrtLoop (sig <<< (s % 2).toUInt64) z (z + 27) 0 0
      let r := sqrtPick rm res.1 res.2
      ((roundCore C rm false r Q).1,
        ({ precision := !(res.2 == 0) } : Flags) ||| { denormal := be == 0 })
    else
      let r := Ref.sqrt f rm (BitVec.ofNat _ ua.toNat); (r.1.toNat.toUInt64, r.2)
  else
    let r := Ref.sqrt f rm (BitVec.ofNat _ ua.toNat); (r.1.toNat.toUInt64, r.2)

theorem sqrt_fallback_eq {f : Format} {rm : RoundingMode} (hf : Good f) (a : Bits f) (r : Bits f × Flags)
    (h : r = Ref.sqrt f rm (BitVec.ofNat _ a.toNat.toUInt64.toNat)) :
    (BitVec.ofNat f.width r.1.toNat.toUInt64.toNat, r.2) = Ref.sqrt f rm a := by
  rw [toU_toNat hf, ofNat_toNat_bits] at h
  subst h
  rw [toNat_toUInt64_of_lt (toNat_lt64 hf _), ofNat_toNat_bits]

/-- **Fast square root equals the reference.** -/
theorem sqrtU_eq {f : Format} (hf : Good f) (rm : RoundingMode) (a : Bits f) :
    (BitVec.ofNat f.width (sqrtU f (Consts.of f) rm a.toNat.toUInt64).1.toNat,
      (sqrtU f (Consts.of f) rm a.toNat.toUInt64).2) = Ref.sqrt f rm a := by
  unfold sqrtU
  simp only
  split
  · rename_i h1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    obtain ⟨hdec, hbe, hnz⟩ := finNZ_spec hf a h1.1
    have hsg : a.sign = false := by rw [← signU_eq hf]; exact h1.2
    rw [hsg] at hdec
    split
    · rename_i hE
      have hsigN := sigU_toNat hf a false
      have hqx := qexpU_eq hf a false
      have hsl := sigU_lt hf a
      have hsub := subn_eq hf a hnz
      generalize sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
        (fracU (Consts.of f) a.toNat.toUInt64) = sig at hsigN hsl hE ⊢
      generalize qexpU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) = qx at hqx hE ⊢
      have hzr := isZero_of_finite hdec
      rw [hdec] at hzr
      have hpos : 0 < sig.toNat := by
        rw [hsigN]; unfold Value.sig; have := Nat.two_pow_pos f.fracBits; split <;> omega
      unfold Ref.sqrt
      rw [propagate1_none (isNaN_of_finite hdec)]
      have hz' : (a.bexp == 0 && a.frac == 0) = false := by
        rcases hnz with h | h <;> simp [h]
      simp only [hdec, hzr, hz', Value.sign, Bool.false_eq_true, ite_false, ← hsigN, ← hqx]
      unfold Ref.sqrtPos
      rw [log2_c _ _ hpos, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
      rw [toNat_log2U] at hE ⊢
      obtain ⟨L, hL⟩ : ∃ L, Nat.log2 sig.toNat = L := ⟨_, rfl⟩
      have hL1 := Nat.log2_self_le (Nat.ne_of_gt hpos)
      have hL2 := @Nat.lt_log2_self sig.toNat
      simp only [hL] at hE hL1 hL2 ⊢
      simp only [Consts.of_fb, Consts.of_emin] at hE ⊢
      generalize hEd : ((L : Int) + qx) / 2 = E at hE ⊢
      have hQ : f.quantumExp E = E - f.fracBits := by
        unfold Format.quantumExp; rw [Int.max_eq_left hE]
      simp only [hQ]
      have hLp : L < f.p := by rw [← hL]; exact (Nat.log2_lt (Nat.ne_of_gt hpos)).2 hsl
      have hfb := hf.fb_le
      have hp := hf.p_eq
      have hE2 : 2 * E ≤ (L : Int) + qx ∧ (L : Int) + qx ≤ 2 * E + 1 := by omega
      generalize hsd : (qx - 2 * (E - (f.fracBits : Int))).toNat = s
      have hs1 : (s : Int) = qx - 2 * (E - f.fracBits) := by omega
      have hslo : 2 * f.fracBits ≤ L + s := by omega
      have hshi : L + s ≤ 2 * f.fracBits + 1 := by omega
      have hscale : scale sig.toNat 1 (qx - 2 * (E - f.fracBits)) = (sig.toNat * 2 ^ s, 1) := by
        rw [scale_eq]
        have : (-(qx - 2 * (E - (f.fracBits : Int)))).toNat = 0 := by omega
        rw [hsd, this]
      have hA : (sig <<< (s % 2).toUInt64).toNat = sig.toNat * 2 ^ (s % 2) := by
        apply shl_toNat sig _ (by omega)
        have : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
        have : 2 ^ (s % 2) ≤ 2 := by
          rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
        have := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_of_lt_of_le hsl ‹2 ^ f.p ≤ 2 ^ 53›)) this
        omega
      have hA54 : (sig <<< (s % 2).toUInt64).toNat < 2 ^ 54 := by
        rw [hA]
        have : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
        have : 2 ^ (s % 2) ≤ 2 := by
          rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
        have := Nat.mul_lt_mul_of_lt_of_le (Nat.lt_of_lt_of_le hsl ‹2 ^ f.p ≤ 2 ^ 53›) this
          (by decide)
        omega
      have hNA : sig.toNat * 2 ^ s = (sig <<< (s % 2).toUInt64).toNat * 4 ^ (s / 2) := by
        rw [hA, pow4, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      have hNlt : sig.toNat * 2 ^ s < 2 ^ 108 := by
        have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos s)
        rw [← Nat.pow_add] at this
        have : 2 ^ (L + 1 + s) ≤ 2 ^ 108 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hNge : 2 ^ (2 * f.fracBits) ≤ sig.toNat * 2 ^ s := by
        have := Nat.mul_le_mul_right (2 ^ s) hL1
        rw [← Nat.pow_add] at this
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hslo) this
      have hinit : SqrtInv (sig.toNat * 2 ^ s / 4 ^ (s / 2 + 27)) (0 : UInt64).toNat (0 : UInt64).toNat := by
        have : sig.toNat * 2 ^ s / 4 ^ (s / 2 + 27) = 0 := by
          apply Nat.div_eq_of_lt
          rw [hNA, Nat.pow_add, Nat.mul_comm (4 ^ (s / 2))]
          exact Nat.mul_lt_mul_of_pos_right (by rw [pow4]; exact hA54) (Nat.pow_pos (by decide))
        rw [this]; simp [SqrtInv]
      have hinv := sqrtLoop_spec _ _ _ hNA hNlt (s / 2 + 27) (Nat.le_refl _) 0 0 hinit
      generalize sqrtLoop (sig <<< (s % 2).toUInt64) (s / 2) (s / 2 + 27) 0 0 = res at hinv ⊢
      have hmb := sqrtInv_bound hinv hNlt
      obtain ⟨hpk, hex⟩ := sqrtPick_eq rm sig.toNat qx (E - f.fracBits) _ res.1 res.2 hscale hinv hmb.1
      have hge := X86Float.Ref.sqrtChoose_fst_ge rm sig.toNat qx (E - f.fracBits)
      rw [hscale, Nat.div_one, sqrt_of_inv hinv] at hge
      have hm2 : 2 ^ f.fracBits ≤ res.1.toNat := by
        false_or_by_contra; rename_i hc
        have h1 := hinv.2.1
        have : (res.1.toNat + 1) * (res.1.toNat + 1) ≤ 2 ^ f.fracBits * 2 ^ f.fracBits :=
          Nat.mul_le_mul (by omega) (by omega)
        rw [← Nat.pow_add, show f.fracBits + f.fracBits = 2 * f.fracBits by omega] at this
        omega
      have hle := sqrtPick_le rm res.1 res.2
      have hcore := roundCore_eq f hf rm false (sqrtPick rm res.1 res.2) (E - f.fracBits)
        (by rw [hpk]; have := Nat.two_pow_pos f.fracBits; omega) (by have := sqrtPick_le rm res.1 res.2; have := hmb.1; omega)
      rw [hpk] at hcore
      rw [hpk] at hle
      generalize sqrtChoose rm sig.toNat qx (E - f.fracBits) = R at hcore hex hge hle ⊢
      have htiny : decide (R.1 < 2 ^ (f.emin - (E - f.fracBits)).toNat) = false := by
        simp only [decide_eq_false_iff_not, Nat.not_lt]
        have : (f.emin - (E - f.fracBits)).toNat ≤ f.fracBits := by omega
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) this) (Nat.le_trans hm2 hge)
      have hsn := isSubnormal_of_finite hdec
      have hc1 := congrArg Prod.fst hcore
      simp only at hc1
      refine Prod.ext hc1 ?_
      simp only [htiny, Bool.and_false, hex, Spec.denormalFlag, List.any_cons, List.any_nil,
        Bool.or_false, hsn, hsub]
    · exact sqrt_fallback_eq hf a _ rfl
  · exact sqrt_fallback_eq hf a _ rfl
