/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Conv
public import IEEEFloat.Fast.U128
public import IEEEFloat.Fast.RoundP

open IEEEFloat

@[expose] public section

/-!
# Fast x87 arithmetic: the rounding kernel

The fast arithmetic operations compute a 128-bit integer `c` and an exponent
`j` such that `c · 2^j` is the exact result, or its round-to-odd compression
with at least `p + 2 = 66` bits (`roundBitsP_of_rto`), and hand them to
`rnd`.  `rnd` rounds `(-1)^neg · c · 2^j` to 64 significant bits when the
result is normal: the leading one of `c` is found with one `log2`, the
truncation `t` is one 128-bit shift, and the remainder below it is compared
with one half (`pick`, the core's rounding decision).  It declines
(`none`) for a zero `c`, for a result exponent outside `[emin, emax]`
(possible overflow, or a tiny or subnormal result) and for a truncation of
all ones (whose rounding up carries into the next binade).  `rndX` then
takes `rndW`: an exponent above `emax` gives the overflow result at once, an
exponent below that of half the smallest subnormal the rounding of a tiny
value (`rndTiny`), and the rest the reference rounding `Ref.roundBits`
with `C1` from `c` (`rndSlow`, `c1X`).  `C1` (inexact and rounded up in
magnitude) is whether the truncation was incremented.

`rnd_correct` proves a result of `rnd` equal to the reference rounding of
the exact value, with its `C1`, whenever `c` is its round-to-odd
compression (`rtoAt`) with 66 bits or an exact one: in the first case the
result is a multiple of `2^(j+2)`, so comparing the exact value with it is
comparing `c` (`rto_even`).
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

theorem emin_eq : fmt.emin = -16382 := by decide
theorem p_eq : fmt.p = 64 := rfl
theorem maxQ_eq : fmt.maxQuantumExp = 16320 := by decide

/-- x87 rounding (tininess after rounding, no exact-tiny underflow, no
flushing) is the plain reference rounding. -/
theorem roundBitsP_x87 (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) :
    roundBitsP x87Policy fmt rm neg n d k = Ref.roundBits fmt rm neg n d k := by
  unfold roundBitsP roundP
  rw [show x87Policy.flushOutput fmt = none from rfl]
  simp only [show x87Policy.tininess = .afterRounding from rfl,
    show x87Policy.exactTinyUnderflow = false from rfl, roundT, Bool.false_and, Bool.cond_false]
  rfl

theorem roundDiv_ge (rm : RoundingMode) (neg : Bool) (N D : Nat) :
    N / D ≤ (roundDiv rm neg N D).1 := by
  unfold roundDiv; cases rm <;> simp only <;> (repeat' split) <;> lia

/-- **Rounding into the normal range.**  For `0 < c` with `⌊log₂ (c · 2^j)⌋`
in `[emin, emax]` and a rounded significand below `2^64`, the reference
rounding is the normal value with that significand. -/
theorem round_normal (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) (hc : 0 < c)
    (hlo : -16382 ≤ (Nat.log2 c : Int) + j) (hhi : (Nat.log2 c : Int) + j ≤ 16383)
    (hm : (roundDiv rm neg (scale c 1 (63 - (Nat.log2 c : Int))).1
      (scale c 1 (63 - (Nat.log2 c : Int))).2).1 < 2 ^ 64) :
    Ref.round fmt rm neg c 1 j =
      (.finite neg ((Nat.log2 c : Int) + j + 16383).toNat
        ((roundDiv rm neg (scale c 1 (63 - (Nat.log2 c : Int))).1
          (scale c 1 (63 - (Nat.log2 c : Int))).2).1 - 2 ^ 63),
       { precision := (roundDiv rm neg (scale c 1 (63 - (Nat.log2 c : Int))).1
          (scale c 1 (63 - (Nat.log2 c : Int))).2).2 }) := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hc)
  obtain ⟨L, hL⟩ : ∃ L, Nat.log2 c = L := ⟨_, rfl⟩
  rw [hL] at hL1 hlo hhi hm ⊢
  have hc0 : c ≠ 0 := Nat.ne_of_gt hc
  have hE : log2 c 1 j = (L : Int) + j := by rw [log2_c c j hc, hL]
  have hQ : fmt.quantumExp ((L : Int) + j) = (L : Int) + j - 63 := by
    unfold Format.quantumExp; rw [emin_eq, Int.max_eq_left (by lia)]; rfl
  have hs : j - ((L : Int) + j - 63) = 63 - (L : Int) := by lia
  -- the rounded significand is at least `2^63`
  have hge : 2 ^ 63 ≤ (roundDiv rm neg (scale c 1 (63 - (L : Int))).1
      (scale c 1 (63 - (L : Int))).2).1 := by
    refine Nat.le_trans ?_ (roundDiv_ge rm neg _ _)
    rw [scale_eq]
    simp only [Nat.one_mul]
    by_cases h : L ≤ 63
    · rw [show (63 - (L : Int)).toNat = 63 - L by lia, show (-(63 - (L : Int))).toNat = 0 by lia,
        Nat.pow_zero, Nat.div_one]
      have := Nat.mul_le_mul_right (2 ^ (63 - L)) hL1
      rwa [← Nat.pow_add, show L + (63 - L) = 63 by lia] at this
    · rw [show (63 - (L : Int)).toNat = 0 by lia, show (-(63 - (L : Int))).toNat = L - 63 by lia,
        Nat.pow_zero, Nat.mul_one]
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2
      rw [← Nat.pow_add, show 63 + (L - 63) = L by lia]; exact hL1
  generalize hR : roundDiv rm neg (scale c 1 (63 - (L : Int))).1 (scale c 1 (63 - (L : Int))).2 = R
    at hm hge ⊢
  obtain ⟨m, ix⟩ := R
  simp only at hm hge ⊢
  unfold Ref.round
  simp only [hc0, ite_false, hE, hQ, hs, hR]
  have hne : m ≠ 2 ^ fmt.p := by rw [p_eq]; lia
  have hov : ¬ fmt.maxQuantumExp < (L : Int) + j - 63 := by rw [maxQ_eq]; lia
  have hsub : ¬ m < 2 ^ fmt.fracBits := by rw [fracBits_eq]; lia
  simp only [hne, ite_false, hov, fracBits_eq, emin_eq]
  rw [ite_eq_right (show ¬ m < 2 ^ 63 by lia)]
  have hs' : j - ((L : Int) + j - ((63 : Nat) : Int)) = 63 - (L : Int) := by lia
  simp only [hs', hR]
  have hu : (if (L : Int) + j - ((63 : Nat) : Int) < -16382 then
      decide (m < 2 ^ (-16382 - ((L : Int) + j - ((63 : Nat) : Int))).toNat) else false) = false := by
    split
    · have : (-16382 - ((L : Int) + j - ((63 : Nat) : Int))).toNat ≤ 63 := by lia
      have := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) this) hge
      simp only [decide_eq_false_iff_not]; lia
    · rfl
  rw [hu, Bool.and_false]
  congr 2
  lia

theorem roundBits_normal (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) (hc : 0 < c)
    (hlo : -16382 ≤ (Nat.log2 c : Int) + j) (hhi : (Nat.log2 c : Int) + j ≤ 16383) (m : Nat) (ix : Bool)
    (hR : roundDiv rm neg (scale c 1 (63 - (Nat.log2 c : Int))).1
      (scale c 1 (63 - (Nat.log2 c : Int))).2 = (m, ix)) (hm : m < 2 ^ 64) :
    Ref.roundBits fmt rm neg c 1 j =
      (encode (.finite neg ((Nat.log2 c : Int) + j + 16383).toNat (m - 2 ^ 63)), { precision := ix }) := by
  have := round_normal rm neg c j hc hlo hhi (by rw [hR]; exact hm)
  rw [hR] at this
  unfold Ref.roundBits
  rw [this]

/-! ## The kernel -/

/-- The upper word of a normal result of sign `neg` and exponent `E`. -/
@[inline] def hiWord (neg : Bool) (E : Int) : UInt16 :=
  (if neg then 0x8000 else 0) + (E + 16383).toNat.toUInt16

/-- Round `(-1)^neg · c · 2^j` to a normal x87 result; `none` for a zero `c`,
a result exponent outside `[emin, emax]`, and a truncation of all ones. -/
@[inline] def rnd (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) : Option (Ext × Status) :=
  if c.hi == 0 && c.lo == 0 then none else
  let L := U128.log2 c
  let E : Int := (L : Int) + j
  if E < -16382 || 16383 < E then none
  else if L ≤ 63 then
    some ((⟨c.lo <<< (63 - L).toUInt64, hiWord neg E⟩ : Ext), {})
  else
    let sh := L - 63
    let t := (U128.shr c sh).lo
    if t == 0xFFFFFFFFFFFFFFFF then none else
    let r := if sh < 64 then c.lo &&& ((1 <<< sh.toUInt64) - 1) else c.lo
    let half : UInt64 := 1 <<< (sh - 1).toUInt64
    let m := pick rm neg t (r < half) (half < r) (r == 0)
    some ((⟨m, hiWord neg E⟩ : Ext), { flags := { precision := r != 0 }, c1 := m != t })

/-- The canonical encoding of a normal value, as two words. -/
theorem mk_hiWord (neg : Bool) (E : Int) (m : Nat) (hlo : -16382 ≤ E) (hhi : E ≤ 16383)
    (hm1 : 2 ^ 63 ≤ m) (hm2 : m < 2 ^ 64) :
    (⟨m.toUInt64, hiWord neg E⟩ : Ext) =
      Ext.ofBits (ofCanon (encode (.finite neg (E + 16383).toNat (m - 2 ^ 63) : Value fmt))) := by
  apply Ext.eq_ofBits_of_toNat
  rw [encode_eq_encodeFields]
  show _ = (ofCanon (Bits.ofFields neg (E + 16383).toNat (m - 2 ^ 63) : Bits fmt)).toNat
  rw [ofCanon_ofFields_toNat _ _ _ (by lia) (by lia), Ext.toNat_mk]
  unfold hiWord
  rw [hi_toNat neg E (by lia), toNat_toUInt64_of_lt hm2,
    ite_eq_right (show ¬ ((E + 16383).toNat = 0) by lia)]
  lia

/-- The kernel's result, by cases: the exact branch and the rounding branch. -/
theorem rnd_some (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (F : Ext) (st : Status)
    (h : rnd rm neg c j = some (F, st)) :
    0 < c.toNat ∧ -16382 ≤ (Nat.log2 c.toNat : Int) + j ∧ (Nat.log2 c.toNat : Int) + j ≤ 16383 ∧
    ∃ m : Nat, 2 ^ 63 ≤ m ∧ m < 2 ^ 64 ∧
      roundDiv rm neg (scale c.toNat 1 (63 - (Nat.log2 c.toNat : Int))).1
        (scale c.toNat 1 (63 - (Nat.log2 c.toNat : Int))).2 = (m, st.flags.precision) ∧
      F = (⟨m.toUInt64, hiWord neg ((Nat.log2 c.toNat : Int) + j)⟩ : Ext) ∧
      st = { flags := { precision := st.flags.precision },
             c1 := decide ((scale c.toNat 1 (63 - (Nat.log2 c.toNat : Int))).1 <
               m * (scale c.toNat 1 (63 - (Nat.log2 c.toNat : Int))).2) } := by
  unfold rnd at h
  have hz := U128.isZero_eq c
  split at h
  · simp at h
  rename_i h0
  have hc : 0 < c.toNat := by
    rw [hz] at h0; simp at h0; lia
  simp only [U128.log2_eq] at h
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hc)
  have hL2 := @Nat.lt_log2_self c.toNat
  have hL127 : Nat.log2 c.toNat < 128 := (Nat.log2_lt (Nat.ne_of_gt hc)).2 c.toNat_lt
  obtain ⟨L, hL⟩ : ∃ L, Nat.log2 c.toNat = L := ⟨_, rfl⟩
  rw [hL] at h hL1 hL2 hL127 ⊢
  split at h
  · simp at h
  rename_i hE
  have hE1 : -16382 ≤ (L : Int) + j := by simp at hE; lia
  have hE2 : (L : Int) + j ≤ 16383 := by simp at hE; lia
  refine ⟨hc, hE1, hE2, ?_⟩
  rw [scale_eq]
  simp only [Nat.one_mul]
  split at h
  · -- exact: shift left
    rename_i hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlo : c.lo.toNat = c.toNat := U128.lo_toNat_of_lt c (by
      have : 2 ^ (L + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia)
      lia)
    rw [show (63 - (L : Int)).toNat = 63 - L by lia, show (-(63 - (L : Int))).toNat = 0 by lia,
      Nat.pow_zero, roundDiv_one]
    have hfit : c.toNat * 2 ^ (63 - L) < 2 ^ 64 := by
      have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos (63 - L))
      rw [← Nat.pow_add, show L + 1 + (63 - L) = 64 by lia] at this; exact this
    have hsh : (c.lo <<< (63 - L).toUInt64).toNat = c.toNat * 2 ^ (63 - L) := by
      rw [shl_toNat _ _ (by lia) (by rw [hlo]; exact hfit), hlo]
    refine ⟨c.toNat * 2 ^ (63 - L), ?_, hfit, rfl, ?_, ?_⟩
    · have := Nat.mul_le_mul_right (2 ^ (63 - L)) hL1
      rwa [← Nat.pow_add, show L + (63 - L) = 63 by lia] at this
    · congr 1
      apply UInt64.toNat_inj.1
      rw [hsh, toNat_toUInt64_of_lt hfit]
    · show ({} : Status) = _
      simp
  · rename_i hgt
    have hsh := (show L - 63 < 128 by lia)
    have ht : (U128.shr c (L - 63)).lo.toNat = c.toNat / 2 ^ (L - 63) := by
      rw [U128.lo_toNat_of_lt _ (by
        rw [U128.shr_toNat _ _ hsh, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
          show 64 + (L - 63) = L + 1 by lia]; exact hL2), U128.shr_toNat _ _ hsh]
    split at h
    · simp at h
    rename_i hmax
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [show (63 - (L : Int)).toNat = 0 by lia, show (-(63 - (L : Int))).toNat = L - 63 by lia,
      Nat.pow_zero, Nat.mul_one]
    -- the remainder and the half
    have hr : (if L - 63 < 64 then c.lo &&& ((1 <<< (L - 63).toUInt64) - 1) else c.lo).toNat =
        c.toNat % 2 ^ (L - 63) := by
      have hlo : c.toNat % 2 ^ 64 = c.lo.toNat := by
        unfold U128.toNat; rw [Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt c.lo.toNat_lt]
      split
      · rename_i h64
        rw [U128.mask_toNat _ _ h64, ← hlo, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by lia))]
      · rw [show L - 63 = 64 by lia, hlo]
    have hh : ((1 : UInt64) <<< (L - 63 - 1).toUInt64).toNat = 2 ^ (L - 63 - 1) :=
      two_pow_toUInt64 _ (by lia)
    have e2 : 2 ^ (L - 63) = 2 * 2 ^ (L - 63 - 1) := by rw [← Nat.pow_succ']; congr 1; lia
    generalize (if L - 63 < 64 then c.lo &&& ((1 <<< (L - 63).toUInt64) - 1) else c.lo) = r at hr ⊢
    generalize (U128.shr c (L - 63)).lo = t at ht hmax ⊢
    have ht1 : t.toNat + 1 < 2 ^ 64 := by
      have : t.toNat ≠ 2 ^ 64 - 1 := by
        intro h'; apply hmax; rw [beq_toNat, h']; rfl
      have := t.toNat_lt; lia
    have hD : 0 < 2 ^ (L - 63) := Nat.two_pow_pos _
    have hpk := pick_spec rm neg t c.toNat (2 ^ (L - 63)) hD ht ht1
    have hlt' : decide (r < (1 : UInt64) <<< (L - 63 - 1).toUInt64) =
        decide (2 * (c.toNat % 2 ^ (L - 63)) < 2 ^ (L - 63)) := by
      simp only [UInt64.lt_iff_toNat_lt, hr, hh, e2, decide_eq_decide]; lia
    have hgt' : decide ((1 : UInt64) <<< (L - 63 - 1).toUInt64 < r) =
        decide (2 ^ (L - 63) < 2 * (c.toNat % 2 ^ (L - 63))) := by
      simp only [UInt64.lt_iff_toNat_lt, hr, hh, e2, decide_eq_decide]; lia
    have hz : (r == 0) = decide (c.toNat % 2 ^ (L - 63) = 0) := by rw [beq_zero, hr]; rfl
    rw [hlt', hgt', hz]
    generalize hM : pick rm neg t (decide (2 * (c.toNat % 2 ^ (L - 63)) < 2 ^ (L - 63)))
      (decide (2 ^ (L - 63) < 2 * (c.toNat % 2 ^ (L - 63))))
      (decide (c.toNat % 2 ^ (L - 63) = 0)) = M at hpk ⊢
    have hsnd : (roundDiv rm neg c.toNat (2 ^ (L - 63))).2 = (c.toNat % 2 ^ (L - 63) != 0) := by
      unfold roundDiv; cases rm <;> rfl
    have hfloor := roundDiv_ge rm neg c.toNat (2 ^ (L - 63))
    have hle := (roundDiv_le_succ rm neg c.toNat (2 ^ (L - 63))).2
    have hq1 : 2 ^ 63 ≤ c.toNat / 2 ^ (L - 63) := by
      apply (Nat.le_div_iff_mul_le hD).2
      rw [← Nat.pow_add, show 63 + (L - 63) = L by lia]; exact hL1
    refine ⟨M.toNat, by lia, M.toNat_lt, ?_,
      by congr 1; exact (UInt64.toNat_inj.1 (toNat_toUInt64_of_lt M.toNat_lt)).symm, ?_⟩
    · apply Prod.ext
      · exact hpk.symm
      · show _ = (r != 0)
        rw [hsnd, bne_zero, hr]
    · simp only [Status.mk.injEq, true_and]
      rw [bne, beq_toNat, hpk]
      have e := Nat.div_add_mod c.toNat (2 ^ (L - 63))
      have hm := Nat.mod_lt c.toNat hD
      rw [← ht] at hfloor hle hq1 e
      generalize (roundDiv rm neg c.toNat (2 ^ (L - 63))).1 = m at hfloor hle ⊢
      rcases Nat.lt_or_ge t.toNat m with hlt | hge
      · have : m = t.toNat + 1 := by lia
        subst this
        have : c.toNat < (t.toNat + 1) * 2 ^ (L - 63) := by rw [Nat.succ_mul]; grind
        simp [this]
      · have : m = t.toNat := by lia
        subst this
        have : ¬ c.toNat < t.toNat * 2 ^ (L - 63) := by
          have : t.toNat * 2 ^ (L - 63) ≤ c.toNat := by
            have := Nat.div_mul_le_self c.toNat (2 ^ (L - 63)); rw [← ht] at this; exact this
          lia
        simp [this]

/-! ## Correctness -/

open RatPow in
theorem natDiv_lt_iff (N D m : Nat) (hD : 0 < D) : (N : Rat) / D < m ↔ N < m * D := by
  have hD' : (0 : Rat) < D := Rat.natCast_pos.mpr hD
  rw [← Rat.mul_lt_mul_right hD']
  have e1 : (N : Rat) / D * D = N := by have := Rat.ne_of_gt hD'; grind
  rw [e1, ← Rat.natCast_mul, Rat.natCast_lt_natCast]

theorem roundDiv_exact (rm : RoundingMode) (neg : Bool) (N D : Nat) (hD : 0 < D)
    (h : (roundDiv rm neg N D).2 = false) : (roundDiv rm neg N D).1 = N / D ∧ N % D = 0 := by
  have hr : N % D = 0 := by
    unfold roundDiv at h; simpa using h
  unfold roundDiv
  refine ⟨?_, hr⟩
  cases rm <;> simp only [hr] <;> (repeat' split) <;> simp_all <;> lia

open RatPow in
/-- The comparison of `C1`: the exact value against the result, by `c`. -/
theorem c1_rto (n d : Nat) (s : Int) (c : Nat) (V : Nat) (hd : 0 < d) (hc : c = rtoAt n d s)
    (h : V % 2 = 0 ∨ (scale n d s).1 % (scale n d s).2 = 0) :
    (n : Rat) / d * 2 ^ s < V ↔ c < V := by
  have hD := scale_den_pos n d s hd
  rw [← scale_val n d s hd, natDiv_lt_iff _ _ _ hD]
  rcases h with h | h
  · rw [hc]; exact (rto_even _ _ V hD h).1
  · have : c = (scale n d s).1 / (scale n d s).2 := by
      rw [hc]; unfold rtoAt; rw [rto_eq]; simp [h]
    rw [this, Nat.div_lt_iff_lt_mul hD]

open RatPow in
/-- **The kernel is the reference rounding**, with `C1`: when `c` is the
round-to-odd compression of the exact `n/d · 2^k` at quantum `2^j` with at
least 66 bits, or an exact compression, a result of `rnd` is the reference
rounding of the exact value, and its `C1` is `roundedUp` of it. -/
theorem rnd_correct (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (n d : Nat) (k : Int)
    (hd : 0 < d) (hc : c.toNat = rtoAt n d (k - j))
    (hbig : 2 ^ 65 ≤ c.toNat ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0)
    (F : Ext) (st : Status) (h : rnd rm neg c j = some (F, st)) :
    (F, st) = (Ext.ofBits (ofCanon (roundBitsP x87Policy fmt rm neg n d k).1),
      { flags := (roundBitsP x87Policy fmt rm neg n d k).2,
        c1 := roundedUp (Value.signRat neg * ((n : Rat) / d) * 2 ^ k)
          (decode (roundBitsP x87Policy fmt rm neg n d k).1)
          (roundBitsP x87Policy fmt rm neg n d k).2 }) := by
  obtain ⟨hc0, hlo, hhi, m, hm1, hm2, hR, hF, hst⟩ := rnd_some rm neg c j F st h
  rw [roundBitsP_of_rto x87Policy fmt rm neg n d c.toNat k j hd (by decide) hc hbig,
    roundBitsP_x87]
  rw [roundBits_normal rm neg c.toNat j hc0 hlo hhi m _ hR hm2]
  generalize hL : Nat.log2 c.toNat = L at hlo hhi hR hF hst
  have hL1 : 2 ^ L ≤ c.toNat := hL ▸ Nat.log2_self_le (Nat.ne_of_gt hc0)
  have hL2 : c.toNat < 2 ^ (L + 1) := hL ▸ Nat.lt_log2_self
  have hvalid : (Value.finite neg ((L : Int) + j + 16383).toNat (m - 2 ^ 63) : Value fmt).Valid := by
    show _ < fmt.maxBExp ∧ _ < 2 ^ fmt.fracBits
    rw [maxBExp_eq, fracBits_eq]; constructor <;> lia
  rw [decode_encode hvalid]
  refine Prod.ext ?_ ?_
  · simp only
    rw [hF, mk_hiWord neg _ m (by lia) (by lia) hm1 hm2]
  · simp only
    rw [hst]
    congr 1
    unfold roundedUp
    simp only
    -- the exact value and the result, in magnitude
    have hX : (0 : Rat) ≤ (n : Rat) / d * 2 ^ k := by
      have : (0 : Rat) ≤ (n : Rat) / d := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp [Rat.div_def]
        · exact Rat.le_of_lt (natDiv_pos h0 hd)
      exact Rat.mul_nonneg this (Rat.le_of_lt (two_zpow_pos k))
    have hvr : (Value.finite neg ((L : Int) + j + 16383).toNat (m - 2 ^ 63) : Value fmt).rat =
        Value.signRat neg * (((m : Nat) : Rat) * 2 ^ ((L : Int) + j - 63)) := by
      rw [rat_eq, Rat.mul_assoc]
      have e1 : (Value.finite neg ((L : Int) + j + 16383).toNat (m - 2 ^ 63) : Value fmt).sig = m := by
        show (if _ = 0 then _ else 2 ^ fmt.fracBits + _) = m
        rw [ite_eq_right (show ¬ ((L : Int) + j + 16383).toNat = 0 by lia), fracBits_eq]; lia
      have e2 : (Value.finite neg ((L : Int) + j + 16383).toNat (m - 2 ^ 63) : Value fmt).qexp =
          (L : Int) + j - 63 := by
        show ((max _ 1 : Nat) : Int) - (fmt.bias : Int) - (fmt.fracBits : Int) = _
        rw [bias_eq, fracBits_eq]; lia
      rw [e1, e2]; rfl
    have hq : (if Value.signRat neg * ((n : Rat) / d) * 2 ^ k < 0 then
        -(Value.signRat neg * ((n : Rat) / d) * 2 ^ k) else Value.signRat neg * ((n : Rat) / d) * 2 ^ k)
        = (n : Rat) / d * 2 ^ k := by
      rw [Rat.mul_assoc]; exact abs_signRat _ _ hX
    have hvq : (if (Value.finite neg ((L : Int) + j + 16383).toNat (m - 2 ^ 63) : Value fmt).rat < 0 then
        -(Value.finite neg ((L : Int) + j + 16383).toNat (m - 2 ^ 63) : Value fmt).rat
        else (Value.finite neg ((L : Int) + j + 16383).toNat (m - 2 ^ 63) : Value fmt).rat) =
        ((m : Nat) : Rat) * 2 ^ ((L : Int) + j - 63) := by
      rw [hvr]
      exact abs_signRat _ _ (Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (two_zpow_pos _)))
    simp only [hq, hvq]
    -- the kernel's comparison, as rationals
    have hk : (scale c.toNat 1 (63 - (L : Int))).1 < m * (scale c.toNat 1 (63 - (L : Int))).2 ↔
        (c.toNat : Rat) < ((m : Nat) : Rat) * 2 ^ ((L : Int) - 63) := by
      have hD := scale_den_pos c.toNat 1 (63 - (L : Int)) Nat.one_pos
      rw [← natDiv_lt_iff _ _ _ hD, scale_val _ _ _ Nat.one_pos]
      have hpos := two_zpow_pos ((L : Int) - 63)
      have e3 : ((c.toNat : Nat) : Rat) / ((1 : Nat) : Rat) * 2 ^ (63 - (L : Int)) =
          (c.toNat : Rat) / 2 ^ ((L : Int) - 63) := by
        rw [show (63 - (L : Int)) = -((L : Int) - 63) by lia, Rat.zpow_neg, Rat.div_def, Rat.div_def, show ((1 : Nat) : Rat)⁻¹ = 1 by decide +kernel, Rat.mul_one]
      rw [e3]
      constructor
      · intro hlt
        have := Rat.mul_lt_mul_of_pos_right hlt hpos
        rwa [Rat.div_mul_cancel (Rat.ne_of_gt hpos)] at this
      · intro hlt
        have := Rat.mul_lt_mul_of_pos_right hlt (Rat.inv_pos.2 hpos)
        rwa [← Rat.div_def, ← Rat.div_def, Rat.mul_div_cancel (Rat.ne_of_gt hpos)] at this
    by_cases hix : st.flags.precision = true
    · rw [hix, Bool.true_and, decide_eq_decide, hk]
      have e1 : (n : Rat) / d * 2 ^ k = ((n : Rat) / d * 2 ^ (k - j)) * 2 ^ j := by
        rw [Rat.mul_assoc, ← two_zpow_add]; congr 2; lia
      have e2 : ((m : Nat) : Rat) * 2 ^ ((L : Int) + j - 63) =
          (((m : Nat) : Rat) * 2 ^ ((L : Int) - 63)) * 2 ^ j := by
        rw [Rat.mul_assoc, ← two_zpow_add]; congr 2; lia
      rw [e1, e2, mul_zpow_lt_iff]
      rcases hbig with hb | hb
      · -- 66 bits: the result is an even multiple of `2^j`
        have hL65 : 65 ≤ L := by
          rw [← hL]; exact (Nat.le_log2 (Nat.ne_of_gt hc0)).2 hb
        have hV : ((m : Nat) : Rat) * 2 ^ ((L : Int) - 63) = ((m * 2 ^ (L - 63) : Nat) : Rat) := by
          rw [Rat.natCast_mul, ← two_zpow_toNat (by lia : (0 : Int) ≤ (L : Int) - 63)]
          congr 3; lia
        have hev : (m * 2 ^ (L - 63)) % 2 = 0 := by
          rw [show L - 63 = (L - 64) + 1 by lia, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
        rw [hV, c1_rto n d (k - j) c.toNat _ hd hc (Or.inl hev), Rat.natCast_lt_natCast]
      · have hD := scale_den_pos n d (k - j) hd
        have hex : (n : Rat) / d * 2 ^ (k - j) = (c.toNat : Rat) := by
          rw [← scale_val n d (k - j) hd]
          have : c.toNat = (scale n d (k - j)).1 / (scale n d (k - j)).2 := by
            rw [hc]; unfold rtoAt; rw [rto_eq]; simp [hb]
          rw [this]
          have hdv := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hb)
          have hD' : (0 : Rat) < (scale n d (k - j)).2 := Rat.natCast_pos.mpr hD
          conv => lhs; rw [← hdv]
          rw [Rat.natCast_mul, Rat.mul_div_cancel (Rat.ne_of_gt hD')]
        rw [hex]
    · have hf : st.flags.precision = false := by simpa using hix
      rw [hf, Bool.false_and, decide_eq_false_iff_not]
      have hD := scale_den_pos c.toNat 1 (63 - (L : Int)) Nat.one_pos
      have := roundDiv_exact rm neg _ _ hD (by rw [hR]; exact hf)
      rw [hR] at this
      obtain ⟨h1, h2⟩ := this
      simp only at h1
      rw [h1, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)]; exact Nat.lt_irrefl _

/-! ## Results outside the normal range

`rndX` takes `rnd`'s result when there is one, and otherwise (a tiny or
subnormal result, an overflow, a carry into the next binade) the
reference rounding of the compression itself, `Ref.roundBits` of
`c · 2^j`: integer arithmetic on numbers of at most 128 bits shifted by
the distance to the result's quantum.  `C1` compares the result with `c`
(`c1X`): when `c` has at least 66 bits its quantum is at least two below
the result's, or the result is coarser than `2^(j+64)` and below
`(c - 1) · 2^j`; otherwise `c` is exact. -/

/-- `C1` of a result `R` of rounding a value whose round-to-odd compression
at quantum `2^j` is `c`. -/
def c1X (c : U128) (j : Int) (R : Bits fmt × Flags) : Bool :=
  R.2.precision &&
    match decode R.1 with
    | .inf _ => true
    | .finite .. =>
      if 2 ^ 65 ≤ c.toNat then
        (if j < (decode R.1).qexp then
          decide (c.toNat < (decode R.1).sig * 2 ^ ((decode R.1).qexp - j).toNat) else false)
      else if j ≤ (decode R.1).qexp then
        decide (c.toNat < (decode R.1).sig * 2 ^ ((decode R.1).qexp - j).toNat)
      else decide (c.toNat * 2 ^ (j - (decode R.1).qexp).toNat < (decode R.1).sig)
    | .nan .. => false

/-- The reference rounding of `(-1)^neg · c · 2^j`, with `C1`. -/
@[noinline] def rndSlow (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) : Ext × Status :=
  let R := Ref.roundBits fmt rm neg c.toNat 1 j
  (Ext.ofBits (ofCanon R.1), { flags := R.2, c1 := c1X c j R })

/-! ### Overflow and tiny results without the generic rounding -/

/-- **Overflow.**  A value of exponent above `emax` rounds to the overflow
result whatever the carry. -/
theorem round_over (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) (hc : 0 < c)
    (hE : 16384 ≤ (Nat.log2 c : Int) + j) :
    Ref.round fmt rm neg c 1 j = (overflowValue fmt rm neg, { overflow := true, precision := true }) := by
  have hc0 : c ≠ 0 := Nat.ne_of_gt hc
  have hQ : fmt.quantumExp ((Nat.log2 c : Int) + j) = (Nat.log2 c : Int) + j - 63 := by
    unfold Format.quantumExp; rw [emin_eq, Int.max_eq_left (by lia)]; rfl
  unfold Ref.round
  simp only [hc0, ite_false, log2_c c j hc, hQ]
  generalize roundDiv rm neg _ _ = R
  obtain ⟨m, ix⟩ := R
  simp only
  split
  · rw [ite_eq_left (by rw [maxQ_eq]; lia)]
  · rw [ite_eq_left (by rw [maxQ_eq]; lia)]

theorem scale_div_lt (c : Nat) (L : Nat) (s : Int) (B : Nat) (hc : c < 2 ^ (L + 1))
    (h : (L : Int) + 1 + s ≤ B) :
    (scale c 1 s).1 / (scale c 1 s).2 < 2 ^ B := by
  rw [scale_eq, Nat.one_mul]
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
  rw [← Nat.pow_add]
  calc c * 2 ^ s.toNat < 2 ^ (L + 1) * 2 ^ s.toNat :=
        Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos _)
    _ = 2 ^ (L + 1 + s.toNat) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ (B + (-s).toNat) := Nat.pow_le_pow_right (by decide) (by lia)

/-- **Tiny results.**  A value of exponent at most `emin - 3` rounds at the
subnormal quantum `2^-16445` to a significand below `2^63`, tiny. -/
theorem round_tiny (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) (hc : 0 < c)
    (hE : (Nat.log2 c : Int) + j ≤ -16385) (m : Nat) (ix : Bool)
    (hR : roundDiv rm neg (scale c 1 (j + 16445)).1 (scale c 1 (j + 16445)).2 = (m, ix)) :
    Ref.round fmt rm neg c 1 j = (.finite neg 0 m, { precision := ix, underflow := ix }) := by
  have hc0 : c ≠ 0 := Nat.ne_of_gt hc
  have hL2 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
  obtain ⟨L, hL⟩ : ∃ L, Nat.log2 c = L := ⟨_, rfl⟩
  rw [hL] at hE hL2
  have hQ : fmt.quantumExp ((L : Int) + j) = -16445 := by
    unfold Format.quantumExp; rw [emin_eq, Int.max_eq_right (by lia)]; rfl
  have hm : m < 2 ^ 62 := by
    have h1 := scale_div_lt c L (j + 16445) 61 hL2 (by lia)
    have h2 := (roundDiv_le_succ rm neg (scale c 1 (j + 16445)).1 (scale c 1 (j + 16445)).2).2
    rw [hR] at h2
    have : (2 : Nat) ^ 62 = 2 * 2 ^ 61 := by decide
    simp only at h2; lia
  have hu : (roundDiv rm neg (scale c 1 (63 - (L : Int))).1 (scale c 1 (63 - (L : Int))).2).1 ≤ 2 ^ 64 := by
    have h1 := scale_div_lt c L (63 - (L : Int)) 64 hL2 (by lia)
    have h2 := (roundDiv_le_succ rm neg (scale c 1 (63 - (L : Int))).1 (scale c 1 (63 - (L : Int))).2).2
    lia
  have hne : ¬ m = 2 ^ fmt.p := by
    rw [p_eq]; exact Nat.ne_of_lt (Nat.lt_trans hm (by decide))
  have hov : ¬ fmt.maxQuantumExp < -16445 := by rw [maxQ_eq]; decide
  have hsub : m < 2 ^ fmt.fracBits := by rw [fracBits_eq]; exact Nat.lt_trans hm (by decide)
  have htiny : (L : Int) + j - (fmt.fracBits : Int) < fmt.emin := by rw [fracBits_eq, emin_eq]; lia
  have hsh : j - ((L : Int) + j - (fmt.fracBits : Int)) = 63 - (L : Int) := by rw [fracBits_eq]; lia
  have h66 : (2 : Nat) ^ 64 < 2 ^ (fmt.emin - ((L : Int) + j - (fmt.fracBits : Int))).toNat := by
    rw [emin_eq, fracBits_eq]; exact Nat.pow_lt_pow_right (by decide) (by lia)
  unfold Ref.round
  simp only [hc0, ite_false, log2_c c j hc, hL, hQ]
  rw [show j - -16445 = j + 16445 by lia, hR]
  simp only [hne, ite_false, hov, hsub, ite_true, htiny, hsh]
  rw [decide_eq_true (Nat.lt_of_le_of_lt hu h66), Bool.and_true]

/-- The x87 encoding of the overflow result, as two words. -/
@[inline] def ovInf (rm : RoundingMode) (neg : Bool) : Bool :=
  match rm with
  | .nearestEven | .nearestAway => true
  | .towardZero | .odd => false
  | .up => !neg
  | .down => neg

@[inline] def ovW (rm : RoundingMode) (neg : Bool) : Ext :=
  if ovInf rm neg then (⟨0x8000000000000000, if neg then 0xFFFF else 0x7FFF⟩ : Ext)
  else (⟨0xFFFFFFFFFFFFFFFF, if neg then 0xFFFE else 0x7FFE⟩ : Ext)

theorem ovW_eq (rm : RoundingMode) (neg : Bool) :
    ovW rm neg = Ext.ofBits (ofCanon (encode (overflowValue fmt rm neg))) := by
  apply Ext.eq_ofBits_of_toNat
  rw [encode_eq_encodeFields]
  cases rm <;> cases neg <;>
    simp only [overflowValue, Value.maxFinite, encodeFields, ovW, ovInf, maxBExp_eq, fracBits_eq,
      ite_true, ite_false, Bool.not_true, Bool.not_false, Bool.false_eq_true] <;>
    rw [ofCanon_ofFields_toNat _ _ _ (by decide) (by decide), Ext.toNat_mk] <;> rfl

theorem decode_overflowValue (rm : RoundingMode) (neg : Bool) :
    decode (encode (overflowValue fmt rm neg)) = overflowValue fmt rm neg :=
  decode_encode (by cases rm <;> cases neg <;> decide)

theorem c1X_over (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (hc : 0 < c.toNat)
    (hE : 16384 ≤ (Nat.log2 c.toNat : Int) + j) :
    c1X c j (encode (overflowValue fmt rm neg), { overflow := true, precision := true }) =
      ovInf rm neg := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hc)
  obtain ⟨L, hL⟩ : ∃ L, Nat.log2 c.toNat = L := ⟨_, rfl⟩
  rw [hL] at hE hL1
  have hL127 : L < 128 := by
    rw [← hL]; exact (Nat.log2_lt (Nat.ne_of_gt hc)).2 c.toNat_lt
  unfold c1X
  rw [decode_overflowValue]
  have hmax : ∀ s, (match (Value.maxFinite fmt s : Value fmt) with
      | .inf _ => true
      | .finite .. =>
        if 2 ^ 65 ≤ c.toNat then
          (if j < (Value.maxFinite fmt s).qexp then
            decide (c.toNat < (Value.maxFinite fmt s).sig * 2 ^ ((Value.maxFinite fmt s).qexp - j).toNat)
            else false)
        else if j ≤ (Value.maxFinite fmt s).qexp then
          decide (c.toNat < (Value.maxFinite fmt s).sig * 2 ^ ((Value.maxFinite fmt s).qexp - j).toNat)
        else decide (c.toNat * 2 ^ (j - (Value.maxFinite fmt s).qexp).toNat < (Value.maxFinite fmt s).sig)
      | .nan .. => false) = false := by
    intro s
    have hs : (Value.maxFinite fmt s).sig = 2 ^ 64 - 1 := by cases s <;> rfl
    have hq : (Value.maxFinite fmt s).qexp = 16320 := by
      show ((max (fmt.maxBExp - 1) 1 : Nat) : Int) - (fmt.bias : Int) - (fmt.fracBits : Int) = 16320
      rw [maxBExp_eq, bias_eq, fracBits_eq]; decide
    show (if 2 ^ 65 ≤ c.toNat then _ else _) = false
    rw [hs, hq]
    have hlt : j ≤ 16320 → (2 ^ 64 - 1) * 2 ^ (16320 - j).toNat < 2 ^ L := by
      intro hj
      calc (2 ^ 64 - 1) * 2 ^ (16320 - j).toNat < 2 ^ 64 * 2 ^ (16320 - j).toNat :=
            Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
        _ = 2 ^ (64 + (16320 - j).toNat) := by rw [Nat.pow_add]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by lia)
    have hge : 2 ^ 64 - 1 < c.toNat * 2 ^ (j - 16320).toNat := by
      calc 2 ^ 64 - 1 < 2 ^ 64 := by decide
        _ ≤ 2 ^ (L + (j - 16320).toNat) := Nat.pow_le_pow_right (by decide) (by lia)
        _ = 2 ^ L * 2 ^ (j - 16320).toNat := by rw [Nat.pow_add]
        _ ≤ c.toNat * 2 ^ (j - 16320).toNat := Nat.mul_le_mul_right _ hL1
    split
    · split
      · rename_i hj; have := hlt (by lia); simp only [decide_eq_false_iff_not]; lia
      · rfl
    · split
      · rename_i hj; have := hlt hj; simp only [decide_eq_false_iff_not]; lia
      · simp only [decide_eq_false_iff_not]; lia
  cases rm <;> cases neg <;> simp only [overflowValue, ovInf, Bool.true_and, ite_true, ite_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true] <;> first | rfl | exact hmax _

/-- The tiny branch: `c · 2^j` (exponent at most `emin - 3`) at the subnormal
quantum, `c` first compressed to below `2^63` when it is longer. -/
@[inline] def rndTiny (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (L : Nat) : Ext × Status :=
  let sh : Int := -16445 - j
  let a : Nat := if 63 ≤ L then L - 62 else 0
  let r := shiftRoundInt rm neg (U128.shrSticky c a).lo (sh - a)
  let t : UInt64 := if sh < 128 then (U128.shr c sh.toNat).lo else 0
  ((⟨r.1, if neg then 0x8000 else 0⟩ : Ext),
    { flags := { precision := r.2, underflow := r.2 }, c1 := r.2 && decide (t < r.1) })

theorem tiny_lt (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) (_hc : 0 < c)
    (hE : (Nat.log2 c : Int) + j ≤ -16385) :
    (roundDiv rm neg (scale c 1 (j + 16445)).1 (scale c 1 (j + 16445)).2).1 < 2 ^ 62 := by
  have hL2 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
  have h1 := scale_div_lt c (Nat.log2 c) (j + 16445) 61 hL2 (by lia)
  have h2 := (roundDiv_le_succ rm neg (scale c 1 (j + 16445)).1 (scale c 1 (j + 16445)).2).2
  have : (2 : Nat) ^ 62 = 2 * 2 ^ 61 := by decide
  lia

theorem mk_sub (neg : Bool) (M : UInt64) (hM : M.toNat < 2 ^ 63) :
    (⟨M, if neg then 0x8000 else 0⟩ : Ext) = Ext.ofBits (ofCanon (encode (.finite neg 0 M.toNat : Value fmt))) := by
  apply Ext.eq_ofBits_of_toNat
  rw [encode_eq_encodeFields]
  show _ = (ofCanon (Bits.ofFields neg 0 M.toNat : Bits fmt)).toNat
  rw [ofCanon_ofFields_toNat _ _ _ (by decide) hM, Ext.toNat_mk]
  cases neg <;> simp

theorem qexp_sub (neg : Bool) (m : Nat) : (Value.finite neg 0 m : Value fmt).qexp = -16445 := by
  show ((max 0 1 : Nat) : Int) - (fmt.bias : Int) - (fmt.fracBits : Int) = _
  rw [bias_eq, fracBits_eq]; decide

/-- The tiny branch's significand and inexactness are the reference ones. -/
theorem rndTiny_r (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (hc : 0 < c.toNat)
    (hE : (Nat.log2 c.toNat : Int) + j ≤ -16385) :
    roundDiv rm neg (scale c.toNat 1 (j + 16445)).1 (scale c.toNat 1 (j + 16445)).2 =
      ((shiftRoundInt rm neg (U128.shrSticky c (if 63 ≤ Nat.log2 c.toNat then Nat.log2 c.toNat - 62 else 0)).lo
          (-16445 - j - ((if 63 ≤ Nat.log2 c.toNat then Nat.log2 c.toNat - 62 else 0 : Nat) : Int))).1.toNat,
        (shiftRoundInt rm neg (U128.shrSticky c (if 63 ≤ Nat.log2 c.toNat then Nat.log2 c.toNat - 62 else 0)).lo
          (-16445 - j - ((if 63 ≤ Nat.log2 c.toNat then Nat.log2 c.toNat - 62 else 0 : Nat) : Int))).2) := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hc)
  have hL2 : c.toNat < 2 ^ (Nat.log2 c.toNat + 1) := Nat.lt_log2_self
  obtain ⟨L, hL⟩ : ∃ L, Nat.log2 c.toNat = L := ⟨_, rfl⟩
  rw [hL] at hE hL1 hL2 ⊢
  by_cases h63 : 63 ≤ L
  · rw [ite_eq_left h63]
    have hD : 0 < 2 ^ (L - 62) := Nat.two_pow_pos _
    have hq1 : 2 ^ 62 ≤ c.toNat / 2 ^ (L - 62) := (Nat.le_div_iff_mul_le hD).2 (by
      rw [← Nat.pow_add, show 62 + (L - 62) = L by lia]; exact hL1)
    have hq2 : c.toNat / 2 ^ (L - 62) < 2 ^ 63 := (Nat.div_lt_iff_lt_mul hD).2 (by
      rw [← Nat.pow_add, show 63 + (L - 62) = L + 1 by lia]; exact hL2)
    have hst := U128.shrSticky_toNat c (L - 62)
    have hrto : 0 < rto c.toNat (2 ^ (L - 62)) ∧ rto c.toNat (2 ^ (L - 62)) < 2 ^ 63 := by
      rw [rto_eq]
      have e63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
      have e62 : (2 : Nat) ^ 62 = 4611686018427387904 := by decide
      split
      · lia
      · rename_i hn
        constructor
        · lia
        · false_or_by_contra
          have : c.toNat / 2 ^ (L - 62) = 9223372036854775807 := by lia
          rw [this] at hn; simp at hn
    have hlo : (U128.shrSticky c (L - 62)).lo.toNat = rto c.toNat (2 ^ (L - 62)) := by
      rw [U128.lo_toNat_of_lt _ (by rw [hst]; exact Nat.lt_trans hrto.2 (by decide)), hst]
    have hsp := shiftRoundInt_spec rm neg (U128.shrSticky c (L - 62)).lo (-16445 - j - ((L - 62 : Nat) : Int))
      (by rw [hlo]; exact hrto.1) (by rw [hlo]; exact hrto.2) (fun h => absurd h (by lia))
    rw [← hsp, scale_eq, scale_eq, hlo]
    simp only [Nat.one_mul]
    rw [show (j + 16445).toNat = 0 by lia, show (-(-16445 - j - ((L - 62 : Nat) : Int))).toNat = 0 by lia,
      Nat.pow_zero, Nat.mul_one, Nat.mul_one,
      show (-(j + 16445)).toNat = (L - 62) + (-(-(-16445 - j - ((L - 62 : Nat) : Int)))).toNat by lia,
      Nat.pow_add, roundDiv_compress rm neg c.toNat (2 ^ (L - 62)) _ hD (by lia)]
  · rw [ite_eq_right h63]
    have hc63 : c.toNat < 2 ^ 63 := Nat.lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by decide) (by lia))
    have hst : (U128.shrSticky c 0).toNat = c.toNat := by
      rw [U128.shrSticky_toNat, Nat.pow_zero, rto_eq]; simp [Nat.mod_one]
    have hlo : (U128.shrSticky c 0).lo.toNat = c.toNat := by
      rw [U128.lo_toNat_of_lt _ (by rw [hst]; exact Nat.lt_trans hc63 (by decide)), hst]
    have hsp := shiftRoundInt_spec rm neg (U128.shrSticky c 0).lo (-16445 - j - ((0 : Nat) : Int))
      (by rw [hlo]; exact hc) (by rw [hlo]; exact hc63) (fun h => by
        rw [hlo]
        calc c.toNat * 2 ^ (-(-16445 - j - ((0 : Nat) : Int))).toNat
            < 2 ^ (L + 1) * 2 ^ (-(-16445 - j - ((0 : Nat) : Int))).toNat :=
              Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
          _ = 2 ^ (L + 1 + (-(-16445 - j - ((0 : Nat) : Int))).toNat) := (Nat.pow_add _ _ _).symm
          _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia))
    rw [← hsp, hlo, show -(-16445 - j - ((0 : Nat) : Int)) = j + 16445 by lia]

theorem tiny_t (c : U128) (j : Int) (_hc : 0 < c.toNat) (hE : (Nat.log2 c.toNat : Int) + j ≤ -16385) :
    (if -16445 - j < 128 then (U128.shr c (-16445 - j).toNat).lo else 0).toNat =
      c.toNat / 2 ^ (-16445 - j).toNat := by
  have hL2 : c.toNat < 2 ^ (Nat.log2 c.toNat + 1) := Nat.lt_log2_self
  split
  · rename_i h
    have hd : (-16445 - j).toNat < 128 := by lia
    rw [U128.lo_toNat_of_lt _ (by
      rw [U128.shr_toNat _ _ hd]
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by decide) (by lia))), U128.shr_toNat _ _ hd]
  · rename_i h
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le c.toNat_lt (Nat.pow_le_pow_right (by decide) (by lia)))]
    rfl

/-- Round `(-1)^neg · c · 2^j` (`0 < c`) outside the normal path: the
overflow result, the tiny branch, or the reference rounding. -/
@[noinline] def rndW (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) : Ext × Status :=
  let L := U128.log2 c
  let E : Int := (L : Int) + j
  if 16384 ≤ E then
    (ovW rm neg, { flags := { overflow := true, precision := true }, c1 := ovInf rm neg })
  else if E ≤ -16385 then rndTiny rm neg c j L
  else rndSlow rm neg c j

theorem roundBits_of (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int) (v : Value fmt) (fl : Flags)
    (h : Ref.round fmt rm neg c 1 j = (v, fl)) : Ref.roundBits fmt rm neg c 1 j = (encode v, fl) := by
  unfold Ref.roundBits
  rw [h]
theorem c1X_tiny (neg : Bool) (c : U128) (j : Int) (hc : 0 < c.toNat)
    (hE' : (Nat.log2 c.toNat : Int) + j ≤ -16385) (M : UInt64) (ix : Bool) {rm : RoundingMode}
    (hr : roundDiv rm neg (scale c.toNat 1 (j + 16445)).1 (scale c.toNat 1 (j + 16445)).2 = (M.toNat, ix))
    (hM : M.toNat < 2 ^ 63) :
    (ix && decide ((if -16445 - j < 128 then (U128.shr c (-16445 - j).toNat).lo else 0) < M)) =
      c1X c j (encode (.finite neg 0 M.toNat : Value fmt), { precision := ix, underflow := ix }) := by
  have hv : (Value.finite neg 0 M.toNat : Value fmt).Valid := by
    show _ < fmt.maxBExp ∧ _ < 2 ^ fmt.fracBits
    rw [maxBExp_eq, fracBits_eq]; exact ⟨by decide, hM⟩
  unfold c1X
  rw [decode_encode hv]
  have hsig : (Value.finite neg 0 M.toNat : Value fmt).sig = M.toNat := ite_eq_left rfl
  simp only [hsig, qexp_sub]
  cases hix : ix
  · simp only [Bool.false_and]
  · have hj : j < -16445 := by
      false_or_by_contra; rename_i hj
      rw [scale_eq, show (-(j + 16445)).toNat = 0 by lia, Nat.pow_zero, Nat.mul_one,
        roundDiv_one] at hr
      simp only [Prod.mk.injEq] at hr
      rw [hix] at hr; exact Bool.noConfusion hr.2.symm
    have ht : decide ((if -16445 - j < 128 then (U128.shr c (-16445 - j).toNat).lo else 0) < M) =
        decide (c.toNat < M.toNat * 2 ^ (-16445 - j).toNat) := by
      rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, tiny_t c j hc hE',
        Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    simp only [Bool.true_and, ht]
    split <;> simp [Int.le_of_lt hj]

theorem rndSlow_of (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (v : Value fmt) (fl : Flags)
    (h : Ref.round fmt rm neg c.toNat 1 j = (v, fl)) :
    rndSlow rm neg c j = (Ext.ofBits (ofCanon (encode v)), { flags := fl, c1 := c1X c j (encode v, fl) }) := by
  unfold rndSlow
  rw [roundBits_of rm neg c.toNat j v fl h]

theorem rndW_eq (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (hc : 0 < c.toNat) :
    rndW rm neg c j = rndSlow rm neg c j := by
  unfold rndW
  simp only [U128.log2_eq]
  by_cases hE : 16384 ≤ (Nat.log2 c.toNat : Int) + j
  · rw [ite_eq_left hE]
    rw [rndSlow_of rm neg c j _ _ (round_over rm neg c.toNat j hc hE), c1X_over rm neg c j hc hE, ovW_eq]
  rw [ite_eq_right hE]
  by_cases hE' : (Nat.log2 c.toNat : Int) + j ≤ -16385
  · rw [ite_eq_left hE']
    have hr := rndTiny_r rm neg c j hc hE'
    have hlt := tiny_lt rm neg c.toNat j hc hE'
    unfold rndTiny
    simp only
    generalize shiftRoundInt rm neg _ _ = r at hr ⊢
    obtain ⟨M, ix⟩ := r
    simp only at hr ⊢
    rw [hr] at hlt
    simp only at hlt
    rw [rndSlow_of rm neg c j _ _ (round_tiny rm neg c.toNat j hc hE' M.toNat ix hr)]
    have hM : M.toNat < 2 ^ 63 := Nat.lt_trans hlt (by decide)
    have hv : (Value.finite neg 0 M.toNat : Value fmt).Valid := by
      show _ < fmt.maxBExp ∧ _ < 2 ^ fmt.fracBits
      rw [maxBExp_eq, fracBits_eq]; exact ⟨by decide, hM⟩
    refine Prod.ext ?_ ?_
    · simp only
      rw [mk_sub neg M hM]
    · simp only
      congr 1
      exact c1X_tiny neg c j hc hE' M ix hr hM
  rw [ite_eq_right hE']

/-- Round `(-1)^neg · c · 2^j`, any result; `none` for a zero `c`. -/
@[inline] def rndX (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) : Option (Ext × Status) :=
  match rnd rm neg c j with
  | some r => some r
  | none => if c.hi == 0 && c.lo == 0 then none else some (rndW rm neg c j)

theorem rndX_pos (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (r : Ext × Status)
    (h : rndX rm neg c j = some r) : 0 < c.toNat := by
  unfold rndX at h
  split at h
  · rename_i r' hr; exact (rnd_some rm neg c j r'.1 r'.2 hr).1
  · split at h
    · cases h
    · rename_i hz
      rw [U128.isZero_eq] at hz
      simp at hz; lia

open RatPow in
theorem natCast_zpow_lt (a b : Nat) (z : Int) : (a : Rat) * 2 ^ z < (b : Rat) * 2 ^ z ↔ a < b := by
  rw [mul_zpow_lt_iff, Rat.natCast_lt_natCast]

open RatPow in
/-- **`C1` by the compression.** -/
theorem c1X_eq (neg : Bool) (c : U128) (j : Int) (n d : Nat) (k : Int) (hd : 0 < d)
    (hc : c.toNat = rtoAt n d (k - j))
    (hbig : 2 ^ 65 ≤ c.toNat ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0)
    (R : Bits fmt × Flags) :
    c1X c j R = roundedUp (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) (decode R.1) R.2 := by
  unfold c1X roundedUp
  congr 1
  have hv := decode_valid R.1
  generalize decode R.1 = v at hv
  cases v with
  | inf => rfl
  | nan => rfl
  | finite s be m =>
    simp only
    have hX : (0 : Rat) ≤ (n : Rat) / d * 2 ^ k := by
      have : (0 : Rat) ≤ (n : Rat) / d := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp [Rat.div_def]
        · exact Rat.le_of_lt (natDiv_pos h0 hd)
      exact Rat.mul_nonneg this (Rat.le_of_lt (two_zpow_pos k))
    have hq : (if Value.signRat neg * ((n : Rat) / d) * 2 ^ k < 0 then
        -(Value.signRat neg * ((n : Rat) / d) * 2 ^ k) else Value.signRat neg * ((n : Rat) / d) * 2 ^ k)
        = (n : Rat) / d * 2 ^ k := by
      rw [Rat.mul_assoc]; exact abs_signRat _ _ hX
    generalize hS : (Value.finite s be m : Value fmt).sig = S
    generalize hQ : (Value.finite s be m : Value fmt).qexp = Q
    have hvr : (if (Value.finite s be m : Value fmt).rat < 0 then -(Value.finite s be m : Value fmt).rat
        else (Value.finite s be m : Value fmt).rat) = (S : Rat) * 2 ^ Q := by
      rw [rat_eq, Rat.mul_assoc, hS, hQ]
      exact abs_signRat _ _ (Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (two_zpow_pos _)))
    rw [hq, hvr]
    have hS64 : S < 2 ^ 64 := by
      rw [← hS]
      obtain ⟨-, hm⟩ := hv
      show (if be = 0 then m else 2 ^ fmt.fracBits + m) < 2 ^ 64
      rw [fracBits_eq] at hm ⊢; split <;> lia
    -- the exact value at quantum `2^j`
    have hx : (n : Rat) / d * 2 ^ k = ((n : Rat) / d * 2 ^ (k - j)) * 2 ^ j := by
      rw [Rat.mul_assoc, ← two_zpow_add]; congr 2; lia
    rw [hx]
    by_cases hb : 2 ^ 65 ≤ c.toNat
    · simp only [hb, ite_true]
      by_cases hjq : j < Q
      · simp only [hjq, ite_true]
        have hY : (S : Rat) * 2 ^ Q = ((S * 2 ^ (Q - j).toNat : Nat) : Rat) * 2 ^ j := by
          rw [Rat.natCast_mul, two_zpow_toNat (by lia), Rat.mul_assoc, ← two_zpow_add]
          congr 2; lia
        rw [hY, decide_eq_decide, mul_zpow_lt_iff, c1_rto n d (k - j) c.toNat _ hd hc (Or.inl (by
          rw [show (Q - j).toNat = ((Q - j).toNat - 1) + 1 by lia, Nat.pow_succ, ← Nat.mul_assoc]
          exact Nat.mul_mod_left _ _))]
      · simp only [hjq, ite_false]
        -- the result is below `2^64 · 2^Q ≤ 2^64 · 2^j ≤ (c - 1) · 2^j`, at most the exact value
        have hfl : ((c.toNat - 1 : Nat) : Rat) ≤ (n : Rat) / d * 2 ^ (k - j) := by
          have hD := scale_den_pos n d (k - j) hd
          rw [← scale_val n d (k - j) hd]
          have h1 := rto_le (scale n d (k - j)).1 (scale n d (k - j)).2 hD
          unfold rtoAt at hc
          have h2 : c.toNat - 1 ≤ (scale n d (k - j)).1 / (scale n d (k - j)).2 := by lia
          have h3 : (((scale n d (k - j)).1 / (scale n d (k - j)).2 : Nat) : Rat) ≤
              ((scale n d (k - j)).1 : Rat) / (scale n d (k - j)).2 := by
            apply Rat.not_lt.1
            intro hl
            rw [natDiv_lt_iff _ _ _ hD] at hl
            have := Nat.div_mul_le_self (scale n d (k - j)).1 (scale n d (k - j)).2
            lia
          exact Rat.le_trans (by exact_mod_cast h2) h3
        have hY : (S : Rat) * 2 ^ Q < ((c.toNat - 1 : Nat) : Rat) * 2 ^ j := by
          have e1 : (S : Rat) * 2 ^ Q < ((2 ^ 64 : Nat) : Rat) * 2 ^ Q :=
            (natCast_zpow_lt _ _ _).2 hS64
          have e2 : ((2 ^ 64 : Nat) : Rat) * 2 ^ Q ≤ ((2 ^ 64 : Nat) : Rat) * 2 ^ j := by
            apply Rat.mul_le_mul_of_nonneg_left _ (by exact_mod_cast Nat.zero_le _)
            have : (2 : Rat) ^ j = 2 ^ Q * 2 ^ (j - Q) := by rw [← two_zpow_add]; congr 1; lia
            rw [this]
            have h1 : (1 : Rat) ≤ 2 ^ (j - Q) := by
              rw [← two_zpow_toNat (by lia)]; exact_mod_cast Nat.one_le_two_pow
            have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (two_zpow_pos Q))
            rwa [Rat.mul_one] at this
          have e3 : ((2 ^ 64 : Nat) : Rat) * 2 ^ j ≤ ((c.toNat - 1 : Nat) : Rat) * 2 ^ j := by
            apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (two_zpow_pos j))
            exact_mod_cast (show 2 ^ 64 ≤ c.toNat - 1 by lia)
          have e4 := Rat.le_trans e2 e3
          grind
        have := Rat.mul_le_mul_of_nonneg_right hfl (Rat.le_of_lt (two_zpow_pos j))
        symm
        simp only [decide_eq_false_iff_not]
        intro hlt
        grind
    · simp only [hb, ite_false]
      have hex := hbig.resolve_left hb
      have hxc : (n : Rat) / d * 2 ^ (k - j) = (c.toNat : Rat) := by
        have hD := scale_den_pos n d (k - j) hd
        rw [← scale_val n d (k - j) hd]
        have : c.toNat = (scale n d (k - j)).1 / (scale n d (k - j)).2 := by
          rw [hc]; unfold rtoAt; rw [rto_eq]; simp [hex]
        obtain ⟨q, hq'⟩ := Nat.dvd_of_mod_eq_zero hex
        have hD0 : ((scale n d (k - j)).2 : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
        rw [this, hq', Nat.mul_div_cancel_left _ hD, Rat.natCast_mul, Rat.mul_comm,
          Rat.mul_div_cancel hD0]
      rw [hxc]
      by_cases hjq : j ≤ Q
      · simp only [hjq, ite_true]
        have hY : (S : Rat) * 2 ^ Q = ((S * 2 ^ (Q - j).toNat : Nat) : Rat) * 2 ^ j := by
          rw [Rat.natCast_mul, two_zpow_toNat (by lia), Rat.mul_assoc, ← two_zpow_add]
          congr 2; lia
        rw [hY, decide_eq_decide, natCast_zpow_lt]
      · simp only [hjq, ite_false]
        have hX' : (c.toNat : Rat) * 2 ^ j = ((c.toNat * 2 ^ (j - Q).toNat : Nat) : Rat) * 2 ^ Q := by
          rw [Rat.natCast_mul, two_zpow_toNat (by lia), Rat.mul_assoc, ← two_zpow_add]
          congr 2; lia
        rw [hX', decide_eq_decide, natCast_zpow_lt]

open RatPow in
/-- **`rndX` is the reference rounding**, with `C1`, under `rnd_correct`'s
hypotheses. -/
theorem rndX_correct (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (n d : Nat) (k : Int)
    (hd : 0 < d) (hc : c.toNat = rtoAt n d (k - j))
    (hbig : 2 ^ 65 ≤ c.toNat ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0)
    (F : Ext) (st : Status) (h : rndX rm neg c j = some (F, st)) :
    (F, st) = (Ext.ofBits (ofCanon (roundBitsP x87Policy fmt rm neg n d k).1),
      { flags := (roundBitsP x87Policy fmt rm neg n d k).2,
        c1 := roundedUp (Value.signRat neg * ((n : Rat) / d) * 2 ^ k)
          (decode (roundBitsP x87Policy fmt rm neg n d k).1)
          (roundBitsP x87Policy fmt rm neg n d k).2 }) := by
  unfold rndX at h
  split at h
  · rename_i r hr
    cases h
    exact rnd_correct rm neg c j n d k hd hc hbig F st hr
  · split at h
    · cases h
    · simp only [Option.some.injEq] at h
      rw [← h]
      rename_i h0
      rw [rndW_eq rm neg c j (by rw [U128.isZero_eq] at h0; simp at h0; lia)]
      unfold rndSlow
      have hR : Ref.roundBits fmt rm neg c.toNat 1 j = roundBitsP x87Policy fmt rm neg n d k := by
        rw [roundBitsP_of_rto x87Policy fmt rm neg n d c.toNat k j hd (by decide) hc hbig,
          roundBitsP_x87]
      simp only [hR, c1X_eq neg c j n d k hd hc hbig]

end Fast
end X87
end X86Float
