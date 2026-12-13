/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Basic
public import X86Float.Fast.U128

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
-- END GENERATED ALIASES

/-!
# Fast multiplication

Both operands finite and nonzero: normalise the significands to
`[2^62, 2^63)`, take the exact 128-bit product, round it to odd at `2^64`
(a 62-bit value with a sticky bit, at least `p + 2` bits), and round with
`roundCore`.  Everything else goes to `Ref.mul`.
-/

namespace X86Float
namespace Fast

open Ref

theorem rto_bounds (N D : Nat) : N / D ≤ rto N D ∧ rto N D ≤ N / D + 1 := by
  rw [rto_eq]; split <;> omega

/-- Normalise a nonzero significand `m < 2^63` to `[2^62, 2^63)`. -/
@[inline] def norm62 (m : UInt64) : UInt64 := m <<< (62 - log2U m)

theorem norm62_toNat (m : UInt64) (h0 : 0 < m.toNat) (h : m.toNat < 2 ^ 63) :
    (norm62 m).toNat = m.toNat * 2 ^ (62 - Nat.log2 m.toNat) ∧
      2 ^ 62 ≤ (norm62 m).toNat ∧ (norm62 m).toNat < 2 ^ 63 ∧ Nat.log2 m.toNat ≤ 62 := by
  have hL := (Nat.log2_lt (Nat.ne_of_gt h0)).2 h
  have h1 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have h2 := @Nat.lt_log2_self m.toNat
  have hs : (62 - log2U m) = (62 - Nat.log2 m.toNat).toUInt64 := by
    apply UInt64.toNat_inj.1
    rw [sub_toNat_of_le _ _ (by rw [toNat_log2U]; simp; omega), toNat_log2U,
      toNat_toUInt64_of_lt (by omega)]; rfl
  have lo : 2 ^ 62 ≤ m.toNat * 2 ^ (62 - Nat.log2 m.toNat) := by
    have := Nat.mul_le_mul_right (2 ^ (62 - Nat.log2 m.toNat)) h1
    rw [← Nat.pow_add, show Nat.log2 m.toNat + (62 - Nat.log2 m.toNat) = 62 by omega] at this
    exact this
  have hi : m.toNat * 2 ^ (62 - Nat.log2 m.toNat) < 2 ^ 63 := by
    have := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos (62 - Nat.log2 m.toNat))
    rw [← Nat.pow_add, show Nat.log2 m.toNat + 1 + (62 - Nat.log2 m.toNat) = 63 by omega] at this
    exact this
  have e : (norm62 m).toNat = m.toNat * 2 ^ (62 - Nat.log2 m.toNat) := by
    unfold norm62; rw [hs, shl_toNat _ _ (by omega) (Nat.lt_trans hi (by decide))]
  exact ⟨e, e ▸ lo, e ▸ hi, by omega⟩

/-- The product of finite nonzero operands. -/
@[inline] def mulFin (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  let bea := bexpU C ua
  let fra := fracU C ua
  let beb := bexpU C ub
  let frb := fracU C ub
  let ma := sigU C bea fra
  let mb := sigU C beb frb
  let P := U128.mul64 (norm62 ma) (norm62 mb)
  let c := (U128.shrSticky P 64).lo
  let j : Int := qexpU C bea + qexpU C beb + (((log2U ma).toNat + (log2U mb).toNat : Nat) : Int) - 60
  let r := roundCore C rm (signU C ua != signU C ub) c j
  (r.1, r.2 ||| { denormal := bea == 0 || beb == 0 })

/-- Multiplication on `UInt64` images of encodings. -/
def mulU (f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  if finNZ C (bexpU C ua) (fracU C ua) && finNZ C (bexpU C ub) (fracU C ub) then
    mulFin C rm ua ub
  else
    let r := Ref.mul f rm (BitVec.ofNat _ ua.toNat) (BitVec.ofNat _ ub.toNat)
    (r.1.toNat.toUInt64, r.2)

section
variable {f : Format}

theorem fallback_eq (hf : Good f) (r : Bits f × Flags) :
    (BitVec.ofNat f.width r.1.toNat.toUInt64.toNat, r.2) = r := by
  rw [toU_toNat hf, ofNat_toNat_bits]

theorem ofNat_toU (hf : Good f) (a : Bits f) : (BitVec.ofNat f.width a.toNat.toUInt64.toNat : Bits f) = a := by
  rw [toU_toNat hf, ofNat_toNat_bits]

theorem sig_pos {s : Bool} {be m : Nat} (h : be ≠ 0 ∨ m ≠ 0) : 0 < (Value.finite s be m : Value f).sig := by
  have := Nat.two_pow_pos f.fracBits
  unfold Value.sig; split <;> omega

/-- The product, rounded to odd at `2^64`, is the compression `rtoAt` of the
exact product at the corresponding exponent. -/
theorem mul_compress (mx my : Nat) (hx0 : 0 < mx) (hy0 : 0 < my) (hx : mx < 2 ^ 63) (hy : my < 2 ^ 63)
    (k : Int) :
    rto (mx * 2 ^ (62 - Nat.log2 mx) * (my * 2 ^ (62 - Nat.log2 my))) (2 ^ 64) =
      rtoAt (mx * my) 1 (k - (k + ((Nat.log2 mx + Nat.log2 my : Nat) : Int) - 60)) := by
  have hLx := (Nat.log2_lt (Nat.ne_of_gt hx0)).2 hx
  have hLy := (Nat.log2_lt (Nat.ne_of_gt hy0)).2 hy
  unfold rtoAt
  apply rto_ratio (Nat.two_pow_pos _) (by rw [scale_snd]; exact Nat.mul_pos Nat.one_pos (Nat.two_pow_pos _))
  rw [scale_fst, scale_snd]
  generalize hs : k - (k + ((Nat.log2 mx + Nat.log2 my : Nat) : Int) - 60) = s
  have e : 2 ^ (62 - Nat.log2 mx) * 2 ^ (62 - Nat.log2 my) * 2 ^ (-s).toNat = 2 ^ s.toNat * 2 ^ 64 := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  calc mx * 2 ^ (62 - Nat.log2 mx) * (my * 2 ^ (62 - Nat.log2 my)) * (1 * 2 ^ (-s).toNat)
      = mx * my * (2 ^ (62 - Nat.log2 mx) * 2 ^ (62 - Nat.log2 my) * 2 ^ (-s).toNat) := by grind
    _ = mx * my * 2 ^ s.toNat * 2 ^ 64 := by rw [e]; grind

theorem denormalFlag_two (a b : Bits f) :
    Spec.denormalFlag f [a, b] = { denormal := a.isSubnormal || b.isSubnormal } := by
  simp [Spec.denormalFlag]

theorem mulU_eq (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (mulU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (mulU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.mul f rm a b := by
  unfold mulU mulFin
  simp only
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hda, -, hnza⟩ := finNZ_spec hf a h.1
    obtain ⟨hdb, -, hnzb⟩ := finNZ_spec hf b h.2
    have hmx := sigU_toNat hf a a.sign
    have hmy := sigU_toNat hf b b.sign
    have hmxl := sigU_lt hf a
    have hmyl := sigU_lt hf b
    have hqx := qexpU_eq hf a a.sign
    have hqy := qexpU_eq hf b b.sign
    have hp53 : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
    generalize sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
      (fracU (Consts.of f) a.toNat.toUInt64) = ma at hmx hmxl ⊢
    generalize sigU (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64)
      (fracU (Consts.of f) b.toNat.toUInt64) = mb at hmy hmyl ⊢
    have hx0 : 0 < ma.toNat := hmx ▸ sig_pos hnza
    have hy0 : 0 < mb.toNat := hmy ▸ sig_pos hnzb
    obtain ⟨nx, nx1, nx2, nx3⟩ := norm62_toNat ma hx0 (by omega)
    obtain ⟨ny, ny1, ny2, ny3⟩ := norm62_toNat mb hy0 (by omega)
    have hP := U128.mul64_toNat (norm62 ma) (norm62 mb)
    have hPlo : 2 ^ 124 ≤ (norm62 ma).toNat * (norm62 mb).toNat := by
      have := Nat.mul_le_mul nx1 ny1; exact Nat.le_trans (by decide) this
    have hPhi : (norm62 ma).toNat * (norm62 mb).toNat < 2 ^ 126 := by
      have := Nat.mul_lt_mul_of_lt_of_le nx2 (Nat.le_of_lt ny2) (by omega)
      exact Nat.lt_of_lt_of_le this (by decide)
    have hS := U128.shrSticky_toNat (U128.mul64 (norm62 ma) (norm62 mb)) 64
    rw [hP] at hS
    have hb := rto_bounds ((norm62 ma).toNat * (norm62 mb).toNat) (2 ^ 64)
    have ht1 : 2 ^ 60 ≤ (norm62 ma).toNat * (norm62 mb).toNat / 2 ^ 64 :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (Nat.le_trans (by decide) hPlo)
    have ht2 : (norm62 ma).toNat * (norm62 mb).toNat / 2 ^ 64 < 2 ^ 62 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (Nat.lt_of_lt_of_le hPhi (by decide))
    have hc := U128.lo_toNat_of_lt _ (show _ < 2 ^ 64 by rw [hS]; omega)
    rw [hS] at hc
    generalize (U128.shrSticky (U128.mul64 (norm62 ma) (norm62 mb)) 64).lo = c at hc ⊢
    have hcl : 2 ^ 60 ≤ c.toNat := by omega
    have hcu : c.toNat < 2 ^ 63 := by omega
    rw [nx, ny, mul_compress _ _ hx0 hy0 (by omega) (by omega)
      (qexpU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) +
        qexpU (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64))] at hc
    have hcore := roundCore_eq f hf rm (signU (Consts.of f) a.toNat.toUInt64 != signU (Consts.of f) b.toNat.toUInt64)
      c (qexpU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) +
        qexpU (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64) +
        (((log2U ma).toNat + (log2U mb).toNat : Nat) : Int) - 60) (by omega) hcu
    simp only [toNat_log2U] at hcore ⊢
    rw [← roundBits_of_rto f rm _ (ma.toNat * mb.toNat) 1 c.toNat _ _ Nat.one_pos
      (by have := hf.p3; omega) hc (Or.inl (by
        have : 2 ^ (f.p + 1) ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) (by have := hf.p53; omega)
        omega))] at hcore
    unfold Ref.mul
    rw [propagate2_none (isNaN_of_finite hda) (isNaN_of_finite hdb)]
    simp only [hda, hdb, ← hmx, ← hmy, ← hqx, ← hqy, Nat.mul_ne_zero (Nat.ne_of_gt hx0) (Nat.ne_of_gt hy0),
      ite_false, signU_eq hf, denormalFlag_two, isSubnormal_of_finite hda, isSubnormal_of_finite hdb,
      subn_eq hf a hnza, subn_eq hf b hnzb]
    rw [signU_eq hf, signU_eq hf] at hcore
    rw [← hcore]
  · rw [ofNat_toU hf a, ofNat_toU hf b, fallback_eq hf]

end

end Fast
end X86Float
