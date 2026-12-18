/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Arith
public import IEEEFloat.Fast.Fma

open IEEEFloat

@[expose] public section

/-!
# Fast x87 fused multiply-add

For normal significands the exact product `P = m₁ · m₂` (`2^126 ≤ P < 2^128`,
`mul64`) has quantum `2^qp`; the addend `m₃` has quantum `2^q₃`, and
`t = q₃ - qp`.  The exact sum `S`, scaled to a common quantum `2^b`, is
`B · 2^u ± A` for the term `B` with the higher quantum and the other term
`A`; its round to odd at quantum `2^(b+u)` is the odd-jammed
`B ± ⌊A / 2^u⌋` (less one for a subtraction that leaves a remainder),
with the sticky bit `A mod 2^u ≠ 0`.  The cases fit 128 bits:

* `t ≤ 0`: `B = P`, `A = m₃`; at least `2^126 - 2^64 - 1`.
* `t ≥ 1`, same signs: `B = m₃ · 2^(t-g)`, `A = P` shifted by
  `g = max 1 (t - 63)`; the two halves stay below `2^127` each.
* `1 ≤ t ≤ 64`, opposite signs: both terms fit at quantum `2^qp` and their
  difference is exact (it may be small: massive cancellation).
* `t ≥ 66`, opposite signs: `B = m₃ · 2^63`, `A = P` shifted by `t - 63`.
* `t = 65`, opposite signs (cancellation of a term at `2^128`): the
  specification.

The compressed significand `c` is then rounded by `rndX` (`Fast/Round.lean`),
whose hypothesis is that `c ≥ 2^65` or `c` is exact.  A subnormal or
pseudo-denormal operand is first shifted to its top bit (`normU`).  An
unsupported register gives the indefinite; other operands (zeros,
infinities, NaNs) and `t = 65` take the integer reference `Ref.fma`, with
`C1` from its integer sum (`c1Fma`).
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-! ## Words -/

/-- `v / 2^d` and whether `v mod 2^d ≠ 0`, any `d`. -/
@[inline] def shrLow (v : U128) (d : Nat) : U128 × Bool :=
  if d < 128 then (U128.shr v d, U128.lowNZ v d) else (⟨0, 0⟩, !(v.hi == 0 && v.lo == 0))

theorem shrLow_spec (v : U128) (d : Nat) :
    (shrLow v d).1.toNat = v.toNat / 2 ^ d ∧ (shrLow v d).2 = decide (v.toNat % 2 ^ d ≠ 0) := by
  unfold shrLow
  split
  · rename_i h
    exact ⟨U128.shr_toNat v d h, U128.lowNZ_eq v d h⟩
  · rename_i h
    have hv := v.toNat_lt
    have : v.toNat < 2 ^ d := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by lia))
    refine ⟨?_, ?_⟩
    · rw [U128.toNat_mk, Nat.div_eq_of_lt this]; rfl
    · rw [Nat.mod_eq_of_lt this, U128.isZero_eq]; simp

/-- `m · 2^sh` as a 128-bit word, for `sh ≤ 64`. -/
@[inline] def shlM (m : UInt64) (sh : Nat) : U128 := U128.shr ⟨m, 0⟩ (64 - sh)

theorem shlM_toNat (m : UInt64) (sh : Nat) (h : sh ≤ 64) : (shlM m sh).toNat = m.toNat * 2 ^ sh := by
  unfold shlM
  rw [U128.shr_toNat _ _ (by lia), U128.toNat_mk]
  simp only [UInt64.toNat_zero, Nat.add_zero]
  rw [show (2 : Nat) ^ 64 = 2 ^ sh * 2 ^ (64 - sh) by rw [← Nat.pow_add]; congr 1; lia,
    ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- The bit `b` as a 128-bit word. -/
@[inline] def stU (b : Bool) : U128 := ⟨0, if b then 1 else 0⟩

theorem stU_toNat (b : Bool) : (stU b).toNat = if b then 1 else 0 := by
  unfold stU; rw [U128.toNat_mk]; cases b <;> rfl

/-! ## Round to odd of a two-term sum -/

theorem oddify_rto (N D : Nat) (Q : U128) (st : Bool) (hQ : Q.toNat = N / D)
    (hs : st = decide (N % D ≠ 0)) : (U128.oddify Q st).toNat = rto N D := by
  rw [U128.oddify_toNat, rto_eq, hQ, hs]
  by_cases h : N % D = 0 <;> simp [h]

theorem oddify_ge (Q : U128) (st : Bool) : Q.toNat ≤ (U128.oddify Q st).toNat := by
  rw [U128.oddify_toNat]; split <;> lia

theorem dm_add (B S D : Nat) (hD : 0 < D) :
    (B * D + S) / D = B + S / D ∧ (B * D + S) % D = S % D := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.add_comm]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right]

theorem dm_sub (B S D : Nat) (hD : 0 < D) (hS : S ≤ B * D) :
    (B * D - S) / D = B - S / D - (if S % D = 0 then 0 else 1) ∧
      ((B * D - S) % D = 0 ↔ S % D = 0) := by
  have e := Nat.div_add_mod S D
  have hr := Nat.mod_lt S hD
  generalize S / D = q at *
  generalize S % D = r at *
  subst e
  rw [Nat.mul_comm D q] at hS ⊢
  have hq : q ≤ B := by
    false_or_by_contra; rename_i hc
    have : (B + 1) * D ≤ q * D := Nat.mul_le_mul_right _ (by lia)
    rw [Nat.add_mul, Nat.one_mul] at this; lia
  by_cases h0 : r = 0
  · subst h0
    have : B * D - (q * D + 0) = (B - q) * D := by rw [Nat.add_zero, Nat.sub_mul]
    rw [this, Nat.mul_div_cancel _ hD, Nat.mul_mod_left]; simp
  · have hq' : q + 1 ≤ B := by
      false_or_by_contra; rename_i hc
      have : B * D ≤ q * D := Nat.mul_le_mul_right _ (by lia)
      lia
    have key : (B - q - 1) * D + q * D + D = B * D := by
      have : B = (B - q - 1) + q + 1 := by lia
      conv => rhs; rw [this]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have : B * D - (q * D + r) = (B - q - 1) * D + (D - r) := by lia
    obtain ⟨h1, h2⟩ := divmod_of (B - q - 1) (D - r) D (by lia)
    rw [this, h1, h2]
    simp only [h0, ite_false]
    constructor
    · lia
    · constructor <;> intro h <;> lia

/-! ## The kernel -/

/-- The compressed exact `x · y + z` of operands with normalized significands: its sign, a round to
odd `c` of its magnitude at quantum `2^j`; `none` for `t = 65` with opposite
signs. -/
@[inline] def fmaCore (s1 : Bool) (e1 : Int) (m1 : UInt64) (s2 : Bool) (e2 : Int) (m2 : UInt64)
    (s3 : Bool) (e3 : Int) (m3 : UInt64) : Option (Bool × U128 × Int) :=
  let ps := s1 != s2
  let P := U128.mul64 m1 m2
  let qp : Int := (e1 : Int) + e2 - 32892
  let t : Int := (e3 : Int) - 16446 - qp
  if t ≤ 0 then
    let r := shrLow ⟨0, m3⟩ (-t).toNat
    let Q := if ps == s3 then U128.add P r.1 else U128.sub (U128.sub P r.1) (stU r.2)
    some (ps, U128.oddify Q r.2, qp)
  else if ps == s3 then
    let g := if t ≤ 64 then 1 else t.toNat - 63
    let r := shrLow P g
    some (ps, U128.oddify (U128.add (shlM m3 (t.toNat - g)) r.1) r.2, qp + g)
  else if t ≤ 64 then
    let Z := shlM m3 t.toNat
    if U128.ble Z P then some (ps, U128.sub P Z, qp) else some (s3, U128.sub Z P, qp)
  else if t = 65 then none
  else
    let g := t.toNat - 63
    let r := shrLow P g
    some (s3, U128.oddify (U128.sub (U128.sub (up63 m3) r.1) (stU r.2)) r.2, qp + g)

/-- The fused multiply-add of operands with normalized significands (exponents may be below 1). -/
@[noinline] def fmaW (rm : RoundingMode) (s1 : Bool) (e1 : Int) (m1 : UInt64) (s2 : Bool) (e2 : Int)
    (m2 : UInt64) (s3 : Bool) (e3 : Int) (m3 : UInt64) : Option (Ext × Status) :=
  match fmaCore s1 e1 m1 s2 e2 m2 s3 e3 m3 with
  | some (neg, c, j) => rndX rm neg c j
  | none => none

/-! ## Correctness of the kernel -/

/-- The exact sum `S = ±P · 2^(qp-k) ± m₃ · 2^(q₃-k)`, `k = min qp q₃`, as
`Ref.fma` forms it. -/
def fmaS (s1 s2 s3 : Bool) (e1 e2 e3 : Int) (m1 m2 m3 : UInt64) : Int :=
  let qp : Int := (e1 : Int) + e2 - 32892
  let q3 : Int := (e3 : Int) - 16446
  let k := min qp q3
  (if (s1 != s2) then -1 else 1) * ((m1.toNat * m2.toNat : Nat) : Int) * 2 ^ (qp - k).toNat +
    (if s3 then -(m3.toNat : Int) else m3.toNat) * 2 ^ (q3 - k).toNat

theorem ite_neg_mul (b : Bool) (a x : Int) :
    (if b then -a else a) * x = if b then -(a * x) else a * x := by
  cases b <;> simp [Int.neg_mul]

theorem pow_cast (n : Nat) : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by
  rw [Int.natCast_pow]; rfl

theorem fmaCore_spec (s1 s2 s3 : Bool) (e1 e2 e3 : Int) (m1 m2 m3 : UInt64)
    (hm1 : 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ^ 63 ≤ m2.toNat) (hm3 : 2 ^ 63 ≤ m3.toNat)
    (neg : Bool) (c : U128) (j : Int) (h : fmaCore s1 e1 m1 s2 e2 m2 s3 e3 m3 = some (neg, c, j))
    (k : Int) (hk : k = min ((e1 : Int) + e2 - 32892) ((e3 : Int) - 16446))
    (S : Int) (hS : S = fmaS s1 s2 s3 e1 e2 e3 m1 m2 m3) :
    k ≤ j ∧ c.toNat = rto S.natAbs (2 ^ (j - k).toNat) ∧
      (2 ^ 65 ≤ c.toNat ∨ S.natAbs % 2 ^ (j - k).toNat = 0) ∧ (S ≠ 0 → neg = decide (S < 0)) := by
  subst hS
  unfold fmaS
  simp only [← hk]
  have hPv := U128.mul64_toNat m1 m2
  have hl1 := m1.toNat_lt
  have hl2 := m2.toNat_lt
  have hl3 := m3.toNat_lt
  have hPlo : 2 ^ 126 ≤ m1.toNat * m2.toNat := by
    have := Nat.mul_le_mul hm1 hm2
    have e : (2 : Nat) ^ 63 * 2 ^ 63 = 2 ^ 126 := by decide
    lia
  have hPhi : m1.toNat * m2.toNat + 2 ^ 64 ≤ 2 ^ 128 := by
    have := Nat.mul_le_mul (show m1.toNat ≤ 2 ^ 64 - 1 by lia) (show m2.toNat ≤ 2 ^ 64 - 1 by lia)
    have e : ((2 : Nat) ^ 64 - 1) * (2 ^ 64 - 1) + 2 ^ 64 ≤ 2 ^ 128 := by decide
    lia
  unfold fmaCore at h
  simp only at h
  generalize hPn : m1.toNat * m2.toNat = P at *
  generalize hps : (s1 != s2) = ps at *
  split at h
  · -- t ≤ 0: the product has the higher quantum
    rename_i ht
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    generalize hu : (-((e3 : Int) - 16446 - ((e1 : Int) + e2 - 32892))).toNat = u at *
    have ek1 : ((e1 : Int) + e2 - 32892 - k).toNat = u := by lia
    have ek2 : ((e3 : Int) - 16446 - k).toNat = 0 := by lia
    have ejk : ((e1 : Int) + e2 - 32892 - k).toNat = u := ek1
    rw [ek1, ek2]
    obtain ⟨hr1, hr2⟩ := shrLow_spec ⟨0, m3⟩ u
    have h0 : (⟨0, m3⟩ : U128).toNat = m3.toNat := by simp [U128.toNat]
    rw [h0] at hr1 hr2
    generalize shrLow ⟨0, m3⟩ u = r at *
    have hD : 0 < 2 ^ u := Nat.two_pow_pos u
    have hPD : P ≤ P * 2 ^ u := Nat.le_mul_of_pos_right _ hD
    have hMu : m3.toNat / 2 ^ u ≤ m3.toNat := Nat.div_le_self _ _
    rw [pow_cast u, pow_cast 0]
    generalize 2 ^ u = D at *
    refine ⟨by lia, ?_⟩
    by_cases hs : ps = s3
    · subst hs
      have hQ : (U128.add (U128.mul64 m1 m2) r.1).toNat = P + m3.toNat / D := by
        rw [U128.add_toNat _ _ (by rw [hPv, hr1]; lia), hPv, hr1]
      simp only [beq_self_eq_true, ite_true]
      have hN : (((if ps then -1 else 1) * (P : Int) * (D : Int) +
          (if ps then -(m3.toNat : Int) else m3.toNat) * ((1 : Nat) : Int))).natAbs =
          P * D + m3.toNat := by
        cases ps <;> simp <;> lia
      have hsg : (((if ps then -1 else 1) * (P : Int) * (D : Int) +
          (if ps then -(m3.toNat : Int) else m3.toNat) * ((1 : Nat) : Int))) ≠ 0 →
          ps = decide (((if ps then -1 else 1) * (P : Int) * (D : Int) +
            (if ps then -(m3.toNat : Int) else m3.toNat) * ((1 : Nat) : Int)) < 0) := by
        intro _
        have : 0 < P * D := by lia
        cases ps <;> simp <;> lia
      rw [hN]
      obtain ⟨d1, d2⟩ := dm_add P m3.toNat D hD
      have hc := oddify_rto (P * D + m3.toNat) D _ r.2 (by rw [hQ, d1]) (by rw [hr2, d2])
      refine ⟨hc, Or.inl ?_, hsg⟩
      have := oddify_ge (U128.add (U128.mul64 m1 m2) r.1) r.2
      lia
    · have hne : (ps == s3) = false := by simp [hs]
      have hs3 : s3 = !ps := by cases ps <;> cases s3 <;> simp at hs ⊢
      subst hs3
      simp only [hne, Bool.false_eq_true, ite_false]
      have hb : (if r.2 then 1 else 0) ≤ P - m3.toNat / D := by split <;> lia
      have hQ : (U128.sub (U128.sub (U128.mul64 m1 m2) r.1) (stU r.2)).toNat =
          P - m3.toNat / D - (if r.2 then 1 else 0) := by
        rw [U128.sub_toNat _ _ (by rw [U128.sub_toNat _ _ (by rw [hPv, hr1]; lia), stU_toNat, hPv, hr1]; exact hb),
          U128.sub_toNat _ _ (by rw [hPv, hr1]; lia), stU_toNat, hPv, hr1]
      have hN : (((if ps then -1 else 1) * (P : Int) * (D : Int) +
          (if !ps then -(m3.toNat : Int) else m3.toNat) * ((1 : Nat) : Int))).natAbs =
          P * D - m3.toNat := by
        cases ps <;> simp <;> lia
      have hsg : (((if ps then -1 else 1) * (P : Int) * (D : Int) +
          (if !ps then -(m3.toNat : Int) else m3.toNat) * ((1 : Nat) : Int))) ≠ 0 →
          ps = decide (((if ps then -1 else 1) * (P : Int) * (D : Int) +
            (if !ps then -(m3.toNat : Int) else m3.toNat) * ((1 : Nat) : Int)) < 0) := by
        intro _
        cases ps <;> simp <;> lia
      rw [hN]
      obtain ⟨d1, d2⟩ := dm_sub P m3.toNat D hD (by lia)
      have hc := oddify_rto (P * D - m3.toNat) D _ r.2
        (by rw [hQ, d1, hr2]; by_cases h0 : m3.toNat % D = 0 <;> simp [h0])
        (by rw [hr2]; exact decide_eq_decide.2 (not_congr d2.symm))
      refine ⟨hc, Or.inl ?_, hsg⟩
      have := oddify_ge (U128.sub (U128.sub (U128.mul64 m1 m2) r.1) (stU r.2)) r.2
      have : m3.toNat / D < 2 ^ 64 := by lia
      split at hQ <;> lia
  · rename_i ht
    have ht1 : 1 ≤ (e3 : Int) - 16446 - ((e1 : Int) + e2 - 32892) := by lia
    generalize htn : ((e3 : Int) - 16446 - ((e1 : Int) + e2 - 32892)).toNat = tn at *
    have ek1 : ((e1 : Int) + e2 - 32892 - k).toNat = 0 := by lia
    have ek2 : ((e3 : Int) - 16446 - k).toNat = tn := by lia
    rw [ek1, ek2]
    have hk : k = (e1 : Int) + e2 - 32892 := by lia
    split at h
    · -- same signs: the addend's term `m₃ · 2^(t-g)` above `P / 2^g`
      rename_i hs
      have hs' : ps = s3 := by simpa using hs
      subst hs'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      generalize hg : (if (e3 : Int) - 16446 - ((e1 : Int) + e2 - 32892) ≤ 64 then 1 else tn - 63) = g
      have hg1 : 1 ≤ g := by rw [← hg]; split <;> lia
      have hg2 : g ≤ tn := by rw [← hg]; split <;> lia
      have hg3 : tn - g ≤ 63 := by rw [← hg]; split <;> lia
      have hg4 : g = 1 ∨ tn - g = 63 := by rw [← hg]; split <;> lia
      have ejk : ((e1 : Int) + e2 - 32892 + (g : Int) - k).toNat = g := by lia
      rw [ejk]
      obtain ⟨hr1, hr2⟩ := shrLow_spec (U128.mul64 m1 m2) g
      rw [hPv] at hr1 hr2
      generalize shrLow (U128.mul64 m1 m2) g = r at *
      have hB := shlM_toNat m3 (tn - g) (by lia)
      have hD : 0 < 2 ^ g := Nat.two_pow_pos g
      have hpow : 2 ^ tn = 2 ^ (tn - g) * 2 ^ g := by rw [← Nat.pow_add]; congr 1; lia
      have hBlt : m3.toNat * 2 ^ (tn - g) < 2 ^ 127 := by
        have := Nat.mul_lt_mul_of_pos_right hl3 (Nat.two_pow_pos (tn - g))
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hg3
        have := Nat.mul_le_mul_left (2 ^ 64) this
        rw [← Nat.pow_add] at this
        lia
      have hPg : P / 2 ^ g ≤ P / 2 := Nat.div_le_div_left (Nat.le_trans (by decide)
        (Nat.pow_le_pow_right (by decide) hg1)) (by decide)
      have hPg' : P / 2 < 2 ^ 127 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by lia)
      have hQ : (U128.add (shlM m3 (tn - g)) r.1).toNat = m3.toNat * 2 ^ (tn - g) + P / 2 ^ g := by
        rw [U128.add_toNat _ _ (by rw [hB, hr1]; lia), hB, hr1]
      rw [pow_cast 0, pow_cast tn, hpow]
      generalize hDdef : 2 ^ g = D at *
      generalize hBd : m3.toNat * 2 ^ (tn - g) = B at *
      have hN : (((if ps then -1 else 1) * (P : Int) * ((1 : Nat) : Int) +
          (if ps then -(m3.toNat : Int) else m3.toNat) * ((2 ^ (tn - g) * D : Nat) : Int))).natAbs =
          B * D + P := by
        rw [← hBd]
        have : m3.toNat * (2 ^ (tn - g) * D) = m3.toNat * 2 ^ (tn - g) * D := by rw [Nat.mul_assoc]
        cases ps <;> simp <;> push_cast <;> lia
      have hsg : (((if ps then -1 else 1) * (P : Int) * ((1 : Nat) : Int) +
          (if ps then -(m3.toNat : Int) else m3.toNat) * ((2 ^ (tn - g) * D : Nat) : Int))) ≠ 0 →
          ps = decide (((if ps then -1 else 1) * (P : Int) * ((1 : Nat) : Int) +
            (if ps then -(m3.toNat : Int) else m3.toNat) * ((2 ^ (tn - g) * D : Nat) : Int)) < 0) := by
        intro _
        have : (0 : Int) ≤ ((m3.toNat * (2 ^ (tn - g) * D) : Nat) : Int) := Int.natCast_nonneg _
        cases ps <;> simp <;> push_cast at this ⊢ <;> lia
      refine ⟨by lia, ?_⟩
      rw [hN]
      obtain ⟨d1, d2⟩ := dm_add B P D hD
      have hc := oddify_rto (B * D + P) D _ r.2 (by rw [hQ, d1]) (by rw [hr2, d2])
      refine ⟨hc, Or.inl ?_, hsg⟩
      have := oddify_ge (U128.add (shlM m3 (tn - g)) r.1) r.2
      rcases hg4 with h1 | h1
      · have hD2 : D = 2 := by rw [← hDdef, h1]
        have : P / D ≥ 2 ^ 125 := by rw [hD2]; exact (Nat.le_div_iff_mul_le (by decide)).2 (by lia)
        lia
      · have : B ≥ 2 ^ 63 * 2 ^ 63 := by rw [← hBd, h1]; exact Nat.mul_le_mul_right _ hm3
        have e : (2 : Nat) ^ 63 * 2 ^ 63 = 2 ^ 126 := by decide
        lia
    · rename_i hs
      have hs3 : s3 = !ps := by cases ps <;> cases s3 <;> simp at hs ⊢
      subst hs3
      split at h
      · -- `1 ≤ t ≤ 64`, opposite signs: exact
        rename_i ht64
        have hZ := shlM_toNat m3 tn (by lia)
        have ejk : ((e1 : Int) + e2 - 32892 - k).toNat = 0 := by lia
        rw [pow_cast 0, pow_cast tn]
        split at h
        · rename_i hle
          rw [U128.ble_eq, hZ, hPv] at hle
          simp only [decide_eq_true_eq] at hle
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [ejk, Nat.pow_zero, rto_one, Nat.mod_one, U128.sub_toNat _ _ (by rw [hZ, hPv]; exact hle),
            hZ, hPv]
          refine ⟨by lia, ?_, Or.inr rfl, ?_⟩
          · cases ps <;> simp <;> push_cast <;> lia
          · intro h0; cases ps <;> simp at h0 ⊢ <;> push_cast at h0 ⊢ <;> lia
        · rename_i hle
          rw [U128.ble_eq, hZ, hPv] at hle
          simp only [decide_eq_true_eq, Nat.not_le] at hle
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [ejk, Nat.pow_zero, rto_one, Nat.mod_one, U128.sub_toNat _ _ (by rw [hZ, hPv]; lia),
            hZ, hPv]
          refine ⟨by lia, ?_, Or.inr rfl, ?_⟩
          · cases ps <;> simp <;> push_cast <;> lia
          · intro h0; cases ps <;> simp at h0 ⊢ <;> push_cast at h0 ⊢ <;> lia
      · rename_i ht64
        split at h
        · simp at h
        · -- `t ≥ 66`, opposite signs: `m₃ · 2^63` above `P / 2^(t-63)`
          rename_i ht65
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have htn : 66 ≤ tn := by lia
          generalize hg : tn - 63 = g at *
          have ejk : ((e1 : Int) + e2 - 32892 + (g : Int) - k).toNat = g := by lia
          rw [ejk]
          obtain ⟨hr1, hr2⟩ := shrLow_spec (U128.mul64 m1 m2) g
          rw [hPv] at hr1 hr2
          generalize shrLow (U128.mul64 m1 m2) g = r at *
          have hB := up63_toNat m3
          have hD : 0 < 2 ^ g := Nat.two_pow_pos g
          have hpow : 2 ^ tn = 2 ^ 63 * 2 ^ g := by rw [← Nat.pow_add, show 63 + g = tn by lia]
          have h3g : 3 ≤ g := by lia
          have h8' : 2 ^ 3 ≤ 2 ^ g := Nat.pow_le_pow_right (n := 2) (i := 3) (j := g) (by decide) h3g
          have h8 : 8 ≤ 2 ^ g := h8'
          have hPg : P / 2 ^ g ≤ P / 8 := Nat.div_le_div_left h8 (by decide)
          have hPg' : P / 8 < 2 ^ 125 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by lia)
          have hB1 : 2 ^ 126 ≤ m3.toNat * 2 ^ 63 := by
            have := Nat.mul_le_mul_right (2 ^ 63) hm3
            have e : (2 : Nat) ^ 63 * 2 ^ 63 = 2 ^ 126 := by decide
            lia
          have hb : (if r.2 then 1 else 0) ≤ m3.toNat * 2 ^ 63 - P / 2 ^ g := by split <;> lia
          have hQ : (U128.sub (U128.sub (up63 m3) r.1) (stU r.2)).toNat =
              m3.toNat * 2 ^ 63 - P / 2 ^ g - (if r.2 then 1 else 0) := by
            rw [U128.sub_toNat _ _ (by rw [U128.sub_toNat _ _ (by rw [hB, hr1]; lia), stU_toNat, hB, hr1]; exact hb),
              U128.sub_toNat _ _ (by rw [hB, hr1]; lia), stU_toNat, hB, hr1]
          have hPle : P ≤ m3.toNat * 2 ^ 63 * 2 ^ g := by
            have := Nat.mul_le_mul hB1 h8
            have e : (2 : Nat) ^ 126 * 8 = 2 ^ 129 := by decide
            lia
          rw [pow_cast 0, pow_cast tn, hpow]
          generalize 2 ^ g = D at *
          generalize hBd : m3.toNat * 2 ^ 63 = B at *
          have key : (m3.toNat : Int) * ((2 ^ 63 * D : Nat) : Int) = ((B * D : Nat) : Int) := by
            rw [← Int.natCast_mul, ← hBd, Nat.mul_assoc]
          have hN : (((if ps then -1 else 1) * (P : Int) * ((1 : Nat) : Int) +
              (if !ps then -(m3.toNat : Int) else m3.toNat) * ((2 ^ 63 * D : Nat) : Int))).natAbs =
              B * D - P := by
            rw [ite_neg_mul (!ps) (m3.toNat : Int), key]
            cases ps <;> simp <;> lia
          have hsg : (((if ps then -1 else 1) * (P : Int) * ((1 : Nat) : Int) +
              (if !ps then -(m3.toNat : Int) else m3.toNat) * ((2 ^ 63 * D : Nat) : Int))) ≠ 0 →
              (!ps) = decide (((if ps then -1 else 1) * (P : Int) * ((1 : Nat) : Int) +
                (if !ps then -(m3.toNat : Int) else m3.toNat) * ((2 ^ 63 * D : Nat) : Int)) < 0) := by
            intro _
            rw [ite_neg_mul (!ps) (m3.toNat : Int), key]
            cases ps <;> simp <;> lia
          refine ⟨by lia, ?_⟩
          rw [hN]
          obtain ⟨d1, d2⟩ := dm_sub B P D hD hPle
          have hc := oddify_rto (B * D - P) D _ r.2
            (by rw [hQ, d1, hr2]; by_cases h0 : P % D = 0 <;> simp [h0])
            (by rw [hr2]; exact decide_eq_decide.2 (not_congr d2.symm))
          refine ⟨hc, Or.inl ?_, hsg⟩
          have := oddify_ge (U128.sub (U128.sub (up63 m3) r.1) (stU r.2)) r.2
          split at hQ <;> lia

/-! ## The rounding -/

theorem rtoAt_le (n : Nat) (k j : Int) (h : k ≤ j) : rtoAt n 1 (k - j) = rto n (2 ^ (j - k).toNat) := by
  unfold rtoAt
  rw [scale_fst, scale_snd, show (k - j).toNat = 0 by lia, show (-(k - j)).toNat = (j - k).toNat by lia]
  simp

theorem fmaW_sum (rm : RoundingMode) (s1 s2 s3 : Bool) (e1 e2 e3 : Int) (m1 m2 m3 : UInt64)
    (hm1 : 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ^ 63 ≤ m2.toNat) (hm3 : 2 ^ 63 ≤ m3.toNat)
    (k : Int) (hk : k = min ((e1 : Int) + e2 - 32892) ((e3 : Int) - 16446))
    (S : Int) (hS : S = fmaS s1 s2 s3 e1 e2 e3 m1 m2 m3) (zs : Bool) (r : Ext × Status)
    (h : fmaW rm s1 e1 m1 s2 e2 m2 s3 e3 m3 = some r) :
    r = (Ext.ofBits (ofCanon (finiteIntP x87Policy fmt rm S k zs).1),
      { flags := (finiteIntP x87Policy fmt rm S k zs).2,
        c1 := roundedUp ((S : Rat) * 2 ^ k) (decode (finiteIntP x87Policy fmt rm S k zs).1)
          (finiteIntP x87Policy fmt rm S k zs).2 }) := by
  unfold fmaW at h
  split at h
  · rename_i neg c j hcore
    obtain ⟨F, st⟩ := r
    obtain ⟨hkj, hc, hbig, hsg⟩ := fmaCore_spec s1 s2 s3 e1 e2 e3 m1 m2 m3 hm1 hm2 hm3 neg c j hcore
      k hk S hS
    have hc0 := rndX_pos rm neg c j (F, st) h
    have hS0 : S ≠ 0 := by
      intro h0
      rw [h0] at hc
      simp [rto_eq] at hc
      lia
    have := rndX_correct rm neg c j S.natAbs 1 k Nat.one_pos (by rw [rtoAt_le _ _ _ hkj]; exact hc)
      (by
        rcases hbig with h' | h'
        · exact Or.inl h'
        · right
          rw [scale_fst, scale_snd, show (k - j).toNat = 0 by lia,
            show (-(k - j)).toNat = (j - k).toNat by lia]
          simpa using h') F st h
    have hq : Value.signRat neg * ((S.natAbs : Rat) / ((1 : Nat) : Rat)) * 2 ^ k = (S : Rat) * 2 ^ k := by
      rw [hsg hS0, signRat_div_one]
      by_cases hneg : S < 0
      · have : (S : Rat) = -(S.natAbs : Rat) := by
          have : S = -(S.natAbs : Int) := by lia
          rw [this]; simp [Rat.intCast_natCast]
        simp [hneg, Value.signRat, this]
        grind
      · have : (S : Rat) = (S.natAbs : Rat) := by
          have : S = (S.natAbs : Int) := by lia
          rw [this]; simp [Rat.intCast_natCast]
        simp [hneg, Value.signRat, this]
    unfold finiteIntP
    simp only [hS0, ite_false]
    rw [this, ← hsg hS0, hq]
  · simp at h

theorem propagate_none3 {a b c : Bits fmt} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hc : c.isNaN = false) : x87Policy.nan.nan3 a b c = none := by
  show propagate [a, b, c] = none
  unfold propagate
  simp [List.filter, ha, hb, hc]

section
variable {a b c : Bits fmt} {s1 s2 s3 : Bool} {e1 e2 e3 : Nat} {m1 m2 m3 : UInt64}

theorem NormOp.isZero' {s : Bool} {e : Nat} {m : UInt64} (h : NormOp a s e m) : (Value.finite s e (m.toNat - 2 ^ 63) : Value fmt).isZero = false := by
  rw [← h.dec]; exact h.isZero

/-- **The fused multiply-add of normal operands.** -/
theorem fmaW_spec (rm : RoundingMode) (ha : NormOp a s1 e1 m1) (hb : NormOp b s2 e2 m2)
    (hc : NormOp c s3 e3 m3) (r : Ext × Status) (h : fmaW rm s1 e1 m1 s2 e2 m2 s3 e3 m3 = some r) :
    r = (Ext.ofBits (ofCanon (Spec.fma x87Policy fmt rm a b c).1),
      { flags := (Spec.fma x87Policy fmt rm a b c).2,
        c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat)
          (decode (Spec.fma x87Policy fmt rm a b c).1) (Spec.fma x87Policy fmt rm a b c).2 }) := by
  rw [← Ref.fma_eq_spec, ← fma_sum_val (decode a) (decode b) (decode c)]
  unfold Ref.fma
  rw [unpack3_keep _ _ a b c (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
    propagate_none3 ha.isNaN hb.isNaN hc.isNaN]
  have hden : x87Policy.denormalFlag fmt [a, b, c] = {} := by
    simp [Policy.denormalFlag, Spec.denormalFlag, ha.isSubnormal, hb.isSubnormal, hc.isSubnormal]
  simp only [ha.dec, hb.dec, hc.dec, ha.isZero', hb.isZero', hc.isZero', isInf_finite, Bool.false_and,
    Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_false, hden, Flags.or_empty, ha.sig', hb.sig',
    hc.sig', ha.qexp', hb.qexp', hc.qexp', Value.sign, sint]
  have e : (e1 : Int) - 16446 + ((e2 : Int) - 16446) = (e1 : Int) + e2 - 32892 := by lia
  simp only [e]
  exact fmaW_sum rm s1 s2 s3 e1 e2 e3 m1 m2 m3 ha.m1 hb.m1 hc.m1 _ rfl _ (by unfold fmaS; rfl) _ r h

end

/-! ## Subnormal operands

A subnormal significand is first shifted to its top bit (`normU`), its
exponent lowered to match; the kernel's exact sum then has the value of the
reference's. -/

theorem fmaS_val (s1 s2 s3 : Bool) (e1 e2 e3 : Int) (m1 m2 m3 : UInt64) :
    ((fmaS s1 s2 s3 e1 e2 e3 m1 m2 m3 : Int) : Rat) * 2 ^ (min (e1 + e2 - 32892) (e3 - 16446)) =
      Value.signRat (s1 != s2) * ((m1.toNat * m2.toNat : Nat) : Rat) * 2 ^ (e1 + e2 - 32892) +
        Value.signRat s3 * (m3.toNat : Rat) * 2 ^ (e3 - 16446) := by
  unfold fmaS
  simp only []
  generalize hk : min (e1 + e2 - 32892) (e3 - 16446) = k
  have h1 := pow_shift (e1 + e2 - 32892) k (by rw [← hk]; exact Int.min_le_left _ _)
  have h2 := pow_shift (e3 - 16446) k (by rw [← hk]; exact Int.min_le_right _ _)
  simp only [Rat.intCast_add, Rat.intCast_mul]
  generalize ((2 ^ (e1 + e2 - 32892 - k).toNat : Int) : Rat) = A at *
  generalize ((2 ^ (e3 - 16446 - k).toNat : Int) : Rat) = B at *
  rw [← h1, ← h2]
  cases (s1 != s2) <;> cases s3 <;> simp [Value.signRat, Rat.intCast_natCast, Rat.natCast_mul] <;> grind

open RatPow in
theorem norm_mul (A z : Nat) (K : Int) : ((A * 2 ^ z : Nat) : Rat) * 2 ^ (K - z) = (A : Rat) * 2 ^ K := by
  rw [Rat.natCast_mul, ← two_zpow_natCast, Rat.mul_assoc, ← two_zpow_add]
  congr 2; lia

theorem denormalFlag3 (a b c : Bits fmt) :
    x87Policy.denormalFlag fmt [a, b, c] =
      { denormal := a.isSubnormal || b.isSubnormal || c.isSubnormal } := by
  unfold Policy.denormalFlag
  rw [show x87Policy.denormalOperand = true from rfl]
  simp [Spec.denormalFlag, Bool.or_assoc]

section
variable {a b c : Bits fmt} {s1 s2 s3 : Bool} {e1 e2 e3 : Nat} {m1 m2 m3 : UInt64}

/-- **The fused multiply-add of finite nonzero operands**, normalized
(`Mᵢ = mᵢ · 2^zᵢ`). -/
theorem fmaW_specF (rm : RoundingMode) (ha : FinOp a s1 e1 m1) (hb : FinOp b s2 e2 m2)
    (hc : FinOp c s3 e3 m3) {M1 M2 M3 : UInt64} {z1 z2 z3 : Nat}
    (h1 : M1.toNat = m1.toNat * 2 ^ z1) (h1' : 2 ^ 63 ≤ M1.toNat)
    (h2 : M2.toNat = m2.toNat * 2 ^ z2) (h2' : 2 ^ 63 ≤ M2.toNat)
    (h3 : M3.toNat = m3.toNat * 2 ^ z3) (h3' : 2 ^ 63 ≤ M3.toNat) (r : Ext × Status)
    (h : fmaW rm s1 ((e1 : Int) - z1) M1 s2 ((e2 : Int) - z2) M2 s3 ((e3 : Int) - z3) M3 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63) || decide (m3.toNat < 2 ^ 63)) r =
      (Ext.ofBits (ofCanon (Spec.fma x87Policy fmt rm a b c).1),
        { flags := (Spec.fma x87Policy fmt rm a b c).2,
          c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat)
            (decode (Spec.fma x87Policy fmt rm a b c).1) (Spec.fma x87Policy fmt rm a b c).2 }) := by
  rw [← Ref.fma_eq_spec, ← fma_sum_val (decode a) (decode b) (decode c)]
  unfold Ref.fma
  rw [unpack3_keep _ _ a b c (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
    propagate_none3 ha.isNaN hb.isNaN hc.isNaN]
  obtain ⟨be1, fr1, hd1, -⟩ := ha.fin
  obtain ⟨be2, fr2, hd2, -⟩ := hb.fin
  obtain ⟨be3, fr3, hd3, -⟩ := hc.fin
  have hx := hd1 ▸ ha.sig
  have hxq := hd1 ▸ ha.qexp
  have hy := hd2 ▸ hb.sig
  have hyq := hd2 ▸ hb.qexp
  have hz := hd3 ▸ hc.sig
  have hzq := hd3 ▸ hc.qexp
  have n1 := ha.isZero
  have n2 := hb.isZero
  have n3 := hc.isZero
  rw [hd1] at n1
  rw [hd2] at n2
  rw [hd3] at n3
  simp only [hd1, hd2, hd3, n1, n2, n3, isInf_finite, Bool.false_and, Bool.and_false, Bool.or_false,
    Bool.false_eq_true, ite_false, denormalFlag3, ha.isSubnormal, hb.isSubnormal, hc.isSubnormal,
    hx, hy, hz, hxq, hyq, hzq, Value.sign, sint]
  have e : (e1 : Int) - 16446 + ((e2 : Int) - 16446) = (e1 : Int) + e2 - 32892 := by lia
  simp only [e]
  rw [fmaW_sum rm s1 s2 s3 _ _ _ M1 M2 M3 h1' h2' h3' _ rfl _ rfl (rm == RoundingMode.down) r h]
  have hq : ((fmaS s1 s2 s3 ((e1 : Int) - z1) ((e2 : Int) - z2) ((e3 : Int) - z3) M1 M2 M3 : Int) : Rat) *
      2 ^ (min ((e1 : Int) - z1 + ((e2 : Int) - z2) - 32892) ((e3 : Int) - z3 - 16446)) =
      ((fmaS s1 s2 s3 e1 e2 e3 m1 m2 m3 : Int) : Rat) *
        2 ^ (min ((e1 : Int) + e2 - 32892) ((e3 : Int) - 16446)) := by
    rw [fmaS_val, fmaS_val]
    have hM : M1.toNat * M2.toNat = (m1.toNat * m2.toNat) * 2 ^ (z1 + z2) := by
      rw [h1, h2, Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_left_comm (2 ^ z1)]
    rw [hM, h3, show (e1 : Int) - z1 + ((e2 : Int) - z2) - 32892 = ((e1 : Int) + e2 - 32892) - ((z1 + z2 : Nat) : Int) by lia,
      show (e3 : Int) - z3 - 16446 = ((e3 : Int) - 16446) - (z3 : Int) by lia,
      Rat.mul_assoc, Rat.mul_assoc (Value.signRat s3), norm_mul, norm_mul, ← Rat.mul_assoc, ← Rat.mul_assoc]
  have hf : finiteIntP x87Policy fmt rm (fmaS s1 s2 s3 ((e1 : Int) - z1) ((e2 : Int) - z2) ((e3 : Int) - z3) M1 M2 M3)
      (min ((e1 : Int) - z1 + ((e2 : Int) - z2) - 32892) ((e3 : Int) - z3 - 16446)) (rm == RoundingMode.down) =
      finiteIntP x87Policy fmt rm (fmaS s1 s2 s3 e1 e2 e3 m1 m2 m3)
        (min ((e1 : Int) + e2 - 32892) ((e3 : Int) - 16446)) (rm == RoundingMode.down) := by
    rw [finiteIntP_eq, finiteIntP_eq, hq]
  rw [hf, hq]
  unfold fmaS
  exact orDE_spec _ _ _ _

end

/-! ## The operation -/

/-- `X87.fma` on the operands read from the registers. -/
def fmaOn (rm : RoundingMode) (x y z : Operand) : F80 × Status :=
  match x, y, z with
  | some (a, da), some (b, db), some (c, dc) =>
    let r := Spec.fma x87Policy fmt rm a b c
    let fl := markDE (da || db || dc) [a, b, c] r.2
    let c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat) (decode r.1) fl
    (ofCanon r.1, { flags := fl, c1 := c1 })
  | _, _, _ => unsupportedResult

private theorem fma_on (rm : RoundingMode) (x y z : F80) : X87.fma rm x y z = fmaOn rm (reg x) (reg y) (reg z) := by
  have key : ∀ g : F80 → F80 → F80 → F80 × Status, g = X87.fma rm → ∀ ox oy oz : Operand,
      reg x = ox → reg y = oy → reg z = oz → g x y z = fmaOn rm ox oy oz := by
    intro g hg ox oy oz hx hy hz
    delta X87.fma at hg
    generalize hr : X87.reg = r at hg hx hy hz
    subst hg
    dsimp -zeta only []
    rw [hx, hy, hz]
    rcases ox with _ | ⟨a, da⟩ <;> rcases oy with _ | ⟨b, db⟩ <;> rcases oz with _ | ⟨c, dc⟩ <;> rfl
  exact key _ rfl _ _ _ rfl rfl rfl

private theorem fmaOn_none (rm : RoundingMode) (x y z : Operand) (h : x = none ∨ y = none ∨ z = none) :
    fmaOn rm x y z = unsupportedResult := by
  rcases h with h | h | h <;> subst h
  · rfl
  · cases x with | none => rfl | some p => rfl
  · cases x with
    | none => rfl
    | some p => cases y with | none => rfl | some q => rfl

open RatPow in
theorem abs_int_zpow (S k : Int) :
    (if (S : Rat) * 2 ^ k < 0 then -((S : Rat) * 2 ^ k) else (S : Rat) * 2 ^ k) =
      (S.natAbs : Rat) * 2 ^ k := by
  have hp := two_zpow_pos k
  obtain ⟨n, h | h⟩ : ∃ n : Nat, S = n ∨ S = -n := ⟨S.natAbs, Int.natAbs_eq S⟩
  · subst h
    have : (0 : Rat) ≤ (n : Rat) * 2 ^ k := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt hp)
    simp only [Int.natAbs_natCast, Rat.intCast_natCast]
    grind
  · subst h
    have : (0 : Rat) ≤ (n : Rat) * 2 ^ k := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt hp)
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Rat.intCast_neg, Rat.intCast_natCast]
    grind

/-- `C1` of an `fma` result `v` of `vx · vy + vz`, by the integer sum of the
reference `fma`. -/
@[inline] def c1Fma (vx vy vz v : Value fmt) (fl : Flags) : Bool :=
  fl.precision &&
    match v with
    | .inf _ => true
    | .nan .. => false
    | .finite .. =>
      let p : Int := (if vx.sign != vy.sign then -1 else 1) * ((vx.sig * vy.sig : Nat) : Int)
      let kp := vx.qexp + vy.qexp
      let k := min kp vz.qexp
      let S := p * 2 ^ (kp - k).toNat + sint fmt vz * 2 ^ (vz.qexp - k).toNat
      let m := min k v.qexp
      decide (S.natAbs * 2 ^ (k - m).toNat < v.sig * 2 ^ (v.qexp - m).toNat)

open RatPow in
theorem c1Fma_eq (vx vy vz v : Value fmt) (fl : Flags) :
    c1Fma vx vy vz v fl = roundedUp (vx.rat * vy.rat + vz.rat) v fl := by
  unfold c1Fma roundedUp
  congr 1
  have hs := fma_sum_val vx vy vz
  simp only at hs
  cases v with
  | inf => rfl
  | nan => rfl
  | finite s be mm =>
    simp only
    rw [← hs]
    generalize (if vx.sign != vy.sign then -1 else 1) * ((vx.sig * vy.sig : Nat) : Int) *
      2 ^ (vx.qexp + vy.qexp - min (vx.qexp + vy.qexp) vz.qexp).toNat +
      sint fmt vz * 2 ^ (vz.qexp - min (vx.qexp + vy.qexp) vz.qexp).toNat = S
    generalize min (vx.qexp + vy.qexp) vz.qexp = k
    rw [abs_int_zpow]
    have hvr : (if (Value.finite s be mm : Value fmt).rat < 0 then -(Value.finite s be mm : Value fmt).rat
        else (Value.finite s be mm : Value fmt).rat) =
        ((Value.finite s be mm : Value fmt).sig : Rat) * 2 ^ (Value.finite s be mm : Value fmt).qexp := by
      rw [rat_eq, Rat.mul_assoc]
      exact abs_signRat _ _ (Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (two_zpow_pos _)))
    rw [hvr]
    generalize (Value.finite s be mm : Value fmt).sig = T
    generalize (Value.finite s be mm : Value fmt).qexp = Q
    have sh : ∀ (A : Nat) (k m : Int), m ≤ k →
        (A : Rat) * 2 ^ k = ((A * 2 ^ (k - m).toNat : Nat) : Rat) * 2 ^ m := by
      intro A k m h
      rw [Rat.natCast_mul, two_zpow_toNat (by lia), Rat.mul_assoc, ← two_zpow_add]
      congr 2; lia
    rw [sh S.natAbs k (min k Q) (Int.min_le_left _ _), sh T Q (min k Q) (Int.min_le_right _ _),
      decide_eq_decide, natCast_zpow_lt]

/-- `fmaOn` with the integer reference `fma`, computing `C1` only for an
inexact result, by the integer sum. -/
@[inline] def fmaOnL (rm : RoundingMode) (x y z : Operand) : Ext × Status :=
  match x, y, z with
  | some (a, da), some (b, db), some (c, dc) =>
    let r := Ref.fma x87Policy fmt rm a b c
    let fl := markDE (da || db || dc) [a, b, c] r.2
    let c1 := c1Fma (decode a) (decode b) (decode c) (decode r.1) fl
    (Ext.ofBits (ofCanon r.1), { flags := fl, c1 := c1 })
  | _, _, _ => unsR

theorem fmaOnL_eq_spec (rm : RoundingMode) (x y z : Operand) : fmaOnL rm x y z = Ext.lift (fmaOn rm x y z) := by
  unfold fmaOnL fmaOn
  rcases x with _ | ⟨a, da⟩
  · exact unsR_eq
  rcases y with _ | ⟨b, db⟩
  · exact unsR_eq
  rcases z with _ | ⟨c, dc⟩
  · exact unsR_eq
  simp only [Ref.fma_eq_spec]
  congr 2
  exact c1Fma_eq _ _ _ _ _

/-- `fma` outside the kernels: the indefinite for an unsupported register,
else the integer reference. -/
@[noinline] def fmaSlow (rm : RoundingMode) (x y z : Ext) : Ext × Status :=
  if unsW x || unsW y || unsW z then unsR else fmaOnL rm (reg x.toBits) (reg y.toBits) (reg z.toBits)

theorem fmaSlow_eq_spec (rm : RoundingMode) (x y z : Ext) :
    fmaSlow rm x y z = Ext.lift (X87.fma rm x.toBits y.toBits z.toBits) := by
  rw [fma_on]
  unfold fmaSlow
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    rw [fmaOn_none, unsR_eq]
    rcases h with (h | h) | h
    · exact Or.inl (reg_unsW _ h)
    · exact Or.inr (Or.inl (reg_unsW _ h))
    · exact Or.inr (Or.inr (reg_unsW _ h))
  · exact fmaOnL_eq_spec _ _ _ _

def fma (rm : RoundingMode) (x y z : Ext) : Ext × Status :=
  match finW x, finW y, finW z with
  | some (s1, e1, m1, d1), some (s2, e2, m2, d2), some (s3, e3, m3, d3) =>
    let u := decide (m1 < 0x8000000000000000) || decide (m2 < 0x8000000000000000) ||
      decide (m3 < 0x8000000000000000)
    let r := if u then
        let n1 := normU m1
        let n2 := normU m2
        let n3 := normU m3
        fmaW rm s1 ((e1 : Int) - n1.2) n1.1 s2 ((e2 : Int) - n2.2) n2.1 s3 ((e3 : Int) - n3.2) n3.1
      else fmaW rm s1 e1 m1 s2 e2 m2 s3 e3 m3
    match r with
    | some r => markR (d1 || d2 || d3) (orDE u r)
    | none => fmaSlow rm x y z
  | _, _, _ => fmaSlow rm x y z

theorem fma_regs (rm : RoundingMode) (x y z : F80) (a b c : Bits fmt) (da db dc : Bool)
    (hx : reg x = some (a, da)) (hy : reg y = some (b, db)) (hz : reg z = some (c, dc)) :
    X87.fma rm x y z = (ofCanon (Spec.fma x87Policy fmt rm a b c).1,
      { flags := markDE (da || db || dc) [a, b, c] (Spec.fma x87Policy fmt rm a b c).2,
        c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat)
          (decode (Spec.fma x87Policy fmt rm a b c).1)
          (markDE (da || db || dc) [a, b, c] (Spec.fma x87Policy fmt rm a b c).2) }) := by
  have key : ∀ g : F80 → F80 → F80 → F80 × Status, g = X87.fma rm → g x y z =
      (ofCanon (Spec.fma x87Policy fmt rm a b c).1,
        { flags := markDE (da || db || dc) [a, b, c] (Spec.fma x87Policy fmt rm a b c).2,
          c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat)
            (decode (Spec.fma x87Policy fmt rm a b c).1)
            (markDE (da || db || dc) [a, b, c] (Spec.fma x87Policy fmt rm a b c).2) }) := by
    intro g hg
    delta X87.fma at hg
    generalize hr : X87.reg = r at hg hx hy hz
    subst hg
    dsimp -zeta only []
    rw [hx, hy, hz]
  exact key _ rfl

theorem fma_eq_spec (rm : RoundingMode) (x y z : Ext) :
    fma rm x y z = Ext.lift (X87.fma rm x.toBits y.toBits z.toBits) := by
  unfold fma
  split
  · rename_i s1 e1 m1 d1 s2 e2 m2 d2 s3 e3 m3 d3 hx hy hz
    simp only []
    split
    · rename_i r hr
      obtain ⟨a, rx, nx⟩ := finW_spec x hx
      obtain ⟨b, ry, ny⟩ := finW_spec y hy
      obtain ⟨c, rz, nz⟩ := finW_spec z hz
      have hn : [a, b, c].any Bits.isNaN = false := by simp [nx.isNaN, ny.isNaN, nz.isNaN]
      have key : orDE (decide (m1 < 0x8000000000000000) || decide (m2 < 0x8000000000000000) ||
          decide (m3 < 0x8000000000000000)) r =
          (Ext.ofBits (ofCanon (Spec.fma x87Policy fmt rm a b c).1),
            { flags := (Spec.fma x87Policy fmt rm a b c).2,
              c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat)
                (decode (Spec.fma x87Policy fmt rm a b c).1) (Spec.fma x87Policy fmt rm a b c).2 }) := by
        simp only [UInt64.lt_iff_toNat_lt, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl] at hr ⊢
        split at hr
        · obtain ⟨u1, u1'⟩ := normU_spec m1 nx.nz
          obtain ⟨u2, u2'⟩ := normU_spec m2 ny.nz
          obtain ⟨u3, u3'⟩ := normU_spec m3 nz.nz
          exact fmaW_specF rm nx ny nz u1 u1' u2 u2' u3 u3' r hr
        · rename_i hu
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hu
          exact fmaW_specF rm nx ny nz (z1 := 0) (z2 := 0) (z3 := 0) (by simp) hu.1.1 (by simp) hu.1.2
            (by simp) hu.2 r (by simpa using hr)
      rw [fma_regs rm x.toBits y.toBits z.toBits _ _ _ _ _ _ rx ry rz, key, markDE_eq _ _ hn, Ext.lift_mk]
      unfold markR
      cases d1 || d2 || d3
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        congr 2
        exact roundedUp_congr _ _ _ _ (markF_precision _).symm
    · exact fmaSlow_eq_spec _ _ _ _
  · exact fmaSlow_eq_spec _ _ _ _

end Fast
end X87
end X86Float
