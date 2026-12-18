/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Mul

open IEEEFloat

@[expose] public section

/-!
# Fast x87 division

Normal operands with significands `m₁, m₂ ∈ [2^63, 2^64)`: the quotient
`q = ⌊m₁ · 2^66 / m₂⌋ ∈ [2^65, 2^67)` and its remainder `r` are computed
in three parts.  The top bit is `m₂ ≤ m₁` (with remainder `r₀ = m₁` or
`m₁ - m₂`); the next 64 bits are the 128-by-64 division `⌊r₀ · 2^64 / m₂⌋`
(`r₀ < m₂`), estimated by two 32-bit digit steps (Knuth's algorithm D, as
in *Hacker's Delight*, `divlu`) and then **checked**: the estimate `(q', r')`
is accepted only when `q' · m₂ + r' = r₀ · 2^64` (in 128 bits, which cannot
wrap) and `r' < m₂`, which determine the quotient and remainder; otherwise
the operation takes its reference.  The last two bits are restoring steps
on the remainder (`divStep`, with the bit shifted out of 64 bits as a
carry).  So `q · m₂ + r = m₁ · 2^66` with `r < m₂`, and `q` with its last
bit set when `r ≠ 0` is the round-to-odd compression `rto (m₁ · 2^66) m₂`,
with at least 66 bits; `rnd_correct` applies.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-! ## 128-by-64 division -/

/-- An estimate of `(⌊u · 2^64 / v⌋, u · 2^64 mod v)` for `u < v`,
`v ≥ 2^63`: two 32-bit quotient digits, each estimated from the top digit
of `v` and corrected at most twice (Knuth's algorithm D).  Only the check in
`div128` is relied on. -/
@[inline] def divlu (u v : UInt64) : UInt64 × UInt64 :=
  let b : UInt64 := 0x100000000
  let vn1 := v >>> 32
  let vn0 := v &&& 0xFFFFFFFF
  let q1 := u / vn1
  let rhat := u - q1 * vn1
  let (q1, rhat) := if q1 ≥ b || q1 * vn0 > (rhat <<< 32) then (q1 - 1, rhat + vn1) else (q1, rhat)
  let q1 := if rhat < b && (q1 ≥ b || q1 * vn0 > (rhat <<< 32)) then q1 - 1 else q1
  let un21 := (u <<< 32) - q1 * v
  let q0 := un21 / vn1
  let rhat := un21 - q0 * vn1
  let (q0, rhat) := if q0 ≥ b || q0 * vn0 > (rhat <<< 32) then (q0 - 1, rhat + vn1) else (q0, rhat)
  let q0 := if rhat < b && (q0 ≥ b || q0 * vn0 > (rhat <<< 32)) then q0 - 1 else q0
  ((q1 <<< 32) + q0, (un21 <<< 32) - q0 * v)

/-- The 128-by-64 division `⌊u · 2^64 / v⌋` and its remainder, checked. -/
@[inline] def div128 (u v : UInt64) : Option (UInt64 × UInt64) :=
  let (q, r) := divlu u v
  let p := U128.add (U128.mul64 q v) ⟨0, r⟩
  if r < v && p.hi == u && p.lo == 0 then some (q, r) else none

theorem div128_spec (u v q r : UInt64) (h : div128 u v = some (q, r)) :
    q.toNat * v.toNat + r.toNat = u.toNat * 2 ^ 64 ∧ r.toNat < v.toNat := by
  unfold div128 at h
  generalize divlu u v = qr at h
  obtain ⟨q', r'⟩ := qr
  simp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨hr, hhi⟩, hlo⟩ := hc
    refine ⟨?_, UInt64.lt_iff_toNat_lt.1 hr⟩
    have hq := q'.toNat_lt
    have hv := v.toNat_lt
    have hrl := r'.toNat_lt
    have hmul := U128.mul64_toNat q' v
    have hmk : (U128.mk 0 r').toNat = r'.toNat := by rw [U128.toNat_mk]; simp
    have hb : (U128.mul64 q' v).toNat + (U128.mk 0 r').toNat < 2 ^ 128 := by
      rw [hmul, hmk]
      have : q'.toNat * v.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by lia) (by lia)
      lia
    have hadd := U128.add_toNat _ _ hb
    rw [hmul, hmk] at hadd
    have e : (U128.add (U128.mul64 q' v) ⟨0, r'⟩).toNat = u.toNat * 2 ^ 64 := by
      unfold U128.toNat; rw [hhi, hlo]; simp
    lia
  · simp at h

/-- One restoring step: the next quotient bit of `2r / v` and the new
remainder (`r < v`, `v ≥ 2^63`; `2r` may need 65 bits). -/
@[inline] def divStep (r v : UInt64) : Bool × UInt64 :=
  let r2 := r <<< 1
  if 0x8000000000000000 ≤ r || v ≤ r2 then (true, r2 - v) else (false, r2)

theorem divStep_spec (r v : UInt64) (hr : r.toNat < v.toNat) :
    2 * r.toNat = (if (divStep r v).1 then v.toNat else 0) + (divStep r v).2.toNat ∧
      (divStep r v).2.toNat < v.toNat := by
  have hv := v.toNat_lt
  have hr2 : (r <<< 1).toNat = 2 * r.toNat % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; lia
  have hsub : (r <<< 1 - v).toNat = (2 ^ 64 - v.toNat + 2 * r.toNat % 2 ^ 64) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, hr2]
  have h8 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  unfold divStep
  simp only
  by_cases hc : 2 ^ 63 ≤ r.toNat
  · have hc' : (0x8000000000000000 ≤ r || v ≤ r <<< 1) = true := by
      simp [UInt64.le_iff_toNat_le, h8, hc]
    rw [ite_eq_left hc']
    simp only [ite_true]
    rw [hsub]
    have e : 2 * r.toNat % 2 ^ 64 = 2 * r.toNat - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by lia), Nat.mod_eq_of_lt (by lia)]
    rw [e, Nat.mod_eq_of_lt (by lia)]
    constructor <;> lia
  · have hlt : 2 * r.toNat < 2 ^ 64 := by lia
    rw [Nat.mod_eq_of_lt hlt] at hr2 hsub
    by_cases hc2 : v.toNat ≤ 2 * r.toNat
    · have hc' : (0x8000000000000000 ≤ r || v ≤ r <<< 1) = true := by
        simp [UInt64.le_iff_toNat_le, hr2, hc2]
      rw [ite_eq_left hc']
      simp only [ite_true]
      rw [hsub, Nat.mod_eq_sub_mod (by lia), Nat.mod_eq_of_lt (by lia)]
      constructor <;> lia
    · have hc' : (0x8000000000000000 ≤ r || v ≤ r <<< 1) = false := by
        simp [UInt64.le_iff_toNat_le, hr2, h8]; lia
      rw [ite_eq_right (by rw [hc']; simp)]
      simp only [Nat.zero_add]
      constructor <;> lia

/-! ## The kernel -/

theorem rto_le_floor (N D : Nat) : N / D ≤ rto N D := by rw [rto_eq]; split <;> lia


/-- `⌊m₁ · 2^66 / m₂⌋` with its last bit set for a nonzero remainder (the
round-to-odd quotient), for `m₁, m₂ ≥ 2^63`; `none` if the division check
fails. -/
@[inline] def quot66 (m1 m2 : UInt64) : Option U128 :=
  let b0 := m2 ≤ m1
  let r0 := if b0 then m1 - m2 else m1
  match div128 r0 m2 with
  | none => none
  | some (qA, rA) =>
    let s1 := divStep rA m2
    let s2 := divStep s1.2 m2
    some ⟨(if b0 then (4 : UInt64) else 0) + (qA >>> 62),
      (qA <<< 2) + (if s1.1 then (2 : UInt64) else 0) +
        (if s2.1 then (1 : UInt64) else (if s2.2 != 0 then 1 else 0))⟩

theorem quot66_spec (m1 m2 : UInt64) (_h1 : 2 ^ 63 ≤ m1.toNat) (h2 : 2 ^ 63 ≤ m2.toNat) (c : U128)
    (h : quot66 m1 m2 = some c) : c.toNat = rto (m1.toNat * 2 ^ 66) m2.toNat := by
  unfold quot66 at h
  simp only at h
  have hm1 := m1.toNat_lt
  have hm2 := m2.toNat_lt
  -- the top bit
  have hr0 : m1.toNat = (if m2 ≤ m1 then m2.toNat else 0) +
      (if m2 ≤ m1 then m1 - m2 else m1).toNat ∧ (if m2 ≤ m1 then m1 - m2 else m1).toNat < m2.toNat := by
    by_cases hb : m2 ≤ m1
    · simp only [hb, ite_true]; rw [UInt64.le_iff_toNat_le] at hb
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hb)]; lia
    · simp only [hb, ite_false]; rw [UInt64.le_iff_toNat_le] at hb; lia
  generalize (if m2 ≤ m1 then m1 - m2 else m1) = r0 at hr0 h
  split at h
  · simp at h
  rename_i qA rA hdiv
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨hq, hrA⟩ := div128_spec _ _ _ _ hdiv
  obtain ⟨d1, d1lt⟩ := divStep_spec rA m2 hrA
  obtain ⟨d2, d2lt⟩ := divStep_spec (divStep rA m2).2 m2 d1lt
  generalize (divStep rA m2) = S1 at d1 d1lt d2 d2lt ⊢
  generalize (divStep S1.2 m2) = S2 at d2 d2lt ⊢
  obtain ⟨b1, r1⟩ := S1
  obtain ⟨b2, r2⟩ := S2
  simp only at d1 d1lt d2 d2lt ⊢
  have hqA := qA.toNat_lt
  -- the full quotient and remainder
  have hQ : m1.toNat * 2 ^ 66 =
      ((if m2 ≤ m1 then 1 else 0) * 2 ^ 66 + qA.toNat * 4 + (if b1 then 2 else 0) + (if b2 then 1 else 0))
        * m2.toNat + r2.toNat := by
    have e1 := hr0.1
    cases b1 <;> cases b2 <;> by_cases hb : m2 ≤ m1 <;> simp only [hb, ite_true, ite_false,
      Bool.false_eq_true] at e1 d1 d2 ⊢ <;> grind
  have hdiv : m1.toNat * 2 ^ 66 / m2.toNat =
      (if m2 ≤ m1 then 1 else 0) * 2 ^ 66 + qA.toNat * 4 + (if b1 then 2 else 0) + (if b2 then 1 else 0) := by
    rw [hQ, Nat.add_comm, Nat.add_mul_div_right _ _ (by lia), Nat.div_eq_of_lt d2lt, Nat.zero_add]
  have hmod : m1.toNat * 2 ^ 66 % m2.toNat = r2.toNat := by
    rw [hQ, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d2lt]
  rw [rto_eq, hdiv, hmod]
  -- the words
  have hs : (qA <<< 2).toNat = qA.toNat % 2 ^ 62 * 4 := by
    rw [UInt64.toNat_shiftLeft]; simp only [Nat.shiftLeft_eq]
    show qA.toNat * 2 ^ 2 % 2 ^ 64 = _
    rw [show (2 : Nat) ^ 64 = 2 ^ 62 * 4 by decide, Nat.mul_mod_mul_right]
  have hsr : (qA >>> 62).toNat = qA.toNat / 2 ^ 62 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hm62 := Nat.mod_lt qA.toNat (show 0 < 2 ^ 62 by decide)
  have hd62 : qA.toNat / 2 ^ 62 < 4 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; lia
  have ed := Nat.div_add_mod qA.toNat (2 ^ 62)
  have hlo : ((qA <<< 2) + (if b1 then (2 : UInt64) else 0) +
      (if b2 then (1 : UInt64) else (if r2 != 0 then 1 else 0))).toNat =
      qA.toNat % 2 ^ 62 * 4 + (if b1 then 2 else 0) +
        (if b2 then 1 else (if r2.toNat = 0 then 0 else 1)) := by
    rw [bne_zero]
    rw [UInt64.toNat_add, UInt64.toNat_add, hs]
    cases b1 <;> cases b2 <;> by_cases h0 : r2.toNat = 0 <;> simp [h0] <;> lia
  have hhi : ((if m2 ≤ m1 then (4 : UInt64) else 0) + (qA >>> 62)).toNat =
      (if m2 ≤ m1 then 4 else 0) + qA.toNat / 2 ^ 62 := by
    rw [UInt64.toNat_add, hsr]
    by_cases hb : m2 ≤ m1 <;> simp [hb] <;> lia
  unfold U128.toNat
  rw [hlo, hhi]
  cases b1 <;> cases b2 <;> by_cases h0 : r2.toNat = 0 <;> by_cases hb : m2 ≤ m1 <;>
    simp [h0, hb] <;> lia

/-- A nonzero significand shifted left to its top bit, and the shift. -/
@[inline] def normU (m : UInt64) : UInt64 × Nat :=
  if 0x8000000000000000 ≤ m then (m, 0)
  else
    let z := 63 - (log2U m).toNat
    (m <<< z.toUInt64, z)

theorem normU_spec (m : UInt64) (hm : m.toNat ≠ 0) :
    (normU m).1.toNat = m.toNat * 2 ^ (normU m).2 ∧ 2 ^ 63 ≤ (normU m).1.toNat := by
  unfold normU
  split
  · rename_i h
    simp only [Nat.pow_zero, Nat.mul_one, true_and]
    exact (UInt64.le_iff_toNat_le.1 h)
  · rename_i h
    have h' : m.toNat < 2 ^ 63 := by
      have := UInt64.le_iff_toNat_le (a := 0x8000000000000000) (b := m); simp_all
    simp only [toNat_log2U]
    have hL1 := Nat.log2_self_le hm
    have hL2 : m.toNat < 2 ^ (Nat.log2 m.toNat + 1) := Nat.lt_log2_self
    have hL : Nat.log2 m.toNat < 63 := (Nat.log2_lt hm).2 h'
    have hfit : m.toNat * 2 ^ (63 - Nat.log2 m.toNat) < 2 ^ 64 := by
      calc m.toNat * 2 ^ (63 - Nat.log2 m.toNat) < 2 ^ (Nat.log2 m.toNat + 1) * 2 ^ (63 - Nat.log2 m.toNat) :=
            Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
        _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; lia
    rw [shl_toNat _ _ (by lia) hfit]
    refine ⟨rfl, ?_⟩
    calc 2 ^ 63 = 2 ^ Nat.log2 m.toNat * 2 ^ (63 - Nat.log2 m.toNat) := by rw [← Nat.pow_add]; congr 1; lia
      _ ≤ m.toNat * 2 ^ (63 - Nat.log2 m.toNat) := Nat.mul_le_mul_right _ hL1

/-- The quotient of two finite nonzero operands (subnormal significands
first shifted to their top bit). -/
@[noinline] def divW (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat)
    (m2 : UInt64) : Option (Ext × Status) :=
  let n1 := normU m1
  let n2 := normU m2
  match quot66 n1.1 n2.1 with
  | none => none
  | some c => rndX rm (s1 != s2) c ((e1 : Int) - e2 - 66 - n1.2 + n2.2)

theorem propagate_none2_b {a b : Bits fmt} (h : x87Policy.nan.nan2 a b = none) : b.isNaN = false := by
  change propagate [a, b] = none at h
  unfold propagate at h
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp_all [List.filter]

section
variable {a b : Bits fmt} {s1 s2 : Bool} {e1 e2 : Nat} {m1 m2 : UInt64}

open RatPow in
theorem rat_norm (n d z1 z2 : Nat) (K : Int) (hd : d ≠ 0) :
    ((n * 2 ^ z1 : Nat) : Rat) / ((d * 2 ^ z2 : Nat) : Rat) * 2 ^ (K - z1 + z2) = (n : Rat) / d * 2 ^ K := by
  have h1 : (((2 ^ z1 : Nat)) : Rat) = 2 ^ (z1 : Int) := (two_zpow_natCast z1).symm
  have h2 : (((2 ^ z2 : Nat)) : Rat) = 2 ^ (z2 : Int) := (two_zpow_natCast z2).symm
  rw [Rat.natCast_mul, Rat.natCast_mul, h1, h2]
  have e : (2 : Rat) ^ (K - z1 + z2) = 2 ^ K * 2 ^ (-(z1 : Int)) * 2 ^ (z2 : Int) := by
    rw [← two_zpow_add, ← two_zpow_add]; congr 1
  have i1 : (2 : Rat) ^ (z1 : Int) * 2 ^ (-(z1 : Int)) = 1 := by
    rw [← two_zpow_add, show (z1 : Int) + -(z1 : Int) = 0 by lia]; rfl
  have p2 : (2 : Rat) ^ (z2 : Int) ≠ 0 := Rat.ne_of_gt (two_zpow_pos _)
  have hd' : (d : Rat) ≠ 0 := by exact_mod_cast hd
  rw [e]
  grind

/-- Rounding depends on the exact value only. -/
theorem roundBitsP_congr (rm : RoundingMode) (neg : Bool) {n d n' d' : Nat} {k k' : Int}
    (hd : 0 < d) (hd' : 0 < d') (h : (n : Rat) / d * 2 ^ k = (n' : Rat) / d' * 2 ^ k') :
    roundBitsP x87Policy fmt rm neg n d k = roundBitsP x87Policy fmt rm neg n' d' k' := by
  rw [roundBitsP_eq _ _ _ _ _ _ _ hd, roundBitsP_eq _ _ _ _ _ _ _ hd', Rat.mul_assoc, Rat.mul_assoc, h]

/-- **Division of finite nonzero operands.** -/
theorem divW_spec (rm : RoundingMode) (ha : FinOp a s1 e1 m1) (hb : FinOp b s2 e2 m2)
    (r : Ext × Status) (h : divW rm s1 e1 m1 s2 e2 m2 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63)) r =
      Ext.lift (arith2 (Spec.div x87Policy fmt rm) (· / ·) (some (a, false)) (some (b, false))) := by
  unfold divW at h
  simp only at h
  obtain ⟨hn1, hn1'⟩ := normU_spec m1 ha.nz
  obtain ⟨hn2, hn2'⟩ := normU_spec m2 hb.nz
  generalize normU m1 = N1 at h hn1 hn1'
  generalize normU m2 = N2 at h hn2 hn2'
  obtain ⟨M1, z1⟩ := N1
  obtain ⟨M2, z2⟩ := N2
  simp only at h hn1 hn1' hn2 hn2'
  split at h
  · simp at h
  rename_i c hq
  have hc := quot66_spec M1 M2 hn1' hn2' c hq
  unfold arith2
  simp only []
  rw [← Ref.div_eq_spec _ _ _ (fun _ _ h => propagate_none2_b h)]
  have hsig : (decode b).sig ≠ 0 := by rw [hb.sig]; exact hb.nz
  have hrat : (decode a).rat / (decode b).rat =
      Value.signRat (s1 != s2) * ((M1.toNat : Rat) / (M2.toNat : Rat)) *
        2 ^ ((e1 : Int) - e2 - z1 + z2) := by
    rw [rat_div_rat _ _ hsig, ha.sig, hb.sig, ha.qexp, hb.qexp, decode_sign, decode_sign, ha.sign, hb.sign,
      Rat.mul_assoc, Rat.mul_assoc, hn1, hn2, rat_norm _ _ _ _ _ hb.nz]
    congr 3; lia
  rw [hrat]
  unfold Ref.div
  rw [unpack2_keep _ _ a b (Or.inl rfl) (Or.inl rfl), propagate_none2 ha.isNaN hb.isNaN]
  obtain ⟨be1, fr1, hd1, -⟩ := ha.fin
  obtain ⟨be2, fr2, hd2, -⟩ := hb.fin
  have hx := hd1 ▸ ha.sig
  have hxq := hd1 ▸ ha.qexp
  have hy := hd2 ▸ hb.sig
  have hyq := hd2 ▸ hb.qexp
  have hz := hb.isZero
  rw [hd2] at hz
  simp only [hd1, hd2, ha.sign, hb.sign, hx, hy, hxq, hyq, hz, denormalFlag2, ha.isSubnormal,
    hb.isSubnormal, Bool.false_eq_true, ite_false]
  rw [ite_eq_right ha.nz]
  obtain ⟨F, st⟩ := r
  have := rndX_correct rm (s1 != s2) c ((e1 : Int) - e2 - 66 - z1 + z2) M1.toNat M2.toNat
    ((e1 : Int) - e2 - z1 + z2)
    (by lia) (by
      rw [hc]; unfold rtoAt
      rw [show (e1 : Int) - e2 - z1 + z2 - ((e1 : Int) - e2 - 66 - z1 + z2) = 66 by lia, scale_eq]; simp)
    (Or.inl (by
      rw [hc]
      refine Nat.le_trans ?_ (rto_le_floor _ _)
      apply (Nat.le_div_iff_mul_le (by lia)).2
      have := M1.toNat_lt
      calc 2 ^ 65 * M2.toNat ≤ 2 ^ 65 * (2 * M1.toNat) := Nat.mul_le_mul_left _ (by have := M2.toNat_lt; lia)
        _ = M1.toNat * 2 ^ 66 := by rw [show (2 : Nat) ^ 66 = 2 ^ 65 * 2 by decide]; lia)) F st h
  rw [this, roundBitsP_congr rm (s1 != s2) (d := M2.toNat) (d' := m2.toNat) (k' := (e1 : Int) - 16446 - ((e2 : Int) - 16446))
    (by lia) (Nat.pos_of_ne_zero hb.nz) (by
      rw [hn1, hn2, rat_norm _ _ _ _ _ hb.nz]; congr 2; lia)]
  exact orDE_spec _ _ _ _

end

end Fast
end X87
end X86Float
