/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.FastPCRound
public import X86Float.X87.FastArith

open IEEEFloat

@[expose] public section

/-!
# Fast x87 arithmetic under precision control: the rounding inputs and kernels

The milestone 20c kernels `addW`, `mulW` and `divW` compute a rounding
input `(neg, c, j)` and round it with `rndX`.  Here the inputs are separate
functions (`addInP`, `mulInP`, `divInP`, `opInP`, the same computations as
the kernels'), each with its theorem: `(-1)^neg · c · 2^j` is the
round-to-odd compression, with at least 66 bits or exact, of the exact
result (`opInP_spec`).  The kernels at precision control single and double
(`addWP`, `mulWP`, `divWP`) round the input with `rndXP`; the exact result
of an instruction's unmasked rules (tininess, the rebiased result) is
rounded from the same input at any precision control (`X86Float.X87.FastExec`).
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-! ## The rounding inputs -/

/-- The rounding input of the sum of ordered operands (as `addCore`). -/
@[inline] def addCoreIn (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) :
    Bool × U128 × Int :=
  let X := up63 m1
  let Y := U128.shrSticky (up63 m2) (e1 - e2)
  (s1, if s1 == s2 then U128.add X Y else U128.sub X Y, (e1 : Int) - 16446 - 63)

/-- The rounding input of the sum of two finite nonzero operands (as `addW`). -/
@[inline] def addInP (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) :
    Bool × U128 × Int :=
  if e2 < e1 || (e1 == e2 && m2 ≤ m1) then addCoreIn s1 e1 m1 s2 e2 m2 else addCoreIn s2 e2 m2 s1 e1 m1

/-- The rounding input of the product (as `mulW`): exact. -/
@[inline] def mulInP (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) :
    Bool × U128 × Int :=
  (s1 != s2, U128.mul64 m1 m2, (e1 : Int) + e2 - 32892)

/-- The rounding input of the quotient (as `divW`); `none` when the
checked 128-by-64 division declines. -/
@[inline] def divInP (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) :
    Option (Bool × U128 × Int) :=
  let n1 := normU m1
  let n2 := normU m2
  match quot66 n1.1 n2.1 with
  | none => none
  | some c => some (s1 != s2, c, (e1 : Int) - e2 - 66 - n1.2 + n2.2)

/-- The rounding input of an arithmetic instruction on finite nonzero
operands (destination first). -/
@[inline] def opInP (op : ArithOp) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat)
    (m2 : UInt64) : Option (Bool × U128 × Int) :=
  match op with
  | .add => some (addInP s1 e1 m1 s2 e2 m2)
  | .sub => some (addInP s1 e1 m1 (!s2) e2 m2)
  | .subr => some (addInP s2 e2 m2 (!s1) e1 m1)
  | .mul => some (mulInP s1 e1 m1 s2 e2 m2)
  | .div => divInP s1 e1 m1 s2 e2 m2
  | .divr => divInP s2 e2 m2 s1 e1 m1

/-! ## The inputs are compressions of the exact results -/

/-- `(-1)^neg · c · 2^j` is the round-to-odd compression of the exact `q`,
with at least 66 bits or exact. -/
def IsIn (q : Rat) (i : Bool × U128 × Int) : Prop :=
  ∃ n d : Nat, ∃ k : Int, 0 < d ∧ q = Value.signRat i.1 * ((n : Rat) / d) * 2 ^ k ∧
    i.2.1.toNat = rtoAt n d (k - i.2.2) ∧
    (2 ^ 65 ≤ i.2.1.toNat ∨ (scale n d (k - i.2.2)).1 % (scale n d (k - i.2.2)).2 = 0)

theorem addCoreIn_rto (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64)
    (hm1 : e2 < e1 → 2 ^ 63 ≤ m1.toNat) (hord : e2 < e1 ∨ (e1 = e2 ∧ m2.toNat ≤ m1.toNat)) :
    (addCoreIn s1 e1 m1 s2 e2 m2).2.1.toNat =
        rtoAt (if s1 = s2 then m1.toNat * 2 ^ (e1 - e2) + m2.toNat else m1.toNat * 2 ^ (e1 - e2) - m2.toNat)
          1 ((e2 : Int) - 16446 - ((e1 : Int) - 16446 - 63)) ∧
      (2 ^ 65 ≤ (addCoreIn s1 e1 m1 s2 e2 m2).2.1.toNat ∨
        (scale (if s1 = s2 then m1.toNat * 2 ^ (e1 - e2) + m2.toNat else m1.toNat * 2 ^ (e1 - e2) - m2.toNat)
          1 ((e2 : Int) - 16446 - ((e1 : Int) - 16446 - 63))).1 %
        (scale (if s1 = s2 then m1.toNat * 2 ^ (e1 - e2) + m2.toNat else m1.toNat * 2 ^ (e1 - e2) - m2.toNat)
          1 ((e2 : Int) - 16446 - ((e1 : Int) - 16446 - 63))).2 = 0) := by
  unfold addCoreIn
  simp only
  obtain ⟨d, hd⟩ : ∃ d, e1 - e2 = d := ⟨_, rfl⟩
  have hde : e1 = e2 + d := by rcases hord with h' | h' <;> lia
  rw [hd]
  have hm1d : 0 < d → 2 ^ 63 ≤ m1.toNat := fun h0 => hm1 (by lia)
  have hm1lt := m1.toNat_lt
  have hm2lt := m2.toNat_lt
  have hT : 0 < 2 ^ d := Nat.two_pow_pos d
  have hX := up63_toNat m1
  have hY : (U128.shrSticky (up63 m2) d).toNat = rto (m2.toNat * 2 ^ 63) (2 ^ d) := by
    rw [U128.shrSticky_toNat, up63_toNat]
  generalize U128.shrSticky (up63 m2) d = Y at hY ⊢
  generalize up63 m1 = X at hX ⊢
  have hm2le : m2.toNat ≤ m1.toNat * 2 ^ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp; lia
    · have : 2 ≤ 2 ^ d := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) h0)
      have := Nat.mul_le_mul (hm1d h0) this
      lia
  have hYle : rto (m2.toNat * 2 ^ 63) (2 ^ d) ≤ m1.toNat * 2 ^ 63 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      rw [Nat.pow_zero, rto_eq]; simp only [Nat.mod_one, true_or, ite_true, Nat.div_one]
      rcases hord with h' | h'
      · lia
      · exact Nat.mul_le_mul_right _ h'.2
    · have h1 := rto_le (m2.toNat * 2 ^ 63) (2 ^ d) hT
      have h2 : m2.toNat * 2 ^ 63 / 2 ^ d ≤ m2.toNat * 2 ^ 63 / 2 :=
        Nat.div_le_div_left (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) h0))
          (by decide)
      lia
  have hYub : rto (m2.toNat * 2 ^ 63) (2 ^ d) ≤ m2.toNat * 2 ^ 63 + 1 :=
    Nat.le_trans (rto_le _ _ hT) (Nat.succ_le_succ (Nat.div_le_self _ _))
  have hS : (if (s1 == s2) = true then U128.add X Y else U128.sub X Y).toNat =
      rto ((if s1 = s2 then m1.toNat * 2 ^ d + m2.toNat else m1.toNat * 2 ^ d - m2.toNat) * 2 ^ 63)
        (2 ^ d) := by
    by_cases hss : s1 = s2
    · subst hss
      simp only [beq_self_eq_true, ite_true]
      rw [U128.add_toNat _ _ (by rw [hX, hY]; lia), hX, hY]
      have : (m1.toNat * 2 ^ d + m2.toNat) * 2 ^ 63 = m1.toNat * 2 ^ 63 * 2 ^ d + m2.toNat * 2 ^ 63 := by
        grind
      rw [this, rto_add_even _ _ _ hT (by simp [Nat.mul_mod])]
    · have hb : (s1 == s2) = false := by simp [hss]
      simp only [hb, hss, Bool.false_eq_true, ite_false]
      rw [U128.sub_toNat _ _ (by rw [hX, hY]; exact hYle), hX, hY]
      have : (m1.toNat * 2 ^ d - m2.toNat) * 2 ^ 63 = m1.toNat * 2 ^ 63 * 2 ^ d - m2.toNat * 2 ^ 63 := by
        rw [Nat.sub_mul]; grind
      rw [this, rto_sub_even _ _ _ hT (by simp [Nat.mul_mod])
        (by have := Nat.mul_le_mul_right (2 ^ 63) hm2le; grind)]
  have hbig : 64 ≤ d → 2 ^ 65 ≤ (if (s1 == s2) = true then U128.add X Y else U128.sub X Y).toNat := by
    intro hd64
    have := hm1d (by lia)
    have hdiv : m2.toNat * 2 ^ 63 / 2 ^ d ≤ m2.toNat * 2 ^ 63 / 2 ^ 64 :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hd64) (by decide)
    have h2 : m2.toNat * 2 ^ 63 / 2 ^ 64 = m2.toNat / 2 := by
      rw [show (2 : Nat) ^ 64 = 2 ^ 63 * 2 by decide, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel _ (by decide)]
    have h3 := rto_le (m2.toNat * 2 ^ 63) (2 ^ d) hT
    split
    · rw [U128.add_toNat _ _ (by rw [hX, hY]; lia), hX, hY]; lia
    · rw [U128.sub_toNat _ _ (by rw [hX, hY]; exact hYle), hX, hY]; lia
  generalize (if (s1 == s2) = true then U128.add X Y else U128.sub X Y) = S at hS hbig ⊢
  have he : (e2 : Int) - 16446 - ((e1 : Int) - 16446 - 63) = 63 - (d : Int) := by lia
  rw [he]
  refine ⟨?_, ?_⟩
  · rw [hS]; unfold rtoAt
    exact rto_ratio hT (scale_den_pos _ _ _ Nat.one_pos) (pow_ratio63 _ d).symm
  · by_cases hd64 : 64 ≤ d
    · exact Or.inl (hbig hd64)
    · right
      rw [scale_eq]
      have : (-(63 - (d : Int))).toNat = 0 := by lia
      simp [this, Nat.mod_one]

section
variable {s1 s2 : Bool} {e1 e2 : Nat} {m1 m2 : UInt64}

/-- The sum of ordered operands, as a signed multiple of the smaller quantum. -/
theorem sum_ordered (x y : Value fmt) (hx : x.sig = m1.toNat) (hxq : x.qexp = (e1 : Int) - 16446)
    (hxs : x.sign = s1) (hy : y.sig = m2.toNat) (hyq : y.qexp = (e2 : Int) - 16446) (hys : y.sign = s2)
    (hm1 : e2 < e1 → 2 ^ 63 ≤ m1.toNat) (hord : e2 < e1 ∨ (e1 = e2 ∧ m2.toNat ≤ m1.toNat)) :
    x.rat + y.rat = Value.signRat s1 *
      (((if s1 = s2 then m1.toNat * 2 ^ (e1 - e2) + m2.toNat else m1.toNat * 2 ^ (e1 - e2) - m2.toNat :
        Nat) : Rat) / ((1 : Nat) : Rat)) * 2 ^ ((e2 : Int) - 16446) := by
  rw [← sumExact_val]
  generalize hSk : sumExact fmt x y = Sk
  obtain ⟨S, k⟩ := Sk
  unfold sumExact sint at hSk
  simp only [hx, hy, hxq, hyq, hxs, hys, Prod.mk.injEq] at hSk
  obtain ⟨hS, hk⟩ := hSk
  have hk' : k = (e2 : Int) - 16446 := by rw [← hk]; lia
  obtain ⟨d, hd⟩ : ∃ d, e1 - e2 = d := ⟨_, rfl⟩
  have e1t : ((e1 : Int) - 16446 - min ((e1 : Int) - 16446) ((e2 : Int) - 16446)).toNat = d := by lia
  have e2t : ((e2 : Int) - 16446 - min ((e1 : Int) - 16446) ((e2 : Int) - 16446)).toNat = 0 := by lia
  rw [e1t, e2t] at hS
  simp only [hd]
  generalize hAd : (if s1 = s2 then m1.toNat * 2 ^ d + m2.toNat else m1.toNat * 2 ^ d - m2.toNat) = A
  have hm2le : m2.toNat ≤ m1.toNat * 2 ^ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp; lia
    · have : 2 ≤ 2 ^ d := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) h0)
      have := Nat.mul_le_mul (hm1 (by lia)) this
      have := m2.toNat_lt; lia
  have hcast : (2 : Int) ^ d = ((2 ^ d : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have hSA : S = if s1 = true then -(A : Int) else (A : Int) := by
    rw [← hS, ← hAd]
    have := Int.natCast_mul m1.toNat (2 ^ d)
    cases s1 <;> cases s2 <;> simp only [ite_true, ite_false, Bool.false_eq_true,
      Bool.true_eq_false] <;> simp [Int.neg_mul] <;> (try rw [hcast]) <;> lia
  rw [hSA, hk', signRat_div_one]
  cases s1 <;> simp [Value.signRat, Rat.intCast_natCast] <;> grind

/-- **The sum's rounding input.** -/
theorem addInP_spec (x y : Value fmt) (hx : x.sig = m1.toNat) (hxq : x.qexp = (e1 : Int) - 16446)
    (hxs : x.sign = s1) (hy : y.sig = m2.toNat) (hyq : y.qexp = (e2 : Int) - 16446) (hys : y.sign = s2)
    (h11 : 1 ≤ e1) (h21 : 1 ≤ e2) (hm1 : 2 ≤ e1 → 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ≤ e2 → 2 ^ 63 ≤ m2.toNat) :
    IsIn (x.rat + y.rat) (addInP s1 e1 m1 s2 e2 m2) := by
  unfold addInP
  split
  · rename_i hord
    have hord' : e2 < e1 ∨ (e1 = e2 ∧ m2.toNat ≤ m1.toNat) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
        UInt64.le_iff_toNat_le] at hord
      lia
    obtain ⟨hc, hb⟩ := addCoreIn_rto s1 e1 m1 s2 e2 m2 (fun h => hm1 (by lia)) hord'
    exact ⟨_, 1, _, Nat.one_pos,
      sum_ordered x y hx hxq hxs hy hyq hys (fun h => hm1 (by lia)) hord', hc, hb⟩
  · rename_i hord
    have hord' : e1 < e2 ∨ (e2 = e1 ∧ m1.toNat ≤ m2.toNat) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
        UInt64.le_iff_toNat_le, not_or, not_and, Nat.not_lt] at hord
      by_cases he : e1 = e2
      · subst he; have := hord.2 rfl; lia
      · lia
    obtain ⟨hc, hb⟩ := addCoreIn_rto s2 e2 m2 s1 e1 m1 (fun h => hm2 (by lia)) hord'
    refine ⟨_, 1, _, Nat.one_pos, ?_, hc, hb⟩
    rw [Rat.add_comm]
    exact sum_ordered y x hy hyq hys hx hxq hxs (fun h => hm2 (by lia)) hord'

end

/-! ## The kernels at single and double -/

/-- The sum of two finite nonzero operands at precision control single or
double. -/
@[noinline] def addWP (pc : Precision) (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64)
    (s2 : Bool) (e2 : Nat) (m2 : UInt64) : Option (F80 × Status) :=
  let i := addInP s1 e1 m1 s2 e2 m2
  rndXP pc rm i.1 i.2.1 i.2.2

/-- The product at precision control single or double. -/
@[noinline] def mulWP (pc : Precision) (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64)
    (s2 : Bool) (e2 : Nat) (m2 : UInt64) : Option (F80 × Status) :=
  rndXP pc rm (s1 != s2) (U128.mul64 m1 m2) ((e1 : Int) + e2 - 32892)

/-- The quotient at precision control single or double. -/
@[noinline] def divWP (pc : Precision) (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64)
    (s2 : Bool) (e2 : Nat) (m2 : UInt64) : Option (F80 × Status) :=
  match divInP s1 e1 m1 s2 e2 m2 with
  | none => none
  | some i => rndXP pc rm i.1 i.2.1 i.2.2

section
variable {a b : Bits fmt} {s1 s2 : Bool} {e1 e2 : Nat} {m1 m2 : UInt64}

/-- **The product's rounding input**: exact. -/
theorem mulInP_spec (ha : FinOp a s1 e1 m1) (hb : FinOp b s2 e2 m2) :
    IsIn ((decode a).rat * (decode b).rat) (mulInP s1 e1 m1 s2 e2 m2) := by
  refine ⟨m1.toNat * m2.toNat, 1, (e1 : Int) + e2 - 32892, Nat.one_pos, ?_, ?_, Or.inr (exact_one_zero _ _)⟩
  · rw [rat_mul_rat, ha.sig, hb.sig, ha.qexp, hb.qexp, decode_sign, decode_sign, ha.sign, hb.sign,
      signRat_div_one]
    congr 2; lia
  · show (U128.mul64 m1 m2).toNat = _
    rw [U128.mul64_toNat]; exact (rtoAt_one_zero _ _).symm

/-- **The quotient's rounding input.** -/
theorem divInP_spec (ha : FinOp a s1 e1 m1) (hb : FinOp b s2 e2 m2) (i : Bool × U128 × Int)
    (h : divInP s1 e1 m1 s2 e2 m2 = some i) : IsIn ((decode a).rat / (decode b).rat) i := by
  unfold divInP at h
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
  simp only [Option.some.injEq] at h
  subst h
  have hc := quot66_spec M1 M2 hn1' hn2' c hq
  have hsig : (decode b).sig ≠ 0 := by rw [hb.sig]; exact hb.nz
  refine ⟨M1.toNat, M2.toNat, (e1 : Int) - e2 - z1 + z2, by lia, ?_, ?_, Or.inl ?_⟩
  · rw [rat_div_rat _ _ hsig, ha.sig, hb.sig, ha.qexp, hb.qexp, decode_sign, decode_sign, ha.sign, hb.sign,
      Rat.mul_assoc, Rat.mul_assoc, hn1, hn2, rat_norm _ _ _ _ _ hb.nz]
    congr 3; lia
  · show c.toNat = _
    rw [hc]; unfold rtoAt
    rw [show (e1 : Int) - e2 - z1 + z2 - ((e1 : Int) - e2 - 66 - z1 + z2) = 66 by lia, scale_eq]; simp
  · show 2 ^ 65 ≤ c.toNat
    rw [hc]
    refine Nat.le_trans ?_ (rto_le_floor _ _)
    apply (Nat.le_div_iff_mul_le (by lia)).2
    have := M1.toNat_lt
    calc 2 ^ 65 * M2.toNat ≤ 2 ^ 65 * (2 * M1.toNat) := Nat.mul_le_mul_left _ (by have := M2.toNat_lt; lia)
      _ = M1.toNat * 2 ^ 66 := by rw [show (2 : Nat) ^ 66 = 2 ^ 65 * 2 by decide]; lia

/-- A rounding input with a nonzero `c` is of a nonzero exact value. -/
theorem IsIn.ne_zero {q : Rat} {i : Bool × U128 × Int} (h : IsIn q i) (hc : 0 < i.2.1.toNat) : q ≠ 0 := by
  obtain ⟨n, d, k, hd, hq, hci, -⟩ := h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      rw [hci] at hc; unfold rtoAt at hc; rw [rto_eq] at hc; simp [scale_eq] at hc
    · exact h0
  rw [hq]
  have h1 : (n : Rat) / d ≠ 0 := Rat.ne_of_gt (natDiv_pos hn hd)
  have h2 : (2 : Rat) ^ k ≠ 0 := RatPow.two_zpow_ne_zero k
  have h3 : Value.signRat i.1 ≠ 0 := by cases i.1 <;> decide
  intro h
  rcases Rat.mul_eq_zero.1 h with h | h
  · rcases Rat.mul_eq_zero.1 h with h | h
    · exact h3 h
    · exact h1 h
  · exact h2 h

/-- `rndXP` of a rounding input is the specification's rounding of the exact value. -/
theorem rndXP_in (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) {q : Rat}
    {i : Bool × U128 × Int} (h : IsIn q i) (r : F80 × Status) (hr : rndXP pc rm i.1 i.2.1 i.2.2 = some r) :
    q ≠ 0 ∧ r = pcR pc rm q := by
  refine ⟨h.ne_zero (rndXP_pos pc hpc rm _ _ _ r hr), ?_⟩
  obtain ⟨n, d, k, hd, hq, hc, hbig⟩ := h
  rw [hq]; exact rndXP_correct pc hpc rm _ _ _ n d k hd hc hbig r hr


end

theorem addBitsPC_ne (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) :
    addBitsPC pc rm = addBitsP pc rm := by cases pc <;> first | rfl | exact absurd rfl hpc
theorem subBitsPC_ne (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) :
    subBitsPC pc rm = subBitsP pc rm := by cases pc <;> first | rfl | exact absurd rfl hpc
theorem mulBitsPC_ne (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) :
    mulBitsPC pc rm = mulBitsP pc rm := by cases pc <;> first | rfl | exact absurd rfl hpc
theorem divBitsPC_ne (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) :
    divBitsPC pc rm = divBitsP pc rm := by cases pc <;> first | rfl | exact absurd rfl hpc
theorem sqrtBitsPC_ne (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) :
    sqrtBitsPC pc rm = sqrtBitsP pc rm := by cases pc <;> first | rfl | exact absurd rfl hpc

theorem pcFinite_ne (pc : Precision) (rm : RoundingMode) (q : Rat) (zs : Bool) (hq : q ≠ 0) :
    pcFinite pc rm q zs = pcRoundBits pc rm q := by
  unfold pcFinite; rw [ite_eq_right hq]

section
variable {a b : Bits fmt} {s1 s2 : Bool} {e1 e2 : Nat} {m1 m2 : UInt64}

/-- **Addition at single and double.** -/
theorem addWP_spec (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (ha : FinOp a s1 e1 m1)
    (hb : FinOp b s2 e2 m2) (r : F80 × Status) (h : addWP pc rm s1 e1 m1 s2 e2 m2 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63)) r =
      arith2 (addBitsPC pc rm) (· + ·) (some (a, false)) (some (b, false)) := by
  have hin := addInP_spec (s1 := s1) (s2 := s2) (decode a) (decode b) ha.sig ha.qexp
    (by rw [decode_sign]; exact ha.sign)
    hb.sig hb.qexp (by rw [decode_sign]; exact hb.sign) ha.e1 hb.e1 ha.m1 hb.m1
  obtain ⟨hq0, hr⟩ := rndXP_in pc hpc rm hin r h
  unfold arith2
  simp only []
  rw [addBitsPC_ne pc hpc]
  unfold addBitsP
  rw [unpack2_keep _ _ a b (Or.inl rfl) (Or.inl rfl), propagate_none2 ha.isNaN hb.isNaN]
  obtain ⟨be1, fr1, hd1, -⟩ := ha.fin
  obtain ⟨be2, fr2, hd2, -⟩ := hb.fin
  rw [hd1, hd2] at hq0 hr
  simp only [hd1, hd2, denormalFlag2, ha.isSubnormal, hb.isSubnormal]
  rw [pcFinite_ne _ _ _ _ hq0, hr]
  exact orDE_spec _ _ _ _

/-- **Subtraction at single and double.** -/
theorem subWP_spec (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (ha : FinOp a s1 e1 m1)
    (hb : FinOp b s2 e2 m2) (r : F80 × Status) (h : addWP pc rm s1 e1 m1 (!s2) e2 m2 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63)) r =
      arith2 (subBitsPC pc rm) (· - ·) (some (a, false)) (some (b, false)) := by
  obtain ⟨be1, fr1, hd1, -⟩ := ha.fin
  obtain ⟨be2, fr2, hd2, -⟩ := hb.fin
  have hy0 := hd2 ▸ hb.sig
  have hyq0 := hd2 ▸ hb.qexp
  have hy : (Value.finite (!s2) be2 fr2 : Value fmt).sig = m2.toNat := hy0
  have hyq : (Value.finite (!s2) be2 fr2 : Value fmt).qexp = (e2 : Int) - 16446 := hyq0
  have hin := addInP_spec (s1 := s1) (s2 := !s2) (decode a) (Value.finite (!s2) be2 fr2) ha.sig ha.qexp
    (by rw [decode_sign]; exact ha.sign) hy hyq rfl ha.e1 hb.e1 ha.m1 hb.m1
  obtain ⟨hq0, hr⟩ := rndXP_in pc hpc rm hin r h
  rw [rat_finite_not, ← Rat.sub_eq_add_neg, hd1] at hq0 hr
  unfold arith2
  simp only []
  rw [subBitsPC_ne pc hpc]
  unfold subBitsP
  rw [unpack2_keep _ _ a b (Or.inl rfl) (Or.inl rfl), propagate_none2 ha.isNaN hb.isNaN]
  simp only [hd1, hd2, denormalFlag2, ha.isSubnormal, hb.isSubnormal]
  rw [pcFinite_ne _ _ _ _ hq0, hr]
  exact orDE_spec _ _ _ _

/-- **Multiplication at single and double.** -/
theorem mulWP_spec (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (ha : FinOp a s1 e1 m1)
    (hb : FinOp b s2 e2 m2) (r : F80 × Status) (h : mulWP pc rm s1 e1 m1 s2 e2 m2 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63)) r =
      arith2 (mulBitsPC pc rm) (· * ·) (some (a, false)) (some (b, false)) := by
  obtain ⟨hq0, hr⟩ := rndXP_in pc hpc rm (mulInP_spec ha hb) r h
  unfold arith2
  simp only []
  rw [mulBitsPC_ne pc hpc]
  unfold mulBitsP
  rw [unpack2_keep _ _ a b (Or.inl rfl) (Or.inl rfl), propagate_none2 ha.isNaN hb.isNaN]
  obtain ⟨be1, fr1, hd1, -⟩ := ha.fin
  obtain ⟨be2, fr2, hd2, -⟩ := hb.fin
  rw [hd1, hd2] at hq0 hr
  simp only [hd1, hd2, denormalFlag2, ha.isSubnormal, hb.isSubnormal]
  rw [pcFinite_ne _ _ _ _ hq0, hr]
  exact orDE_spec _ _ _ _

/-- **Division at single and double.** -/
theorem divWP_spec (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (ha : FinOp a s1 e1 m1)
    (hb : FinOp b s2 e2 m2) (r : F80 × Status) (h : divWP pc rm s1 e1 m1 s2 e2 m2 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63)) r =
      arith2 (divBitsPC pc rm) (· / ·) (some (a, false)) (some (b, false)) := by
  unfold divWP at h
  split at h
  · simp at h
  rename_i i hi
  obtain ⟨hq0, hr⟩ := rndXP_in pc hpc rm (divInP_spec ha hb i hi) r h
  unfold arith2
  simp only []
  rw [divBitsPC_ne pc hpc]
  unfold divBitsP
  rw [unpack2_keep _ _ a b (Or.inl rfl) (Or.inl rfl), propagate_none2 ha.isNaN hb.isNaN]
  have hz := hb.isZero
  obtain ⟨be1, fr1, hd1, -⟩ := ha.fin
  obtain ⟨be2, fr2, hd2, -⟩ := hb.fin
  rw [hd2] at hz
  rw [hd1, hd2] at hq0 hr
  simp only [hd1, hd2, hz, denormalFlag2, ha.isSubnormal, hb.isSubnormal,
    Bool.false_eq_true, ite_false]
  rw [pcFinite_ne _ _ _ _ hq0, hr]
  exact orDE_spec _ _ _ _

end

/-! ## The operand forms at single and double -/

/-- The kernel of an arithmetic instruction at single or double. -/
@[inline] def opWP (op : ArithOp) (pc : Precision) (rm : RoundingMode) (s1 : Bool) (e1 : Nat)
    (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) : Option (F80 × Status) :=
  match op with
  | .add => addWP pc rm s1 e1 m1 s2 e2 m2
  | .sub => addWP pc rm s1 e1 m1 (!s2) e2 m2
  | .subr => addWP pc rm s2 e2 m2 (!s1) e1 m1
  | .mul => mulWP pc rm s1 e1 m1 s2 e2 m2
  | .div => divWP pc rm s1 e1 m1 s2 e2 m2
  | .divr => divWP pc rm s2 e2 m2 s1 e1 m1

section
variable {a b : Bits fmt} {s1 s2 : Bool} {e1 e2 : Nat} {m1 m2 : UInt64}

theorem opWP_spec (op : ArithOp) (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode)
    (ha : FinOp a s1 e1 m1) (hb : FinOp b s2 e2 m2) (r : F80 × Status)
    (h : opWP op pc rm s1 e1 m1 s2 e2 m2 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63)) r =
      X87.arithPC op pc rm (some (a, false)) (some (b, false)) := by
  cases op <;> simp only [opWP] at h <;> simp only [X87.arithPC, X87.addPC, X87.subPC, X87.mulPC, X87.divPC]
  · exact addWP_spec pc hpc rm ha hb r h
  · exact subWP_spec pc hpc rm ha hb r h
  · rw [Bool.or_comm]; exact subWP_spec pc hpc rm hb ha r h
  · exact mulWP_spec pc hpc rm ha hb r h
  · exact divWP_spec pc hpc rm ha hb r h
  · rw [Bool.or_comm]; exact divWP_spec pc hpc rm hb ha r h

end

theorem arithPC_mark (op : ArithOp) (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) (da db : Bool)
    (ha : a.isNaN = false) (hb : b.isNaN = false) :
    X87.arithPC op pc rm (some (a, da)) (some (b, db)) =
      markR (da || db) (X87.arithPC op pc rm (some (a, false)) (some (b, false))) := by
  cases op
  · exact arith2_mark _ _ a b da db ha hb
  · exact arith2_mark _ _ a b da db ha hb
  · rw [Bool.or_comm]; exact arith2_mark _ _ b a db da hb ha
  · exact arith2_mark _ _ a b da db ha hb
  · exact arith2_mark _ _ a b da db ha hb
  · rw [Bool.or_comm]; exact arith2_mark _ _ b a db da hb ha

/-- The fast path on two registers' words at single or double, else `slow`. -/
@[inline] def twoWP (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow : Unit → F80 × Status) : F80 × Status :=
  match finW x, finW y with
  | some (s1, e1, m1, d1), some (s2, e2, m2, d2) =>
    match opWP op pc rm s1 e1 m1 s2 e2 m2 with
    | some r => markR (d1 || d2) (orDE (decide (m1 < 0x8000000000000000) || decide (m2 < 0x8000000000000000)) r)
    | none => slow ()
  | _, _ => slow ()

theorem twoWP_eq (op : ArithOp) (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (x y : F80)
    (slow : Unit → F80 × Status) (h : slow () = X87.arithPC op pc rm (reg x) (reg y)) :
    twoWP op pc rm x y slow = slow () := by
  unfold twoWP
  split
  · rename_i s1 e1 m1 d1 s2 e2 m2 d2 hx hy
    split
    · rename_i r hr
      rw [h]
      obtain ⟨a, ra, na⟩ := finW_spec x hx
      obtain ⟨b, rb, nb⟩ := finW_spec y hy
      rw [ra, rb, arithPC_mark op pc rm a b d1 d2 na.isNaN nb.isNaN, ← opWP_spec op pc hpc rm na nb r hr]
      simp only [UInt64.lt_iff_toNat_lt, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
    · rfl
  · rfl

/-- An arithmetic instruction under precision control by the
specification: the fallback of the fast paths at single and double. -/
@[noinline] def arithRefP (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) :
    F80 × Status :=
  X87.arithPC op pc rm x y

/-- An arithmetic instruction on operands at single or double: the kernels
on two unmarked operands. -/
@[inline] def opBP (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  match x, y with
  | some (a, false), some (b, false) =>
    twoWP op pc rm (ofCanon a) (ofCanon b) (fun _ => arithRefP op pc rm x y)
  | _, _ => arithRefP op pc rm x y

theorem opBP_eq (op : ArithOp) (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (x y : Operand) :
    opBP op pc rm x y = X87.arithPC op pc rm x y := by
  unfold opBP
  split
  · rw [twoWP_eq _ _ hpc _ _ _ _ (by rw [reg_ofCanon, reg_ofCanon]; rfl)]; rfl
  · rfl

/-! ## The instructions -/

/-- An arithmetic instruction on operands under precision control: at
extended the milestone 20c fast path. -/
def arithPC (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  match pc with
  | .extended => Fast.arith op rm x y
  | .single => opBP op .single rm x y
  | .double => opBP op .double rm x y

theorem arithPC_eq (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) :
    arithPC op pc rm x y = X87.arithPC op pc rm x y := by
  cases pc
  · exact opBP_eq op _ (by decide) rm x y
  · exact opBP_eq op _ (by decide) rm x y
  · rw [X87.arithPC_extended]; exact Fast.arith_eq op rm x y

def addPC (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status := arithPC .add pc rm x y
def subPC (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status := arithPC .sub pc rm x y
def mulPC (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status := arithPC .mul pc rm x y
def divPC (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status := arithPC .div pc rm x y

theorem addPC_eq (pc : Precision) (rm : RoundingMode) (x y : Operand) :
    addPC pc rm x y = X87.addPC pc rm x y := arithPC_eq .add pc rm x y
theorem subPC_eq (pc : Precision) (rm : RoundingMode) (x y : Operand) :
    subPC pc rm x y = X87.subPC pc rm x y := arithPC_eq .sub pc rm x y
theorem mulPC_eq (pc : Precision) (rm : RoundingMode) (x y : Operand) :
    mulPC pc rm x y = X87.mulPC pc rm x y := arithPC_eq .mul pc rm x y
theorem divPC_eq (pc : Precision) (rm : RoundingMode) (x y : Operand) :
    divPC pc rm x y = X87.divPC pc rm x y := arithPC_eq .div pc rm x y

/-- The register form at single or double. -/
@[inline] def arithRegP (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : F80) : F80 × Status :=
  twoWP op pc rm dst src (fun _ => arithRefP op pc rm (reg dst) (reg src))

def arithRegPC (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : F80) : F80 × Status :=
  match pc with
  | .extended => Fast.arithReg op rm dst src
  | .single => arithRegP op .single rm dst src
  | .double => arithRegP op .double rm dst src

theorem arithRegP_eq (op : ArithOp) (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode)
    (dst src : F80) : arithRegP op pc rm dst src = X87.arithRegPC op pc rm dst src := by
  unfold arithRegP
  rw [twoWP_eq _ _ hpc _ _ _ _ rfl]; rfl

theorem arithRegPC_eq (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : F80) :
    arithRegPC op pc rm dst src = X87.arithRegPC op pc rm dst src := by
  cases pc
  · exact arithRegP_eq op _ (by decide) rm dst src
  · exact arithRegP_eq op _ (by decide) rm dst src
  · rw [X87.arithRegPC_extended]; exact Fast.arithReg_eq op rm dst src

/-- `op m32fp` at single or double. -/
@[inline] def arithM32P (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) :
    F80 × Status :=
  let be := bexp32W m
  if be != 0 && be != 255 then
    twoWP op pc rm st0 (Fast.fld32 m).1 (fun _ => arithRefP op pc rm (reg st0) (mem32 m))
  else arithRefP op pc rm (reg st0) (mem32 m)

def arithM32PC (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) :
    F80 × Status :=
  match pc with
  | .extended => Fast.arithM32 op rm st0 m
  | .single => arithM32P op .single rm st0 m
  | .double => arithM32P op .double rm st0 m

theorem arithM32P_eq (op : ArithOp) (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode)
    (st0 : F80) (m : BitVec 32) : arithM32P op pc rm st0 m = X87.arithM32PC op pc rm st0 m := by
  unfold arithM32P
  simp only
  split
  · rename_i hc
    replace hc := bexp32W_ne m hc
    rw [twoWP_eq _ _ hpc _ _ _ _ (by rw [reg_fld32 m hc.1 hc.2]; rfl)]; rfl
  · rfl

theorem arithM32PC_eq (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) :
    arithM32PC op pc rm st0 m = X87.arithM32PC op pc rm st0 m := by
  cases pc
  · exact arithM32P_eq op _ (by decide) rm st0 m
  · exact arithM32P_eq op _ (by decide) rm st0 m
  · rw [X87.arithM32PC_extended]; exact Fast.arithM32_eq op rm st0 m

/-- `op m64fp` at single or double. -/
@[inline] def arithM64P (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) :
    F80 × Status :=
  let be := bexp64W m
  if be != 0 && be != 2047 then
    twoWP op pc rm st0 (Fast.fld64 m).1 (fun _ => arithRefP op pc rm (reg st0) (mem64 m))
  else arithRefP op pc rm (reg st0) (mem64 m)

def arithM64PC (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) :
    F80 × Status :=
  match pc with
  | .extended => Fast.arithM64 op rm st0 m
  | .single => arithM64P op .single rm st0 m
  | .double => arithM64P op .double rm st0 m

theorem arithM64P_eq (op : ArithOp) (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode)
    (st0 : F80) (m : BitVec 64) : arithM64P op pc rm st0 m = X87.arithM64PC op pc rm st0 m := by
  unfold arithM64P
  simp only
  split
  · rename_i hc
    replace hc := bexp64W_ne m hc
    rw [twoWP_eq _ _ hpc _ _ _ _ (by rw [reg_fld64 m hc.1 hc.2]; rfl)]; rfl
  · rfl

theorem arithM64PC_eq (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) :
    arithM64PC op pc rm st0 m = X87.arithM64PC op pc rm st0 m := by
  cases pc
  · exact arithM64P_eq op _ (by decide) rm st0 m
  · exact arithM64P_eq op _ (by decide) rm st0 m
  · rw [X87.arithM64PC_extended]; exact Fast.arithM64_eq op rm st0 m

/-- `fiop m16int`, `m32int` at single or double. -/
@[inline] def arithIntP (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80)
    (n : BitVec w) : F80 × Status :=
  twoWP op pc rm st0 (Fast.fild w n).1 (fun _ => arithRefP op pc rm (reg st0) (memInt w n))

def arithIntPC (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w) :
    F80 × Status :=
  match pc with
  | .extended => Fast.arithInt op rm w st0 n
  | .single => arithIntP op .single rm w st0 n
  | .double => arithIntP op .double rm w st0 n

theorem arithIntP_eq (op : ArithOp) (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (w : Nat)
    (st0 : F80) (n : BitVec w) : arithIntP op pc rm w st0 n = X87.arithIntPC op pc rm w st0 n := by
  unfold arithIntP
  rw [twoWP_eq _ _ hpc _ _ _ _ (by rw [reg_fild]; rfl)]; rfl

theorem arithIntPC_eq (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80)
    (n : BitVec w) : arithIntPC op pc rm w st0 n = X87.arithIntPC op pc rm w st0 n := by
  cases pc
  · exact arithIntP_eq op _ (by decide) rm w st0 n
  · exact arithIntP_eq op _ (by decide) rm w st0 n
  · rw [X87.arithIntPC_extended]; exact Fast.arithInt_eq op rm w st0 n

end Fast
end X87
end X86Float
