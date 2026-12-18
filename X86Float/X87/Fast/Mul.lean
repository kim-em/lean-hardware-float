/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Add

open IEEEFloat

@[expose] public section

/-!
# Fast x87 multiplication, and the sum and product at the operation level

Multiplication of normal operands: the exact 128-bit product of the 64-bit
significands (`U128.mul64`), rounded by `rnd` (an exact compression).  This
file also states the two-operand kernels at the level of the specification
(`addW_spec`, `mulW_spec`): a result of the kernel is `arith2` of the
generic operation, with its flags and `C1`.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-- The product of two normal operands. -/
@[noinline] def mulW (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat)
    (m2 : UInt64) : Option (Ext × Status) :=
  rndX rm (s1 != s2) (U128.mul64 m1 m2) ((e1 : Int) + e2 - 32892)

theorem signRat_div_one (s : Bool) (n : Nat) (k : Int) :
    Value.signRat s * ((n : Rat) / ((1 : Nat) : Rat)) * 2 ^ k = Value.signRat s * (n : Rat) * 2 ^ k := by
  congr 2; rw [Rat.div_def, show ((1 : Nat) : Rat)⁻¹ = 1 by decide +kernel, Rat.mul_one]

theorem rtoAt_one_zero (n : Nat) (k : Int) : rtoAt n 1 ((k : Int) - k) = n := by
  unfold rtoAt; rw [scale_eq, Int.sub_self]; simp [rto_eq, Nat.mod_one]

theorem exact_one_zero (n : Nat) (k : Int) : (scale n 1 (k - k)).1 % (scale n 1 (k - k)).2 = 0 := by
  rw [scale_eq, Int.sub_self]; simp [Nat.mod_one]

section
variable {a b : Bits fmt} {s s1 s2 : Bool} {e e1 e2 : Nat} {m m1 m2 : UInt64}

theorem NormOp.sig' (h : NormOp a s e m) : (Value.finite s e (m.toNat - 2 ^ 63) : Value fmt).sig = m.toNat := by
  rw [← h.dec]; exact h.sig

theorem NormOp.qexp' (h : NormOp a s e m) :
    (Value.finite s e (m.toNat - 2 ^ 63) : Value fmt).qexp = (e : Int) - 16446 := by
  rw [← h.dec]; exact h.qexp

theorem vsig (s : Bool) (e m : Nat) (he : 1 ≤ e) (hm : 2 ^ 63 ≤ m) :
    (Value.finite s e (m - 2 ^ 63) : Value fmt).sig = m := by
  show (if e = 0 then _ else 2 ^ fmt.fracBits + _) = m
  rw [ite_eq_right (by lia), fracBits_eq]; lia

theorem vqexp (s : Bool) (e m : Nat) (he : 1 ≤ e) :
    (Value.finite s e m : Value fmt).qexp = (e : Int) - 16446 := by
  show ((max e 1 : Nat) : Int) - (fmt.bias : Int) - (fmt.fracBits : Int) = _
  rw [bias_eq, fracBits_eq]; lia

/-- The kernel on ordered operands is the reference rounding of the exact
sum, for any sign of an exact zero (the kernel declines a zero sum). -/
private theorem addCore_sum (rm : RoundingMode) (s1 s2 : Bool) (e1 e2 : Nat) (m1 m2 : UInt64)
    (x y : Value fmt) (hx : x.sig = m1.toNat) (hxq : x.qexp = (e1 : Int) - 16446) (hxs : x.sign = s1)
    (hy : y.sig = m2.toNat) (hyq : y.qexp = (e2 : Int) - 16446) (hys : y.sign = s2)
    (hm1 : e2 < e1 → 2 ^ 63 ≤ m1.toNat)
    (hord : e2 < e1 ∨ (e1 = e2 ∧ m2.toNat ≤ m1.toNat)) (zs : Bool) (r : Ext × Status)
    (h : addCore rm s1 e1 m1 s2 e2 m2 = some r) :
    r = (Ext.ofBits (ofCanon (finiteIntP x87Policy fmt rm
          (sumExact fmt x y).1
          (sumExact fmt x y).2 zs).1),
        { flags := (finiteIntP x87Policy fmt rm
            (sumExact fmt x y).1
            (sumExact fmt x y).2 zs).2,
          c1 := roundedUp (x.rat + y.rat)
            (decode (finiteIntP x87Policy fmt rm
              (sumExact fmt x y).1
              (sumExact fmt x y).2 zs).1)
            (finiteIntP x87Policy fmt rm
              (sumExact fmt x y).1
              (sumExact fmt x y).2 zs).2 }) := by
  obtain ⟨F, st⟩ := r
  obtain ⟨hA, hr⟩ := addCore_spec rm s1 e1 m1 s2 e2 m2 hm1 hord F st h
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
  simp only [hd] at hr hA
  generalize hAd : (if s1 = s2 then m1.toNat * 2 ^ d + m2.toNat else m1.toNat * 2 ^ d - m2.toNat) = A
    at hr hA
  have hm2le : m2.toNat ≤ m1.toNat * 2 ^ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp; lia
    · have : 2 ≤ 2 ^ d := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) h0)
      have := Nat.mul_le_mul (show 2 ^ 63 ≤ m1.toNat by lia) this
      have := m2.toNat_lt; lia
  have hcast : (2 : Int) ^ d = ((2 ^ d : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have hSA : S = if s1 = true then -(A : Int) else (A : Int) := by
    rw [← hS, ← hAd]
    have := Int.natCast_mul m1.toNat (2 ^ d)
    cases s1 <;> cases s2 <;> simp only [ite_true, ite_false, Bool.false_eq_true,
      Bool.true_eq_false] <;> simp [Int.neg_mul] <;> (try rw [hcast]) <;> lia
  have hne : S ≠ 0 := by rw [hSA]; cases s1 <;> simp <;> lia
  have hneg : decide (S < 0) = s1 := by rw [hSA]; cases s1 <;> simp <;> lia
  have habs : S.natAbs = A := by rw [hSA]; cases s1 <;> simp
  have hq : (S : Rat) * 2 ^ ((e2 : Int) - 16446) =
      Value.signRat s1 * ((A : Rat) / ((1 : Nat) : Rat)) * 2 ^ ((e2 : Int) - 16446) := by
    rw [hSA, signRat_div_one]
    cases s1 <;> simp [Value.signRat, Rat.intCast_natCast] <;> grind
  unfold finiteIntP
  simp only [hne, ite_false, hneg, habs, hk']
  rw [hq]
  exact hr

/-- **The sum of two normal operands** is the reference rounding of the
exact sum, for any sign of an exact zero. -/
private theorem addW_sum (rm : RoundingMode) (s1 s2 : Bool) (e1 e2 : Nat) (m1 m2 : UInt64)
    (x y : Value fmt) (hx : x.sig = m1.toNat) (hxq : x.qexp = (e1 : Int) - 16446) (hxs : x.sign = s1)
    (hy : y.sig = m2.toNat) (hyq : y.qexp = (e2 : Int) - 16446) (hys : y.sign = s2)
    (h11 : 1 ≤ e1) (h21 : 1 ≤ e2) (hm1 : 2 ≤ e1 → 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ≤ e2 → 2 ^ 63 ≤ m2.toNat)
    (zs : Bool) (r : Ext × Status) (h : addW rm s1 e1 m1 s2 e2 m2 = some r) :
    r = (Ext.ofBits (ofCanon (finiteIntP x87Policy fmt rm
          (sumExact fmt x y).1
          (sumExact fmt x y).2 zs).1),
        { flags := (finiteIntP x87Policy fmt rm
            (sumExact fmt x y).1
            (sumExact fmt x y).2 zs).2,
          c1 := roundedUp (x.rat + y.rat)
            (decode (finiteIntP x87Policy fmt rm
              (sumExact fmt x y).1
              (sumExact fmt x y).2 zs).1)
            (finiteIntP x87Policy fmt rm
              (sumExact fmt x y).1
              (sumExact fmt x y).2 zs).2 }) := by
  unfold addW at h
  split at h
  · rename_i hord
    apply addCore_sum rm s1 s2 e1 e2 m1 m2 x y hx hxq hxs hy hyq hys (fun h => hm1 (by lia)) _ zs r h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
      UInt64.le_iff_toNat_le] at hord
    lia
  · rename_i hord
    have := addCore_sum rm s2 s1 e2 e1 m2 m1 y x hy hyq hys hx hxq hxs (fun h => hm2 (by lia)) (by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
        UInt64.le_iff_toNat_le, not_or, not_and, Nat.not_lt] at hord
      by_cases he : e1 = e2
      · subst he; have := hord.2 rfl; lia
      · lia) zs r h
    rw [this, sumExact_comm, Rat.add_comm]

/-- The denormal flag of two operands. -/
theorem denormalFlag2 (a b : Bits fmt) :
    x87Policy.denormalFlag fmt [a, b] = { denormal := a.isSubnormal || b.isSubnormal } := by
  unfold Policy.denormalFlag
  rw [show x87Policy.denormalOperand = true from rfl]
  simp [Spec.denormalFlag]

/-- **Addition of finite nonzero operands.** -/
theorem addW_spec (rm : RoundingMode) (ha : FinOp a s1 e1 m1) (hb : FinOp b s2 e2 m2)
    (r : Ext × Status) (h : addW rm s1 e1 m1 s2 e2 m2 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63)) r =
      Ext.lift (arith2 (Spec.add x87Policy fmt rm) (· + ·) (some (a, false)) (some (b, false))) := by
  unfold arith2
  simp only []
  rw [← Ref.add_eq_spec]
  unfold Ref.add
  rw [unpack2_keep _ _ a b (Or.inl rfl) (Or.inl rfl), propagate_none2 ha.isNaN hb.isNaN]
  obtain ⟨be1, fr1, hd1, -⟩ := ha.fin
  obtain ⟨be2, fr2, hd2, -⟩ := hb.fin
  have hx := hd1 ▸ ha.sig
  have hxq := hd1 ▸ ha.qexp
  have hy := hd2 ▸ hb.sig
  have hyq := hd2 ▸ hb.qexp
  simp only [hd1, hd2, denormalFlag2, ha.isSubnormal, hb.isSubnormal]
  rw [addW_sum rm s1 s2 e1 e2 m1 m2 _ _ hx hxq rfl hy hyq rfl ha.e1 hb.e1 ha.m1 hb.m1 _ r h]
  exact orDE_spec _ _ _ _

/-- **Subtraction of finite nonzero operands.** -/
theorem subW_spec (rm : RoundingMode) (ha : FinOp a s1 e1 m1) (hb : FinOp b s2 e2 m2)
    (r : Ext × Status) (h : addW rm s1 e1 m1 (!s2) e2 m2 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63)) r =
      Ext.lift (arith2 (Spec.sub x87Policy fmt rm) (· - ·) (some (a, false)) (some (b, false))) := by
  unfold arith2
  simp only []
  rw [← Ref.sub_eq_spec]
  unfold Ref.sub
  rw [unpack2_keep _ _ a b (Or.inl rfl) (Or.inl rfl), propagate_none2 ha.isNaN hb.isNaN]
  obtain ⟨be1, fr1, hd1, -⟩ := ha.fin
  obtain ⟨be2, fr2, hd2, -⟩ := hb.fin
  have hx := hd1 ▸ ha.sig
  have hxq := hd1 ▸ ha.qexp
  have hy0 := hd2 ▸ hb.sig
  have hyq0 := hd2 ▸ hb.qexp
  have hy : (Value.finite (!s2) be2 fr2 : Value fmt).sig = m2.toNat := hy0
  have hyq : (Value.finite (!s2) be2 fr2 : Value fmt).qexp = (e2 : Int) - 16446 := hyq0
  simp only [hd1, hd2, denormalFlag2, ha.isSubnormal, hb.isSubnormal]
  rw [Rat.sub_eq_add_neg, ← rat_finite_not]
  rw [addW_sum rm s1 (!s2) e1 e2 m1 m2 _ _ hx hxq rfl hy hyq rfl ha.e1 hb.e1 ha.m1 hb.m1 _ r h]
  exact orDE_spec _ _ _ _

/-- **Multiplication of finite nonzero operands.** -/
theorem mulW_spec (rm : RoundingMode) (ha : FinOp a s1 e1 m1) (hb : FinOp b s2 e2 m2)
    (r : Ext × Status) (h : mulW rm s1 e1 m1 s2 e2 m2 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63)) r =
      Ext.lift (arith2 (Spec.mul x87Policy fmt rm) (· * ·) (some (a, false)) (some (b, false))) := by
  unfold arith2
  simp only []
  rw [← Ref.mul_eq_spec]
  have hrat : (decode a).rat * (decode b).rat =
      Value.signRat (s1 != s2) * ((m1.toNat * m2.toNat : Nat) : Rat) * 2 ^ ((e1 : Int) + e2 - 32892) := by
    rw [rat_mul_rat, ha.sig, hb.sig, ha.qexp, hb.qexp, decode_sign, decode_sign, ha.sign, hb.sign]
    congr 2; lia
  rw [hrat]
  unfold Ref.mul
  rw [unpack2_keep _ _ a b (Or.inl rfl) (Or.inl rfl), propagate_none2 ha.isNaN hb.isNaN]
  obtain ⟨be1, fr1, hd1, -⟩ := ha.fin
  obtain ⟨be2, fr2, hd2, -⟩ := hb.fin
  have hx := hd1 ▸ ha.sig
  have hxq := hd1 ▸ ha.qexp
  have hy := hd2 ▸ hb.sig
  have hyq := hd2 ▸ hb.qexp
  simp only [hd1, hd2, ha.sign, hb.sign, hx, hy, hxq, hyq, denormalFlag2, ha.isSubnormal,
    hb.isSubnormal]
  have hp : m1.toNat * m2.toNat ≠ 0 := Nat.mul_ne_zero ha.nz hb.nz
  rw [ite_eq_right hp]
  obtain ⟨F, st⟩ := r
  have := rndX_correct rm (s1 != s2) (U128.mul64 m1 m2) ((e1 : Int) + e2 - 32892)
    (m1.toNat * m2.toNat) 1 ((e1 : Int) + e2 - 32892) Nat.one_pos
    (by rw [U128.mul64_toNat]; exact (rtoAt_one_zero _ _).symm)
    (Or.inr (exact_one_zero _ _)) F st h
  rw [this, signRat_div_one, show (e1 : Int) - 16446 + ((e2 : Int) - 16446) = (e1 : Int) + e2 - 32892 by lia]
  exact orDE_spec _ _ _ _

end

end Fast
end X87
end X86Float
