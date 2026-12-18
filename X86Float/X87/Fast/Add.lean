/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Round
public import IEEEFloat.Fast.Add
public import X86Float.X87.Spec.Arith

open IEEEFloat

@[expose] public section

/-!
# Fast x87 addition and subtraction

Both operands normal (`NormOp`): order them by magnitude, place the larger
significand `m₁` at `m₁ · 2^63` in 128 bits, shift the smaller one's
`m₂ · 2^63` right by the exponent difference `d` with a sticky bit
(`U128.shrSticky`, round to odd), add or subtract, and round with `rnd`.

As for binary64 (`IEEEFloat.Fast.Add`), round-to-odd commutes with adding
or subtracting the even `m₁ · 2^63 · 2^d` (`rto_add_even`, `rto_sub_even`),
so the 128-bit sum is the round-to-odd compression of the exact sum at
quantum `2^(q₁ - 63)`.  For `d ≤ 63` nothing is shifted out and the sum is
exact; otherwise it is at least `2^126 - 2^63 - 1`, far more than the 66
bits `rnd_correct` needs.  A zero sum (exact cancellation) is declined by
`rnd`, so the sign of zero is the reference's.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-! ## Normal operands -/

/-- A normal operand of the x87 format: sign `s`, biased exponent `e` in
`[1, 32766]`, significand `m` (integer bit included). -/
structure NormOp (a : Bits fmt) (s : Bool) (e : Nat) (m : UInt64) : Prop where
  dec : decode a = .finite s e (m.toNat - 2 ^ 63)
  e1 : 1 ≤ e
  e2 : e ≤ 32766
  m1 : 2 ^ 63 ≤ m.toNat

section
variable {a : Bits fmt} {s : Bool} {e : Nat} {m : UInt64}

theorem NormOp.sig (h : NormOp a s e m) : (decode a).sig = m.toNat := by
  rw [h.dec]
  show (if e = 0 then _ else 2 ^ fmt.fracBits + _) = _
  rw [ite_eq_right (by have := h.e1; lia), fracBits_eq]
  have := h.m1; lia

theorem NormOp.qexp (h : NormOp a s e m) : (decode a).qexp = (e : Int) - 16446 := by
  rw [h.dec]
  show ((max e 1 : Nat) : Int) - (fmt.bias : Int) - (fmt.fracBits : Int) = _
  rw [bias_eq, fracBits_eq]; have := h.e1; lia

theorem NormOp.sign (h : NormOp a s e m) : a.sign = s := by
  rw [← decode_sign, h.dec]; rfl

theorem NormOp.isNaN (h : NormOp a s e m) : a.isNaN = false := isNaN_of_finite h.dec

theorem NormOp.isSubnormal (h : NormOp a s e m) : a.isSubnormal = false := by
  have := isSubnormal_of_finite h.dec
  rw [this]; have := h.e1; simp; lia

theorem NormOp.isZero (h : NormOp a s e m) : (decode a).isZero = false := by
  rw [h.dec]; exact isZero_finite_nz (Or.inl (by have := h.e1; lia))

end

/-! ## Finite nonzero operands -/

/-- A finite nonzero operand of the x87 format (normal or subnormal): sign
`s`, `e = max(bexp, 1)` (so the quantum is `2^(e - 16446)`), significand `m`
(`2^63 + frac` for a normal, `frac` for a subnormal). -/
structure FinOp (a : Bits fmt) (s : Bool) (e : Nat) (m : UInt64) : Prop where
  fin : ∃ be fr, decode a = .finite s be fr ∧ max be 1 = e ∧
    (if be = 0 then fr else 2 ^ 63 + fr) = m.toNat ∧ fr < 2 ^ 63
  e2 : e ≤ 32766
  nz : m.toNat ≠ 0

section
variable {a : Bits fmt} {s : Bool} {e : Nat} {m : UInt64}

theorem NormOp.finOp (h : NormOp a s e m) : FinOp a s e m :=
  ⟨⟨e, m.toNat - 2 ^ 63, h.dec, by have := h.e1; lia, by
    rw [ite_eq_right (by have := h.e1; lia)]; have := h.m1; lia, by have := m.toNat_lt; have := h.m1; lia⟩,
    h.e2, by have := h.m1; lia⟩

theorem FinOp.e1 (h : FinOp a s e m) : 1 ≤ e := by
  obtain ⟨be, fr, _, he, _⟩ := h.fin; lia

theorem FinOp.sig (h : FinOp a s e m) : (decode a).sig = m.toNat := by
  obtain ⟨be, fr, hd, _, hm, _⟩ := h.fin
  rw [hd, ← hm]
  show (if be = 0 then _ else 2 ^ fmt.fracBits + _) = _
  rw [fracBits_eq]

theorem FinOp.qexp (h : FinOp a s e m) : (decode a).qexp = (e : Int) - 16446 := by
  obtain ⟨be, fr, hd, he, _⟩ := h.fin
  rw [hd]
  show ((max be 1 : Nat) : Int) - (fmt.bias : Int) - (fmt.fracBits : Int) = _
  rw [bias_eq, fracBits_eq, he]; lia

theorem FinOp.sign (h : FinOp a s e m) : a.sign = s := by
  obtain ⟨be, fr, hd, _⟩ := h.fin
  rw [← decode_sign, hd]; rfl

theorem FinOp.isNaN (h : FinOp a s e m) : a.isNaN = false := by
  obtain ⟨be, fr, hd, _⟩ := h.fin
  exact isNaN_of_finite hd

theorem FinOp.isSubnormal (h : FinOp a s e m) : a.isSubnormal = decide (m.toNat < 2 ^ 63) := by
  obtain ⟨be, fr, hd, _, hm, hfr⟩ := h.fin
  rw [isSubnormal_of_finite hd]
  have := h.nz
  by_cases hb : be = 0
  · subst hb; simp at hm; subst hm; simp; lia
  · rw [ite_eq_right hb] at hm; simp; lia

theorem FinOp.isZero (h : FinOp a s e m) : (decode a).isZero = false := by
  obtain ⟨be, fr, hd, _, hm, _⟩ := h.fin
  rw [hd]; refine isZero_finite_nz ?_
  have := h.nz
  by_cases hb : be = 0
  · rw [ite_eq_left hb] at hm; right; lia
  · left; exact hb

/-- An operand of quantum above `2^-16445` is normal. -/
theorem FinOp.m1 (h : FinOp a s e m) (he : 2 ≤ e) : 2 ^ 63 ≤ m.toNat := by
  obtain ⟨be, fr, _, hbe, hm, _⟩ := h.fin
  rw [ite_eq_right (by lia)] at hm; lia

theorem FinOp.dec' (h : FinOp a s e m) : ∃ v : Value fmt, decode a = v ∧ v.sig = m.toNat ∧
    v.qexp = (e : Int) - 16446 ∧ v.sign = s := by
  refine ⟨decode a, rfl, h.sig, h.qexp, ?_⟩
  rw [decode_sign]; exact h.sign

end

/-- No NaN operand: the x87 NaN rule selects nothing. -/
theorem propagate_none2 {a b : Bits fmt} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    x87Policy.nan.nan2 a b = none := by
  show propagate [a, b] = none
  unfold propagate
  simp [List.filter, ha, hb]

/-- The x87 denormal flag of normal operands is clear. -/
theorem denormalFlag_norm2 {a b : Bits fmt} (ha : a.isSubnormal = false)
    (hb : b.isSubnormal = false) : x87Policy.denormalFlag fmt [a, b] = {} := by
  simp [Policy.denormalFlag, Spec.denormalFlag, ha, hb]

theorem markDE_false (ops : List (Bits fmt)) (fl : Flags) : markDE false ops fl = fl := by
  simp [markDE]

/-- Set the denormal flag of a result when `u` (a subnormal operand). -/
@[inline] def orDE (u : Bool) (r : Ext × Status) : Ext × Status :=
  if u then (r.1, { r.2 with flags := r.2.flags ||| { denormal := true } }) else r

/-- A result with the denormal flag of subnormal operands or-ed in. -/
theorem orDE_spec (u : Bool) (F : Bits fmt) (fl : Flags) (q : Rat) :
    orDE u (Ext.ofBits (ofCanon F), { flags := fl, c1 := roundedUp q (decode F) fl }) =
      (Ext.ofBits (ofCanon F), { flags := fl ||| { denormal := u }, c1 := roundedUp q (decode F) (fl ||| { denormal := u }) }) := by
  cases u
  · simp only [orDE, Bool.false_eq_true, ite_false]
    rw [show ({ denormal := false } : Flags) = {} from rfl, Flags.or_empty]
  · simp only [orDE, ite_true]
    congr 2
    unfold roundedUp
    have : (fl ||| ({ denormal := true } : Flags)).precision = fl.precision := by
      show (fl.precision || false) = fl.precision
      rw [Bool.or_false]
    rw [this]

/-! ## The kernel -/

/-- `m · 2^63` as a 128-bit word. -/
@[inline] def up63 (m : UInt64) : U128 := ⟨m >>> 1, m <<< 63⟩

theorem up63_toNat (m : UInt64) : (up63 m).toNat = m.toNat * 2 ^ 63 := by
  unfold up63 U128.toNat
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
  simp only [show (1 : UInt64).toNat % 64 = 1 from rfl, show (63 : UInt64).toNat % 64 = 63 from rfl,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h := Nat.div_add_mod m.toNat 2
  have hlt := m.toNat_lt
  have : m.toNat % 2 * 2 ^ 63 % 2 ^ 64 = m.toNat % 2 * 2 ^ 63 := by
    apply Nat.mod_eq_of_lt; have := Nat.mod_lt m.toNat (show 0 < 2 by decide); lia
  have e : m.toNat * 2 ^ 63 % 2 ^ 64 = m.toNat % 2 * 2 ^ 63 := by
    conv => lhs; rw [← h]
    rw [Nat.add_mul, show 2 * (m.toNat / 2) * 2 ^ 63 = m.toNat / 2 * 2 ^ 64 by
      rw [Nat.mul_comm 2, Nat.mul_assoc], Nat.add_comm, Nat.add_mul_mod_self_right, this]
  rw [e]
  conv => rhs; rw [← h]
  rw [Nat.add_mul, show 2 * (m.toNat / 2) * 2 ^ 63 = m.toNat / 2 * 2 ^ 64 by
    rw [Nat.mul_comm 2, Nat.mul_assoc]]

/-- The sum of `(-1)^s₁ · m₁ · 2^(e₁ - 16446)` and `(-1)^s₂ · m₂ · 2^(e₂ - 16446)`,
the first not smaller in magnitude. -/
@[inline] def addCore (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool)
    (e2 : Nat) (m2 : UInt64) : Option (Ext × Status) :=
  let X := up63 m1
  let Y := U128.shrSticky (up63 m2) (e1 - e2)
  let S := if s1 == s2 then U128.add X Y else U128.sub X Y
  rndX rm s1 S ((e1 : Int) - 16446 - 63)

/-- The sum of two normal operands, ordered by magnitude. -/
@[noinline] def addW (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat)
    (m2 : UInt64) : Option (Ext × Status) :=
  if e2 < e1 || (e1 == e2 && m2 ≤ m1) then addCore rm s1 e1 m1 s2 e2 m2
  else addCore rm s2 e2 m2 s1 e1 m1

/-! ## Correctness -/

theorem pow_ratio63 (A d : Nat) :
    (scale A 1 (63 - (d : Int))).1 * 2 ^ d = A * 2 ^ 63 * (scale A 1 (63 - (d : Int))).2 := by
  rw [scale_eq]; simp only [Nat.one_mul]
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; lia

/-- The kernel on ordered operands: the reference rounding of the exact sum
`A · 2^q₂` (`A = m₁ · 2^d ± m₂`). -/
theorem addCore_spec (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat)
    (m2 : UInt64) (hm1 : e2 < e1 → 2 ^ 63 ≤ m1.toNat) (hord : e2 < e1 ∨ (e1 = e2 ∧ m2.toNat ≤ m1.toNat))
    (F : Ext) (st : Status) (h : addCore rm s1 e1 m1 s2 e2 m2 = some (F, st)) :
    let A := if s1 = s2 then m1.toNat * 2 ^ (e1 - e2) + m2.toNat
      else m1.toNat * 2 ^ (e1 - e2) - m2.toNat
    0 < A ∧ (F, st) = (Ext.ofBits (ofCanon (roundBitsP x87Policy fmt rm s1 A 1 ((e2 : Int) - 16446)).1),
      { flags := (roundBitsP x87Policy fmt rm s1 A 1 ((e2 : Int) - 16446)).2,
        c1 := roundedUp (Value.signRat s1 * ((A : Rat) / (1 : Nat)) * 2 ^ ((e2 : Int) - 16446))
          (decode (roundBitsP x87Policy fmt rm s1 A 1 ((e2 : Int) - 16446)).1)
          (roundBitsP x87Policy fmt rm s1 A 1 ((e2 : Int) - 16446)).2 }) := by
  intro A
  unfold addCore at h
  simp only at h
  obtain ⟨d, hd⟩ : ∃ d, e1 - e2 = d := ⟨_, rfl⟩
  have hde : e1 = e2 + d := by
    rcases hord with h' | h'
    · lia
    · lia
  rw [hd] at h
  simp only [A, hd]
  have hm1d : 0 < d → 2 ^ 63 ≤ m1.toNat := fun h0 => hm1 (by lia)
  have hm1lt := m1.toNat_lt
  have hm2lt := m2.toNat_lt
  have hT : 0 < 2 ^ d := Nat.two_pow_pos d
  have hX := up63_toNat m1
  have hY : (U128.shrSticky (up63 m2) d).toNat = rto (m2.toNat * 2 ^ 63) (2 ^ d) := by
    rw [U128.shrSticky_toNat, up63_toNat]
  generalize U128.shrSticky (up63 m2) d = Y at hY h
  generalize up63 m1 = X at hX h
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
  -- the compressed sum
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
  generalize (if (s1 == s2) = true then U128.add X Y else U128.sub X Y) = S at hS hbig h
  have hrto : S.toNat = rtoAt (if s1 = s2 then m1.toNat * 2 ^ d + m2.toNat else m1.toNat * 2 ^ d - m2.toNat)
      1 ((e2 : Int) - 16446 - ((e1 : Int) - 16446 - 63)) := by
    rw [hS]; unfold rtoAt
    rw [show (e2 : Int) - 16446 - ((e1 : Int) - 16446 - 63) = 63 - (d : Int) by lia]
    exact rto_ratio hT (scale_den_pos _ _ _ Nat.one_pos) (pow_ratio63 _ d).symm
  refine ⟨?_, ?_⟩
  · have h0 := rndX_pos rm s1 S _ (F, st) h
    rw [hS] at h0
    false_or_by_contra; rename_i hA
    have : (if s1 = s2 then m1.toNat * 2 ^ d + m2.toNat else m1.toNat * 2 ^ d - m2.toNat) = 0 := by lia
    rw [this, Nat.zero_mul, rto_eq] at h0; simp at h0
  exact rndX_correct rm s1 S _ _ 1 _ Nat.one_pos hrto (by
    by_cases hd64 : 64 ≤ d
    · exact Or.inl (hbig hd64)
    · right
      rw [show (e2 : Int) - 16446 - ((e1 : Int) - 16446 - 63) = 63 - (d : Int) by lia, scale_eq]
      have : (-(63 - (d : Int))).toNat = 0 := by lia
      simp [this, Nat.mod_one]) F st h

end Fast
end X87
end X86Float
