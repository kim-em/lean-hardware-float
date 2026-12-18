/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Arith

open IEEEFloat

@[expose] public section

/-!
# Fast x87 comparisons

Two normal operands `(-1)^s · m · 2^(e - 16446)` (`2^63 ≤ m < 2^64`)
compare by sign, then by `(e, m)` lexicographically, reversed for negative
operands; neither is a NaN or subnormal, so the comparison raises nothing.
Any other operand takes the specification.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-- The comparison of two normal operands from their fields. -/
@[noinline] def cmpW (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) :
    Spec.Cmp :=
  if s1 != s2 then (if s1 then .lt else .gt)
  else
    let lt := e1 < e2 || (e1 == e2 && m1 < m2)
    let gt := e2 < e1 || (e1 == e2 && m2 < m1)
    if s1 then (if lt then .gt else if gt then .lt else .eq)
    else (if lt then .lt else if gt then .gt else .eq)

theorem mag_lt (m1 m2 e1 e2 : Nat) (h1 : 2 ^ 63 ≤ m1) (h1' : m1 < 2 ^ 64) (h2 : 2 ^ 63 ≤ m2)
    (h2' : m2 < 2 ^ 64) :
    m1 * 2 ^ (e1 - min e1 e2) < m2 * 2 ^ (e2 - min e1 e2) ↔ e1 < e2 ∨ (e1 = e2 ∧ m1 < m2) := by
  rcases Nat.lt_trichotomy e1 e2 with h | h | h
  · have e0 : e1 - min e1 e2 = 0 := by lia
    rw [e0, Nat.pow_zero, Nat.mul_one]
    have : 2 ^ 1 ≤ 2 ^ (e2 - min e1 e2) := Nat.pow_le_pow_right (by decide) (by lia)
    have := Nat.mul_le_mul h2 this
    have e : (2 : Nat) ^ 63 * 2 ^ 1 = 2 ^ 64 := by decide
    constructor <;> intro _ <;> lia
  · subst h; simp
  · have e0 : e2 - min e1 e2 = 0 := by lia
    rw [e0, Nat.pow_zero, Nat.mul_one]
    have : 2 ^ 1 ≤ 2 ^ (e1 - min e1 e2) := Nat.pow_le_pow_right (by decide) (by lia)
    have := Nat.mul_le_mul h1 this
    have e : (2 : Nat) ^ 63 * 2 ^ 1 = 2 ^ 64 := by decide
    constructor <;> intro _ <;> lia

theorem sgn_mul (s : Bool) (m n : Nat) :
    (if s then -(m : Int) else m) * (2 : Int) ^ n = if s then -((m * 2 ^ n : Nat) : Int) else ((m * 2 ^ n : Nat) : Int) := by
  cases s <;> simp [Int.neg_mul, Int.natCast_mul, Int.natCast_pow]

section
variable {a b : Bits fmt} {s1 s2 : Bool} {e1 e2 : Nat} {m1 m2 : UInt64}

/-- **The reference comparison of normal operands.** -/
theorem cmp_norm (ha : NormOp a s1 e1 m1) (hb : NormOp b s2 e2 m2) :
    Spec.cmp fmt a b = cmpW s1 e1 m1 s2 e2 m2 := by
  rw [← cmp_eq_spec]
  unfold Ref.cmp
  simp only [ha.dec, hb.dec, Value.isNaN, Bool.or_false, Bool.false_eq_true, ite_false, Value.isInf,
    Int.lt_irrefl]
  unfold sint
  simp only [Value.sign, ha.sig', hb.sig', ha.qexp', hb.qexp']
  have e1' : ((e1 : Int) - 16446 - min ((e1 : Int) - 16446) ((e2 : Int) - 16446)).toNat = e1 - min e1 e2 := by
    lia
  have e2' : ((e2 : Int) - 16446 - min ((e1 : Int) - 16446) ((e2 : Int) - 16446)).toNat = e2 - min e1 e2 := by
    lia
  rw [e1', e2']
  have hm1 := ha.m1
  have hm2 := hb.m1
  have hl1 := m1.toNat_lt
  have hl2 := m2.toNat_lt
  have L := mag_lt m1.toNat m2.toNat e1 e2 hm1 hl1 hm2 hl2
  have G := mag_lt m2.toNat m1.toNat e2 e1 hm2 hl2 hm1 hl1
  rw [Nat.min_comm] at G
  have p1 : 0 < m1.toNat * 2 ^ (e1 - min e1 e2) := Nat.mul_pos (by lia) (Nat.two_pow_pos _)
  have p2 : 0 < m2.toNat * 2 ^ (e2 - min e1 e2) := Nat.mul_pos (by lia) (Nat.two_pow_pos _)
  rw [sgn_mul, sgn_mul]
  generalize m1.toNat * 2 ^ (e1 - min e1 e2) = X at *
  generalize m2.toNat * 2 ^ (e2 - min e1 e2) = Y at *
  unfold cmpW
  simp only [UInt64.lt_iff_toNat_lt]
  have G' : Y < X ↔ e2 < e1 ∨ (e1 = e2 ∧ m2.toNat < m1.toNat) := by
    rw [G]; constructor <;> intro h <;> lia
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← L, ← G']
  have h1 : ¬ ((X : Int) < -(Y : Int)) := by lia
  have h2 : -(Y : Int) < (X : Int) := by lia
  have h3 : -(X : Int) < (Y : Int) := by lia
  have h4 : ¬ ((Y : Int) < -(X : Int)) := by lia
  cases s1 <;> cases s2 <;> simp only [Bool.false_eq_true, ite_false, ite_true, bne_self_eq_false,
    Bool.true_bne, Bool.false_bne, Bool.not_false, Int.ofNat_lt, Int.neg_lt_neg_iff, h1, h2, h3, h4]
  by_cases hXY : X < Y <;> by_cases hYX : Y < X <;> simp [hXY, hYX] <;> lia


private theorem isSNaN_norm {s : Bool} {e : Nat} {m : UInt64} (h : NormOp a s e m) : a.isSNaN = false := by
  have he := h.e1
  simp only [Bits.isSNaN, h.dec, Value.isSNaN, Value.cls]
  rw [ite_eq_right (by lia)]; rfl

/-- **The comparison of two unmarked normal operands** raises nothing. -/
private theorem compare_norm (signaling : Bool) (ha : NormOp a s1 e1 m1) (hb : NormOp b s2 e2 m2) :
    X87.compare signaling (some (a, false)) (some (b, false)) = (cmpW s1 e1 m1 s2 e2 m2, {}) := by
  unfold X87.compare
  simp only [Bool.or_false, markDE_false]
  unfold Spec.compare
  rw [unpack2_keep _ _ a b (Or.inl rfl) (Or.inl rfl), cmp_norm ha hb]
  unfold Spec.cmpFlags
  simp only [ha.isNaN, hb.isNaN, isSNaN_norm ha, isSNaN_norm hb, ha.isSubnormal, hb.isSubnormal,
    Bool.or_false, Bool.and_false, Bool.not_false]
  cases signaling <;> rfl

end

/-! ## The operations -/

/-- The fast path on two registers' words, else `slow`. -/
@[inline] def cmpRegW (x y : Ext) (slow : Unit → Spec.Cmp × Flags) : Spec.Cmp × Flags :=
  match normW x, normW y with
  | some (s1, e1, m1), some (s2, e2, m2) => (cmpW s1 e1 m1 s2 e2 m2, {})
  | _, _ => slow ()

theorem cmpRegW_eq (signaling : Bool) (x y : Ext) (slow : Unit → Spec.Cmp × Flags)
    (h : normW x ≠ none → normW y ≠ none →
      slow () = X87.compare signaling (some (x.toBits.dropJ, false)) (some (y.toBits.dropJ, false))) :
    cmpRegW x y slow = slow () := by
  unfold cmpRegW
  split
  · rename_i s1 e1 m1 s2 e2 m2 hx hy
    rw [h (by simp [hx]) (by simp [hy])]
    exact (compare_norm signaling (normW_spec x hx).2 (normW_spec y hy).2).symm
  · rfl

private theorem compare_regs (signaling : Bool) (x y : Ext) (hx : normW x ≠ none) (hy : normW y ≠ none) :
    X87.compare signaling (reg x.toBits) (reg y.toBits) =
      X87.compare signaling (some (x.toBits.dropJ, false)) (some (y.toBits.dropJ, false)) := by
  obtain ⟨⟨s1, e1, m1⟩, h1⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨⟨s2, e2, m2⟩, h2⟩ := Option.ne_none_iff_exists'.1 hy
  rw [(normW_spec x h1).1, (normW_spec y h2).1]

/-- Compare two operands. -/
def compare (signaling : Bool) (x y : Operand) : Spec.Cmp × Flags :=
  match x, y with
  | some (a, false), some (b, false) =>
    cmpRegW (Ext.ofBits (ofCanon a)) (Ext.ofBits (ofCanon b)) (fun _ => X87.compare signaling x y)
  | _, _ => X87.compare signaling x y

theorem compare_eq_spec (signaling : Bool) (x y : Operand) : compare signaling x y = X87.compare signaling x y := by
  unfold compare
  split
  · exact cmpRegW_eq signaling _ _ _ (fun _ _ => by simp only [Ext.toBits_ofBits, dropJ_ofCanon])
  · rfl

def fcom (st0 sti : Ext) : CmpOutcome :=
  cmpOutcome cmpCodes (cmpRegW st0 sti (fun _ => X87.compare true (reg st0.toBits) (reg sti.toBits)))
def fucom (st0 sti : Ext) : CmpOutcome :=
  cmpOutcome cmpCodes (cmpRegW st0 sti (fun _ => X87.compare false (reg st0.toBits) (reg sti.toBits)))
def fcomi (st0 sti : Ext) : CmpOutcome :=
  cmpOutcomeI cmpCodes (cmpRegW st0 sti (fun _ => X87.compare true (reg st0.toBits) (reg sti.toBits)))
def fucomi (st0 sti : Ext) : CmpOutcome :=
  cmpOutcomeI cmpCodes (cmpRegW st0 sti (fun _ => X87.compare false (reg st0.toBits) (reg sti.toBits)))

theorem fcom_eq_spec (st0 sti : Ext) : fcom st0 sti = X87.fcom st0.toBits sti.toBits := by
  unfold fcom X87.fcom; rw [cmpRegW_eq true _ _ _ (compare_regs true st0 sti)]
theorem fucom_eq_spec (st0 sti : Ext) : fucom st0 sti = X87.fucom st0.toBits sti.toBits := by
  unfold fucom X87.fucom; rw [cmpRegW_eq false _ _ _ (compare_regs false st0 sti)]
theorem fcomi_eq_spec (st0 sti : Ext) : fcomi st0 sti = X87.fcomi st0.toBits sti.toBits := by
  unfold fcomi X87.fcomi; rw [cmpRegW_eq true _ _ _ (compare_regs true st0 sti)]
theorem fucomi_eq_spec (st0 sti : Ext) : fucomi st0 sti = X87.fucomi st0.toBits sti.toBits := by
  unfold fucomi X87.fucomi; rw [cmpRegW_eq false _ _ _ (compare_regs false st0 sti)]

def fcomM32 (st0 : Ext) (m : F32) : CmpOutcome :=
  let be := bexp32W m
  if be != 0 && be != 255 then
    cmpOutcome cmpCodes (cmpRegW st0 (Fast.fld32 m).1 (fun _ => X87.compare true (reg st0.toBits) (mem32 m.toBits)))
  else X87.fcomM32 st0.toBits m.toBits

theorem fcomM32_eq_spec (st0 : Ext) (m : F32) : fcomM32 st0 m = X87.fcomM32 st0.toBits m.toBits := by
  unfold fcomM32
  simp only
  split
  · rename_i hc
    replace hc := bexp32W_ne m hc
    unfold X87.fcomM32
    rw [cmpRegW_eq true _ _ _ (fun hx hy => by
      rw [← reg_fld32 m hc.1 hc.2]; exact compare_regs true _ _ hx hy)]
  · rfl

def fcomM64 (st0 : Ext) (m : F64) : CmpOutcome :=
  let be := bexp64W m
  if be != 0 && be != 2047 then
    cmpOutcome cmpCodes (cmpRegW st0 (Fast.fld64 m).1 (fun _ => X87.compare true (reg st0.toBits) (mem64 m.toBits)))
  else X87.fcomM64 st0.toBits m.toBits

theorem fcomM64_eq_spec (st0 : Ext) (m : F64) : fcomM64 st0 m = X87.fcomM64 st0.toBits m.toBits := by
  unfold fcomM64
  simp only
  split
  · rename_i hc
    replace hc := bexp64W_ne m hc
    unfold X87.fcomM64
    rw [cmpRegW_eq true _ _ _ (fun hx hy => by
      rw [← reg_fld64 m hc.1 hc.2]; exact compare_regs true _ _ hx hy)]
  · rfl

theorem zero_dec : decode (Spec.zero fmt false) = Value.zero false :=
  decode_encode (by decide)

theorem zero_isNaN : (Spec.zero fmt false).isNaN = false := by decide +kernel
theorem zero_isSNaN : (Spec.zero fmt false).isSNaN = false := by decide +kernel
theorem zero_isSub : (Spec.zero fmt false).isSubnormal = false := by decide +kernel

theorem cmp_zero {a : Bits fmt} {s : Bool} {e : Nat} {m : UInt64} (ha : NormOp a s e m) :
    Spec.cmp fmt a (Spec.zero fmt false) = if s then .lt else .gt := by
  rw [← cmp_eq_spec]
  unfold Ref.cmp
  simp only [ha.dec, zero_dec, Value.zero, Value.isNaN, Bool.or_false, Bool.false_eq_true, ite_false, Value.isInf,
    Int.lt_irrefl]
  unfold sint
  have z1 : (Value.finite false 0 0 : Value fmt).sig = 0 := rfl
  simp only [Value.sign, ha.sig', ha.qexp', z1, Bool.false_eq_true, ite_false, Int.natCast_zero, Int.zero_mul]
  have hm := ha.m1
  generalize ((e : Int) - 16446 - min ((e : Int) - 16446) (Value.finite false 0 0 : Value fmt).qexp).toNat = k
  have p : (0 : Int) < (m.toNat : Int) * 2 ^ k := Int.mul_pos (by lia) (Int.pow_pos (by decide))
  have q : ¬ ((m.toNat : Int) * 2 ^ k < 0) := Int.not_lt.2 (Int.le_of_lt p)
  cases s
  · simp only [Bool.false_eq_true, ite_false, q, p, ite_true]
  · simp only [ite_true, Int.neg_mul, Int.neg_neg_of_pos p]

private theorem compare_zero (signaling : Bool) {a : Bits fmt} {s : Bool} {e : Nat} {m : UInt64}
    (ha : NormOp a s e m) :
    X87.compare signaling (some (a, false)) (some (Spec.zero fmt false, false)) =
      (if s then .lt else .gt, {}) := by
  unfold X87.compare
  simp only [Bool.or_false, markDE_false]
  unfold Spec.compare
  rw [unpack2_keep _ _ a _ (Or.inl rfl) (Or.inl rfl), cmp_zero ha]
  unfold Spec.cmpFlags
  simp only [ha.isNaN, zero_isNaN, isSNaN_norm ha, zero_isSNaN, ha.isSubnormal, zero_isSub,
    Bool.or_false, Bool.and_false, Bool.not_false]
  cases signaling <;> rfl

/-- The zero encoding, as a constant of the bits. -/
def zeroBits : Bits fmt := 0#79

private theorem zeroBits_eq : Spec.zero fmt false = zeroBits := by decide +kernel

/-- `ftst` of an operand outside the normal path: the integer comparison
`Ref.cmp` with `+0`, and the flags of the signalling comparison of
`Spec.compare` (no NaN or subnormal operand on the right). -/
def ftstOp (o : Operand) : Spec.Cmp × Flags :=
  match o with
  | some (a, d) =>
    (Ref.cmp fmt a zeroBits,
      markDE d [a] { invalid := a.isNaN, denormal := !a.isNaN && a.isSubnormal })
  | none => (.unordered, { invalid := true })

theorem markDE_zero (d : Bool) (a : Bits fmt) (fl : Flags) :
    markDE d [a, Spec.zero fmt false] fl = markDE d [a] fl := by
  unfold markDE; simp only [List.any_cons, List.any_nil, zero_isNaN, Bool.or_false]

theorem ftstOp_eq_spec (o : Operand) :
    ftstOp o = X87.compare true o (some (Spec.zero fmt false, false)) := by
  unfold ftstOp X87.compare
  rcases o with _ | ⟨a, d⟩
  · rfl
  · simp only [Bool.or_false]
    unfold Spec.compare
    rw [unpack2_keep _ _ a _ (Or.inl rfl) (Or.inl rfl), ← cmp_eq_spec, markDE_zero]
    unfold Spec.cmpFlags
    simp only [zero_isNaN, zero_isSub, Bool.or_false, Bool.cond_true]
    rw [← zeroBits_eq, show x87Policy.denormalOperand = true from rfl, Bool.true_and]

def ftst (st0 : Ext) : CmpOutcome :=
  match normW st0 with
  | some (s, _, _) => cmpOutcome cmpCodes (if s then .lt else .gt, {})
  | none => cmpOutcome cmpCodes (ftstOp (reg st0.toBits))

theorem ftst_eq_spec (st0 : Ext) : ftst st0 = X87.ftst st0.toBits := by
  unfold ftst
  split
  · rename_i s e m h
    obtain ⟨r, n⟩ := normW_spec st0 h
    unfold X87.ftst
    rw [r, compare_zero true n]
  · unfold X87.ftst; rw [ftstOp_eq_spec]

def cmpPredWith (signaling : Bool) (p : CmpPred) (x y : Ext) : Bool × Flags :=
  let r := cmpRegW x y (fun _ => X87.compare (p.signals signaling) (reg x.toBits) (reg y.toBits))
  (p.holds r.1, r.2)

theorem cmpPredWith_eq_spec (signaling : Bool) (p : CmpPred) (x y : Ext) :
    cmpPredWith signaling p x y = X87.cmpPredWith signaling p x.toBits y.toBits := by
  unfold cmpPredWith X87.cmpPredWith
  rw [cmpRegW_eq (p.signals signaling) _ _ _ (compare_regs _ x y)]

def cmpPred (p : CmpPred) (x y : Ext) : Bool := (cmpPredWith false p x y).1

theorem cmpPred_eq_spec (p : CmpPred) (x y : Ext) : cmpPred p x y = X87.cmpPred p x.toBits y.toBits := by
  unfold cmpPred X87.cmpPred; rw [cmpPredWith_eq_spec]

end Fast
end X87
end X86Float
