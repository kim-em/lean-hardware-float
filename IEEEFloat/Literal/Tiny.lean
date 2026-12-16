/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Bounded
public import IEEEFloat.Theory.Tininess
public import IEEEFloat.Theory.Grid

@[expose] public section

/-!
# Literals with tininess detected before rounding

`Literal.toBits` rounds with `roundBits`, which detects tininess after
rounding.  A format whose library detects tininess before rounding (binary128
on AArch64, `AArch64Float.F128`) needs `roundBitsWith .beforeRounding`
instead.  The two differ only in the underflow flag (`roundBitsWith_eq`), and
only for an inexact result that is not tiny after rounding although the
exact value is below `2^emin` in magnitude.

* `isTinyBefore_of_isTiny`: tiny after rounding implies tiny before
  rounding, in every mode.
* `LitConv.DLit.tinyBefore`: tininess before rounding of a digit literal's
  exact value, in exact integer arithmetic (`DLit.tinyBefore_eq`).
* `LitConv.DLit.toBitsBefore`: the bounded conversion `DLit.toBits` with the
  underflow flag recomputed before rounding (`DLit.toBitsBefore_eq`).  It
  calls `tinyBefore` only for a result that is inexact, has not overflowed
  and is not already tiny after rounding.  Such a value lies within one
  unit in the last place of the normal range, so the written exponent is
  bounded by the length of the string plus the format's range, and the
  integers built are no larger than those of the exact conversion of a
  normal value.
-/

namespace IEEEFloat

open RatPow

/-- **Tiny after rounding implies tiny before rounding**, in every mode:
if `|q| ≥ 2^emin`, rounding `q` to `p` bits with an unbounded exponent
range gives at least `2^emin` in magnitude. -/
theorem isTinyBefore_of_isTiny (f : Format) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (h : isTiny f rm q = true) : isTinyBefore f q = true := by
  unfold isTiny at h
  unfold isTinyBefore
  simp only [decide_eq_true_eq] at h ⊢
  generalize ha : (if q < 0 then -q else q) = a at h ⊢
  have hapos : 0 < a := by
    subst ha
    by_cases hn : q < 0
    · simp only [hn, ite_true]; grind
    · simp only [hn, ite_false]; grind
  apply Classical.byContradiction
  intro hlt
  have hge : (2 : Rat) ^ f.emin ≤ a := Rat.not_lt.mp hlt
  have hE : f.emin ≤ Rat'.log2 a := Grid.le_log2_of_pow_le hapos hge
  have hsp := (Rat'.log2_spec hapos).1
  generalize hEq : Rat'.log2 a = E at h hE hsp
  -- a / 2^(E - fracBits) ≥ 2^fracBits
  have hx : ((2 ^ f.fracBits : Nat) : Rat) ≤ a / (2 : Rat) ^ (E - (f.fracBits : Int)) := by
    apply Rat.not_lt.mp
    intro h'
    rw [Rat.div_lt_iff (two_zpow_pos _), ← two_zpow_natCast, ← two_zpow_add,
      show (f.fracBits : Int) + (E - f.fracBits) = E by lia] at h'
    exact absurd hsp (Rat.not_le.mpr h')
  have hfl : 2 ^ f.fracBits ≤ (a / (2 : Rat) ^ (E - (f.fracBits : Int))).floor.toNat := by
    have : ((2 ^ f.fracBits : Nat) : Int) ≤ (a / (2 : Rat) ^ (E - (f.fracBits : Int))).floor := by
      rw [Rat.le_floor_iff]; simpa using hx
    lia
  have hmu := Nat.le_trans hfl (floor_toNat_le_roundToInt rm (decide (q < 0)) _)
  generalize roundToInt rm (decide (q < 0)) (a / (2 : Rat) ^ (E - (f.fracBits : Int))) = mu at h hmu
  have h1 : ((2 ^ f.fracBits : Nat) : Rat) ≤ (mu : Rat) := by exact_mod_cast hmu
  have h2 : (2 : Rat) ^ E ≤ (mu : Rat) * (2 : Rat) ^ (E - (f.fracBits : Int)) := by
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (two_zpow_pos (E - (f.fracBits : Int))))
    rw [← two_zpow_natCast, ← two_zpow_add, show (f.fracBits : Int) + (E - f.fracBits) = E by lia]
      at this
    exact this
  have h3 := two_zpow_le (show f.emin ≤ E from hE)
  exact absurd h (Rat.not_lt.mpr (Rat.le_trans h3 h2))

namespace LitConv
open Grammar

/-- Tininess before rounding of the exact value of a digit literal, in
exact integer arithmetic: `⌊log₂ |q|⌋ < emin` (`Ref.log2`).  `false` for
zero. -/
def DLit.tinyBefore (f : Format) (l : DLit) : Bool :=
  let m := Parse.numeralFast l.kind.base l.digits
  if m = 0 then false else
  match l.kind with
  | .decimal =>
    if 0 ≤ l.exp then decide (Ref.log2 (m * 10 ^ l.exp.toNat) 1 0 < f.emin)
    else decide (Ref.log2 m (10 ^ (-l.exp).toNat) 0 < f.emin)
  | .hex => decide (Ref.log2 m 1 l.exp < f.emin)

theorem ten_zpow_toNat {s : Int} (h : 0 ≤ s) : ((10 ^ s.toNat : Nat) : Rat) = (10 : Rat) ^ s := by
  have : s = (s.toNat : Int) := by lia
  conv => rhs; rw [this]
  rw [Rat.zpow_natCast]; push_cast; rfl

theorem DLit.tinyBefore_eq (f : Format) (l : DLit) (hv : l.toLiteral.value ≠ 0) :
    DLit.tinyBefore f l = isTinyBefore f l.toLiteral.value := by
  obtain ⟨k, ds, e, ty⟩ := l
  unfold DLit.tinyBefore
  rw [Parse.numeralFast_eq]
  simp only [DLit.toLiteral, Literal.value] at hv ⊢
  have hm : numeral k.base ds ≠ 0 := by
    intro h0; apply hv; cases k <;> simp [h0]
  simp only [hm, ite_false]
  have hmpos : 0 < numeral k.base ds := Nat.pos_of_ne_zero hm
  cases k with
  | decimal =>
    simp only
    split
    · rename_i he
      rw [← Ref.isTinyBefore_eq f false _ 1 0 (by decide) (Nat.mul_pos hmpos (Nat.pow_pos (by decide)))]
      congr 1
      simp only [Value.signRat, ← ten_zpow_toNat he]
      simp [Rat.div_def, Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)]
    · rename_i he
      rw [← Ref.isTinyBefore_eq f false _ _ 0 (Nat.pow_pos (by decide)) hmpos]
      congr 1
      have : (10 : Rat) ^ e = 1 / ((10 ^ (-e).toNat : Nat) : Rat) := by
        rw [ten_zpow_toNat (by lia), Rat.zpow_neg, Rat.div_def, Rat.one_mul]
        exact (Rat.inv_inv _).symm
      simp only [Value.signRat, this]
      simp [Rat.div_def]
  | hex =>
    simp only
    rw [← Ref.isTinyBefore_eq f false _ 1 e (by decide) hmpos]
    congr 1
    simp [Value.signRat, Rat.div_def, Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)]

/-- `DLit.toBits` with tininess detected before rounding. -/
def DLit.toBitsBefore (f : Format) (rm : RoundingMode) (l : DLit) : Bits f × Flags :=
  let r := DLit.toBits f rm l
  (r.1, { r.2 with underflow :=
    r.2.precision && !r.2.overflow && (r.2.underflow || DLit.tinyBefore f l) })

/-- **The bounded conversion with tininess before rounding** is
`roundBitsWith .beforeRounding` of the exact value. -/
theorem DLit.toBitsBefore_eq (f : Format) (rm : RoundingMode) (l : DLit) :
    DLit.toBitsBefore f rm l = roundBitsWith .beforeRounding f rm l.toLiteral.value := by
  unfold DLit.toBitsBefore
  dsimp only
  rw [IEEEFloat.DLit.toBits_eq, roundBitsWith_eq]
  have hb : l.toLiteral.toBits f rm = roundBits f rm l.toLiteral.value := by
    unfold Literal.toBits Literal.value; cases l.toLiteral.kind <;> rfl
  rw [hb]
  generalize hq : l.toLiteral.value = q
  by_cases h0 : q = 0
  · subst h0
    simp [roundBits, round]
  · have hu : (roundBits f rm q).2.underflow =
        ((roundBits f rm q).2.precision && !(roundBits f rm q).2.overflow && isTiny f rm q) := by
      simp only [roundBits]; exact round_underflow f rm q
    rw [hu, DLit.tinyBefore_eq f l (by rw [hq]; exact h0), hq]
    simp only [isTinyWith]
    congr 2
    cases hp : (roundBits f rm q).2.precision <;> cases ho : (roundBits f rm q).2.overflow <;>
      simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.and_false]
    cases ht : isTiny f rm q
    · simp
    · simp [isTinyBefore_of_isTiny f rm h0 ht]

end LitConv
end IEEEFloat
