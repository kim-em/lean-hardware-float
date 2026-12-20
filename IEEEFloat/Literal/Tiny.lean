/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Bounded
public import IEEEFloat.Theory.Tininess
public import IEEEFloat.Theory.Grid
public import IEEEFloat.Theory.Monotone
public import IEEEFloat.Theory.Representable

@[expose] public section

/-!
# Literals with tininess detected before rounding

`CLiteral.toBits` rounds with `roundBits`, which detects tininess after
rounding.  A format whose library detects tininess before rounding (binary128
on AArch64, `AArch64Float.F128`) needs `roundBitsWith .beforeRounding`
instead.  The two differ only in the underflow flag (`roundBitsWith_eq`), and
only for an inexact result that is not tiny after rounding although the
exact value is below `2^emin` in magnitude.

* `isTinyBefore_of_isTiny`: tiny after rounding implies tiny before
  rounding, in every mode.
* `LitConv.DLit.tinyBefore`: tininess before rounding of a digit literal's
  exact value, compared against `2^emin = 5^K / 10^K` (`K = -emin`) using
  only the leading digits that reach the boundary (`DLit.tinyBefore_eq`).
* `LitConv.bexp_roundBits_le_one`: a value tiny before rounding rounds to an
  encoding with biased exponent `0` or `1`.
* `LitConv.DLit.toBitsBefore`: the bounded conversion `DLit.toBits` with the
  underflow flag recomputed before rounding (`DLit.toBitsBefore_eq`).  It
  calls `tinyBefore` only for a result that is inexact, has not overflowed,
  is not already tiny after rounding and has biased exponent `0` or `1`
  (in practice: the smallest normal magnitude).  The exact value is then
  within a factor of two of `2^emin`, and every integer the comparison
  builds is below `2 · 5^K`, whatever the length of the literal.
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
  have hE : f.emin ≤ floorLog2 a := Grid.le_floorLog2_of_pow_le hapos hge
  have hsp := (floorLog2_spec hapos).1
  generalize hEq : floorLog2 a = E at h hE hsp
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

/-- Tininess before rounding of the exact value of a digit literal, from the
whole significand: `⌊log₂ |q|⌋ < emin` (`Ref.log2`).  `false` for zero.
Used by `DLit.tinyBefore` only for degenerate formats (`0 < emin`) and
digit lists that are not digits of the base. -/
def DLit.tinyBeforeExact (f : Format) (l : DLit) : Bool :=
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

private theorem DLit.tinyBeforeExact_eq (f : Format) (l : DLit) (hv : l.toCLiteral.value ≠ 0) :
    DLit.tinyBeforeExact f l = isTinyBefore f l.toCLiteral.value := by
  obtain ⟨k, ds, e, ty⟩ := l
  unfold DLit.tinyBeforeExact
  rw [Parse.numeralFast_eq]
  simp only [DLit.toCLiteral, CLiteral.value] at hv ⊢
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

/-! ## The bounded comparison at the normal boundary -/

/-- Dropping the last `j` digits divides by `b^j`. -/
theorem numeral_div_pow (b : Nat) (hb : 0 < b) (l : List Char) (j : Nat)
    (h : ∀ c ∈ l, digitValue c < b) :
    numeral b l / b ^ j = numeral b (l.take (l.length - j)) := by
  by_cases hj : j ≤ l.length
  · have := (numeral_div_mod b l (l.length - j) h).1
    rwa [show l.length - (l.length - j) = j by lia] at this
  · rw [show l.length - j = 0 by lia, List.take_zero]
    simp only [numeral, List.foldl_nil]
    apply Nat.div_eq_of_lt
    exact Nat.lt_of_lt_of_le (numeral_lt b l h) (Nat.pow_le_pow_right hb (by lia))

/-- `n / D < 2^(-K)` in integers. -/
theorem natDiv_lt_two_zpow_neg_iff {n D K : Nat} (hD : 0 < D) :
    (n : Rat) / (D : Rat) < (2 : Rat) ^ (-(K : Int)) ↔ n * 2 ^ K < D := by
  have hY : (0 : Rat) < ((2 ^ K : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos K)
  have hD' : (0 : Rat) < (D : Rat) := Rat.natCast_pos.mpr hD
  rw [Rat.zpow_neg, two_zpow_natCast, Rat.div_lt_iff hD',
    show ((2 ^ K : Nat) : Rat)⁻¹ * (D : Rat) = (D : Rat) / ((2 ^ K : Nat) : Rat) by
      rw [Rat.div_def, Rat.mul_comm],
    Rat.lt_div_iff hY, ← Rat.natCast_mul, Rat.natCast_lt_natCast]

theorem ten_pow_eq (K : Nat) : 10 ^ K = 5 ^ K * 2 ^ K := by
  rw [← Nat.mul_pow]

theorem ten_zpow_sub (s K : Nat) :
    (10 : Rat) ^ ((s : Int) - K) = ((10 ^ s : Nat) : Rat) / ((10 ^ K : Nat) : Rat) := by
  rw [Int.sub_eq_add_neg, Rat.zpow_add (by decide), Rat.zpow_neg, Rat.zpow_natCast,
    Rat.zpow_natCast, Rat.div_def]
  push_cast; rfl

/-- Tininess before rounding of the exact value of a digit literal with
bounded work at the normal boundary `2^emin = 5^K / 10^K` (`K = -emin`).
A decimal `m · 10^e` is tiny iff `m · 10^(e - emin) < 5^K` when
`e ≥ emin`, and iff the digits of `m` without its last `emin - e` are
below `5^K` otherwise; a hexadecimal `m · 2^e` is tiny iff `e < emin` and
`m < 2^(emin - e)`, read from the digits of `m` without its last
`(emin - e) / 4`.  When the exact value is within a factor of two of
`2^emin` (the only case `DLit.toBitsBefore` asks), every integer built is
below `2 · 5^K`.  `false` for zero (`DLit.tinyBefore_eq`). -/
def DLit.tinyBefore (f : Format) (l : DLit) : Bool :=
  let ds := l.digits
  if 0 < f.emin ∨ ds.all (fun c => decide (digitValue c < l.kind.base)) = false then
    DLit.tinyBeforeExact f l else
  let K := (-f.emin).toNat
  match l.kind with
  | .decimal =>
    if f.emin ≤ l.exp then
      let m := Parse.numeralFast 10 ds
      m != 0 && decide (m * 10 ^ (l.exp - f.emin).toNat < 5 ^ K)
    else
      ds.any (fun c => digitValue c != 0) &&
        decide (Parse.numeralFast 10 (ds.take (ds.length - (f.emin - l.exp).toNat)) < 5 ^ K)
  | .hex =>
    if f.emin ≤ l.exp then false else
    let j := (f.emin - l.exp).toNat
    ds.any (fun c => digitValue c != 0) &&
      decide (Parse.numeralFast 16 (ds.take (ds.length - j / 4)) < 2 ^ (j % 4))

theorem numeral_ne_zero_iff (b : Nat) (hb : 0 < b) (l : List Char) :
    numeral b l ≠ 0 ↔ (l.any fun c => digitValue c != 0) = true := by
  rw [Ne, numeral_eq_zero_iff b hb l]
  simp

theorem DLit.tinyBefore_eq (f : Format) (l : DLit) (hv : l.toCLiteral.value ≠ 0) :
    DLit.tinyBefore f l = isTinyBefore f l.toCLiteral.value := by
  unfold DLit.tinyBefore
  dsimp only
  split
  · exact DLit.tinyBeforeExact_eq f l hv
  rename_i hsimple
  simp only [not_or, Int.not_lt, Bool.not_eq_false] at hsimple
  obtain ⟨hemin, hall⟩ := hsimple
  have hdig : ∀ c ∈ l.digits, digitValue c < l.kind.base := fun c hc => by
    simpa using List.all_eq_true.mp hall c hc
  obtain ⟨k, ds, e, ty⟩ := l
  simp only [DLit.toCLiteral, CLiteral.value] at hv hdig ⊢
  simp only [Parse.numeralFast_eq]
  generalize hm : numeral k.base ds = m at hv
  have hm0 : m ≠ 0 := by intro h0; apply hv; cases k <;> simp [h0]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hany : (ds.any fun c => digitValue c != 0) = true := (numeral_ne_zero_iff _ (by cases k <;> decide) ds).mp (hm ▸ hm0)
  generalize hK : (-f.emin).toNat = K
  have hKe : f.emin = -(K : Int) := by lia
  have habs : ∀ x : Rat, 0 < x → isTinyBefore f x = decide (x < (2 : Rat) ^ f.emin) := by
    intro x hx
    unfold isTinyBefore
    have : ¬ (x < 0) := fun h => by grind
    simp [this]
  cases k with
  | decimal =>
    dsimp only at hm hdig ⊢
    rw [show Kind.decimal.base = 10 from rfl] at hm hdig
    have hpos : (0 : Rat) < (m : Rat) * (10 : Rat) ^ e :=
      Rat.mul_pos (Rat.natCast_pos.mpr hmpos) (Rat.zpow_pos (by decide))
    rw [habs _ hpos, hm]
    split
    · rename_i he
      have hb : (m != 0) = true := by simpa using hm0
      simp only [hb, Bool.true_and]
      rw [decide_eq_decide]
      generalize hs : (e - f.emin).toNat = s
      have hes : e = (s : Int) - K := by lia
      rw [hes, ten_zpow_sub, show ∀ a b c : Rat, a * (b / c) = a * b / c from
          fun a b c => by simp only [Rat.div_def, Rat.mul_assoc], ← Rat.natCast_mul, hKe,
        natDiv_lt_two_zpow_neg_iff (Nat.pow_pos (by decide)), ten_pow_eq K,
        Nat.mul_lt_mul_right (Nat.two_pow_pos K)]
    · rename_i he
      simp only [hany, Bool.true_and]
      rw [decide_eq_decide]
      generalize hj : (f.emin - e).toNat = j
      have hej : e = -((K + j : Nat) : Int) := by lia
      have hval : (m : Rat) * (10 : Rat) ^ e = (m : Rat) / ((10 ^ (K + j) : Nat) : Rat) := by
        rw [hej, Rat.zpow_neg, Rat.zpow_natCast, Rat.div_def]; push_cast; rfl
      rw [hval, hKe, natDiv_lt_two_zpow_neg_iff (Nat.pow_pos (by decide)), ← hm,
        ← numeral_div_pow 10 (by decide) ds j hdig, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),
        Nat.pow_add, ten_pow_eq K, Nat.mul_right_comm (5 ^ K), Nat.mul_lt_mul_right (Nat.two_pow_pos K)]
  | hex =>
    dsimp only at hm hdig ⊢
    rw [show Kind.hex.base = 16 from rfl] at hm hdig
    have hpos : (0 : Rat) < (m : Rat) * (2 : Rat) ^ e :=
      Rat.mul_pos (Rat.natCast_pos.mpr hmpos) (two_zpow_pos e)
    rw [habs _ hpos]
    split
    · rename_i he
      symm
      simp only [decide_eq_false_iff_not, Rat.not_lt]
      have h1 : (1 : Rat) ≤ (m : Rat) := by exact_mod_cast hmpos
      have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (two_zpow_pos e))
      rw [Rat.one_mul] at this
      exact Rat.le_trans (two_zpow_le he) this
    · rename_i he
      simp only [hany, Bool.true_and]
      rw [decide_eq_decide]
      generalize hj : (f.emin - e).toNat = j
      have hej : f.emin = (j : Int) + e := by lia
      rw [hej, two_zpow_add, two_zpow_natCast, Rat.mul_lt_mul_right (two_zpow_pos e),
        Rat.natCast_lt_natCast, ← hm]
      have h2 : 2 ^ j = 2 ^ (j % 4) * 16 ^ (j / 4) := by
        rw [show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_mul, ← Nat.pow_add]
        congr 1; lia
      rw [h2, ← Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),
        numeral_div_pow 16 (by decide) ds (j / 4) hdig]

/-- **Tiny before rounding puts the result at the bottom of the range**: for
`q ≠ 0` below `2^emin` in magnitude, the rounded encoding has biased
exponent `0` or `1` (the rounded magnitude is at most `2^emin`, by
monotonicity, and `2^emin` is representable). -/
theorem bexp_roundBits_le_one (f : Format) (hf : f.WF) (rm : RoundingMode) {q : Rat}
    (hq : q ≠ 0) (ht : isTinyBefore f q = true) : Bits.bexp (roundBits f rm q).1 ≤ 1 := by
  have ha := Grid.abs_pos_of_ne hq
  have hlt : q.abs < (2 : Rat) ^ f.emin := by
    unfold isTinyBefore at ht
    have := Grid.abs_eq_ite q
    simp only [decide_eq_true_eq] at ht
    grind
  have hB : (2 : Rat) ^ f.emin = ((2 ^ f.fracBits : Nat) : Rat) * 2 ^ (f.emin - f.fracBits) := by
    rw [← Grid.pow_add_nat]; congr 1; lia
  have hg : OnGrid f ((2 : Rat) ^ f.emin) := by
    rw [hB]
    exact Grid.onGrid_natMul hf (Nat.pow_le_pow_right (by decide) (by unfold Format.fracBits; lia)) (by unfold Format.minQuantumExp; lia)
  have hBpos := two_zpow_pos f.emin
  have hr : Grid.rmag f rm (decide (q < 0)) q.abs ≤ (2 : Rat) ^ f.emin := by
    rw [← Grid.rmag_of_onGrid hf hBpos hg rm (decide (q < 0))]
    exact Grid.rmag_mono hf rm _ ha (Rat.le_of_lt hlt)
  have hmax : (2 : Rat) ^ f.emin ≤ f.maxFiniteRat :=
    Grid.le_maxFiniteRat_of_onGrid hf hg hBpos (two_zpow_lt_two_zpow (by have := Grid.emin_le_emax hf; lia))
  obtain ⟨be, m, h1, hv, h3, -⟩ := (Grid.round_cases hf rm hq).2 (Rat.le_trans hr hmax)
  show Bits.bexp (encode (round f rm q).1) ≤ 1
  rw [h1, encode_eq_encodeFields]
  simp only [encodeFields]
  have hbe : be < 2 ^ f.e := by have := hv.1; unfold Format.maxBExp at this; lia
  rw [Bits.bexp_ofFields hbe hv.2]
  apply Classical.byContradiction
  intro hbe2
  rw [h1] at h3
  simp only [Value.toRat?, Option.some.injEq] at h3
  have hs := Value.signRat_ne_zero (decide (q < 0))
  have hsig : (Value.finite (f := f) (decide (q < 0)) be m).sig * (2 : Rat) ^
      (Value.finite (f := f) (decide (q < 0)) be m).qexp = Grid.rmag f rm (decide (q < 0)) q.abs := by
    rw [Rat.mul_assoc] at h3
    revert h3 hs
    generalize Value.signRat (decide (q < 0)) = c
    intro h3 hs
    have := congrArg (c⁻¹ * ·) h3
    simpa only [← Rat.mul_assoc, Rat.inv_mul_cancel c hs, Rat.one_mul] using this
  simp only [Value.sig, Value.qexp, show be ≠ 0 by lia, ite_false] at hsig
  have hge : (2 : Rat) ^ (f.emin + 1) ≤ ((2 ^ f.fracBits + m : Nat) : Rat) *
      (2 : Rat) ^ (((max be 1 : Nat) : Int) - f.bias - f.fracBits) := by
    have e1 : (2 : Rat) ^ (f.emin + 1) = ((2 ^ f.fracBits : Nat) : Rat) *
        2 ^ ((2 : Int) - f.bias - f.fracBits) := by
      rw [← Grid.pow_add_nat]; congr 1; unfold Format.emin; lia
    rw [e1]
    have hA : ((2 ^ f.fracBits : Nat) : Rat) ≤ ((2 ^ f.fracBits + m : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by lia)
    exact Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left (two_zpow_le (by lia)) (Rat.natCast_nonneg))
      (Rat.mul_le_mul_of_nonneg_right hA (Rat.le_of_lt (two_zpow_pos _)))
  push_cast at hge hsig
  rw [hsig] at hge
  have := two_zpow_lt_two_zpow (show f.emin < f.emin + 1 by lia)
  grind

/-! ## The compiled boundary comparison

rc1 workaround: core `Nat.pow` is slow without GMP (lean4#16240), and at
binary128 `5^K` (`K = 16382`) has 38 000 bits.  `DLit.tinyBeforeFast`
cancels `5^(e - emin)` from both sides of the decimal comparison
(`m · 2^(e - emin) < 5^(-e)`) and answers the other decimal case from
`2^(2K) ≤ 5^K` when the digits are short.  Once core big-number
multiplication is fast again, re-measure litbench and delete this section
(`DLit.tinyBeforeFast` and its `@[csimp]` lemma) if `DLit.tinyBefore` is
within budget. -/

/-- `DLit.tinyBefore` without `5^K` where it can be avoided. -/
@[noinline] def DLit.tinyBeforeFast (f : Format) (l : DLit) : Bool :=
  let ds := l.digits
  if 0 < f.emin ∨ ds.all (fun c => decide (digitValue c < l.kind.base)) = false then
    DLit.tinyBeforeExact f l else
  let K := (-f.emin).toNat
  match l.kind with
  | .decimal =>
    if f.emin ≤ l.exp then
      let m := Parse.numeralFast 10 ds
      let a := (l.exp - f.emin).toNat
      m != 0 && (decide (a < K) && decide (m <<< a < 5 ^ (K - a)))
    else
      let x := Parse.numeralFast 10 (ds.take (ds.length - (f.emin - l.exp).toNat))
      ds.any (fun c => digitValue c != 0) && (decide (x < 2 ^ (2 * K)) || decide (x < 5 ^ K))
  | .hex =>
    if f.emin ≤ l.exp then false else
    let j := (f.emin - l.exp).toNat
    ds.any (fun c => digitValue c != 0) &&
      decide (Parse.numeralFast 16 (ds.take (ds.length - j / 4)) < 2 ^ (j % 4))

/-- `m · 10^a < 5^K` for `m ≠ 0`, by cancelling `5^a`. -/
theorem mul_ten_pow_lt_five_pow {m : Nat} (hm : m ≠ 0) (a K : Nat) :
    decide (m * 10 ^ a < 5 ^ K) = (decide (a < K) && decide (m <<< a < 5 ^ (K - a))) := by
  rw [Nat.shiftLeft_eq]
  by_cases ha : a < K
  · simp only [ha, decide_true, Bool.true_and]
    have e1 : m * 10 ^ a = m * 2 ^ a * 5 ^ a := by
      rw [ten_pow_eq, Nat.mul_comm (5 ^ a), Nat.mul_assoc]
    have e2 : 5 ^ K = 5 ^ (K - a) * 5 ^ a := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt ha)]
    rw [e1, e2]
    exact decide_eq_decide.mpr (Nat.mul_lt_mul_right (Nat.pow_pos (by decide)))
  · simp only [ha, decide_false, Bool.false_and]
    refine decide_eq_false (Nat.not_lt.mpr ?_)
    calc 5 ^ K ≤ 10 ^ K := Nat.pow_le_pow_left (by decide) K
      _ ≤ 10 ^ a := Nat.pow_le_pow_right (by decide) (by lia)
      _ ≤ m * 10 ^ a := Nat.le_mul_of_pos_left _ (by lia)

/-- `x < 5^K` holds below `2^(2K) = 4^K`. -/
theorem lt_five_pow_or (x K : Nat) :
    (decide (x < 2 ^ (2 * K)) || decide (x < 5 ^ K)) = decide (x < 5 ^ K) := by
  by_cases h : x < 2 ^ (2 * K)
  · have : 2 ^ (2 * K) ≤ 5 ^ K := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) K
    simp only [h, decide_true, Bool.true_or]
    exact (decide_eq_true (Nat.lt_of_lt_of_le h this)).symm
  · simp only [h, decide_false, Bool.false_or]

@[csimp] theorem DLit.tinyBefore_eq_fast : @DLit.tinyBefore = @DLit.tinyBeforeFast := by
  funext f l
  unfold DLit.tinyBefore DLit.tinyBeforeFast
  dsimp only
  split
  · rfl
  split
  · split
    · by_cases hm : Parse.numeralFast 10 l.digits = 0
      · simp [hm]
      · simp only [mul_ten_pow_lt_five_pow hm]
    · rw [lt_five_pow_or]
  · rfl

/-- `DLit.toBits` with tininess detected before rounding.  The underflow
flag differs from `DLit.toBits` only for an inexact result that is not
tiny after rounding; among those only a result with biased exponent `0` or
`1` can come from a value below `2^emin` (`bexp_roundBits_le_one`), so the
boundary comparison `DLit.tinyBefore` runs only for such a result (and for
degenerate formats). -/
def DLit.toBitsBefore (f : Format) (rm : RoundingMode) (l : DLit) : Bits f × Flags :=
  let r := DLit.toBits f rm l
  (r.1, { r.2 with underflow :=
    r.2.precision && !r.2.overflow &&
      (r.2.underflow || ((decide (Bits.bexp r.1 ≤ 1) || !decide f.WF) && DLit.tinyBefore f l)) })

/-- **The bounded conversion with tininess before rounding** is
`roundBitsWith .beforeRounding` of the exact value. -/
theorem DLit.toBitsBefore_eq (f : Format) (rm : RoundingMode) (l : DLit) :
    DLit.toBitsBefore f rm l = roundBitsWith .beforeRounding f rm l.toCLiteral.value := by
  unfold DLit.toBitsBefore
  dsimp only
  rw [IEEEFloat.DLit.toBits_eq, roundBitsWith_eq]
  have hb : l.toCLiteral.toBits f rm = roundBits f rm l.toCLiteral.value := by
    unfold CLiteral.toBits CLiteral.value; cases l.toCLiteral.kind <;> rfl
  rw [hb]
  have htb := DLit.tinyBefore_eq f l
  generalize hq : l.toCLiteral.value = q at htb
  by_cases h0 : q = 0
  · subst h0
    simp [roundBits_def, round, roundWith]
  · have hu : (roundBits f rm q).2.underflow =
        ((roundBits f rm q).2.precision && !(roundBits f rm q).2.overflow && isTiny f rm q) := by
      simp only [roundBits_def]; exact round_underflow f rm q
    rw [hu, htb h0]
    simp only [isTinyWith]
    congr 2
    cases hp : (roundBits f rm q).2.precision <;> cases ho : (roundBits f rm q).2.overflow <;>
      simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.and_false]
    cases ht : isTiny f rm q
    · cases htb' : isTinyBefore f q
      · simp
      · by_cases hf : f.WF
        · simp [bexp_roundBits_le_one f hf rm h0 htb', hf]
        · simp [hf]
    · simp [isTinyBefore_of_isTiny f rm h0 ht]

end LitConv
end IEEEFloat
