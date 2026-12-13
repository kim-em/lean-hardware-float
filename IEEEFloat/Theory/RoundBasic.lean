/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Round
public import IEEEFloat.Ref.RoundCorrect

@[expose] public section

/-!
# Basic facts about `round`

General lemmas about the specification's rounding function, reused by the
literal conversion proofs and the theory layer:

* powers of two in `Rat` (`two_zpow_*`);
* `Rat'.log2` is the binade: `2^(log2 a) ≤ a < 2^(log2 a + 1)`
  (`Rat'.log2_spec`), and it is the unique such exponent
  (`Rat'.log2_eq_of_bounds`);
* `roundToInt` on an open half-integer cell `(c/2, (c+1)/2)` is a function
  of `c` alone (`roundToInt_of_cell`);
* *tiny*: a nonzero value below half the smallest subnormal rounds to `±0`
  or the smallest subnormal by direction, with underflow and precision
  (`round_of_tiny`);
* *huge*: a value of magnitude at least `2^(emax+1)` overflows
  (`round_of_huge`);
* *cells*: two values of the same sign that lie strictly inside the same
  cell of the grid `2^(E-p)·ℤ`, where `E` is their binade, round the same
  (`round_eq_of_cell`).  Every rounding boundary (representable values,
  midpoints, and the tininess threshold) lies on that grid.
-/

namespace IEEEFloat

/-! ## Powers of two -/

theorem two_ne_zero_rat : (2 : Rat) ≠ 0 := by decide

theorem two_zpow_pos (k : Int) : 0 < (2 : Rat) ^ k := Rat.zpow_pos (by decide)

theorem two_zpow_ne_zero (k : Int) : (2 : Rat) ^ k ≠ 0 := Rat.ne_of_gt (two_zpow_pos k)

theorem two_zpow_add (j k : Int) : (2 : Rat) ^ (j + k) = 2 ^ j * 2 ^ k :=
  Rat.zpow_add two_ne_zero_rat j k

theorem two_zpow_natCast (n : Nat) : (2 : Rat) ^ (n : Int) = ((2 ^ n : Nat) : Rat) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]; rfl

theorem two_zpow_sub (j k : Int) : (2 : Rat) ^ (j - k) = 2 ^ j / 2 ^ k := by
  have h := two_zpow_add (j - k) k
  rw [Int.sub_add_cancel] at h
  rw [h, Rat.mul_div_cancel (two_zpow_ne_zero k)]

theorem one_le_two_zpow_of_nonneg {k : Int} (h : 0 ≤ k) : 1 ≤ (2 : Rat) ^ k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [two_zpow_natCast]
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact_mod_cast this

theorem two_le_two_zpow_of_pos {k : Int} (h : 0 < k) : 2 ≤ (2 : Rat) ^ k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt h)
  rw [two_zpow_natCast]
  have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast this

theorem two_zpow_le_two_zpow {j k : Int} (h : j ≤ k) : (2 : Rat) ^ j ≤ 2 ^ k := by
  have e : (2 : Rat) ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← two_zpow_add]; congr 1; omega
  rw [e]
  have := one_le_two_zpow_of_nonneg (k := k - j) (by omega)
  have hp := two_zpow_pos j
  have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt hp)
  rwa [Rat.mul_one] at this

theorem two_zpow_lt_two_zpow {j k : Int} (h : j < k) : (2 : Rat) ^ j < 2 ^ k := by
  have e : (2 : Rat) ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← two_zpow_add]; congr 1; omega
  rw [e]
  have h2 := two_le_two_zpow_of_pos (k := k - j) (by omega)
  have hp := two_zpow_pos j
  have := Rat.mul_lt_mul_of_pos_left (show (1 : Rat) < 2 ^ (k - j) by grind) hp
  rwa [Rat.mul_one] at this

theorem two_zpow_le_two_zpow_iff {j k : Int} : (2 : Rat) ^ j ≤ 2 ^ k ↔ j ≤ k := by
  constructor
  · intro h; apply Int.not_lt.mp; intro h'
    exact absurd h (Rat.not_le.mpr (two_zpow_lt_two_zpow h'))
  · exact two_zpow_le_two_zpow

theorem two_zpow_lt_two_zpow_iff {j k : Int} : (2 : Rat) ^ j < 2 ^ k ↔ j < k := by
  constructor
  · intro h; apply Int.not_le.mp; intro h'
    exact absurd h (Rat.not_lt.mpr (two_zpow_le_two_zpow h'))
  · exact two_zpow_lt_two_zpow

/-- `Nat.log2` bounds, cast to `Rat`. -/
theorem natCast_bounds_log2 {n : Nat} (hn : n ≠ 0) :
    (2 : Rat) ^ (Nat.log2 n : Int) ≤ (n : Rat) ∧ (n : Rat) < (2 : Rat) ^ ((Nat.log2 n : Int) + 1) := by
  have h1 := Nat.log2_self_le hn
  have h2 := @Nat.lt_log2_self n
  rw [two_zpow_natCast, show ((Nat.log2 n : Int) + 1) = ((Nat.log2 n + 1 : Nat) : Int) by omega,
    two_zpow_natCast]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-! ## The binade `Rat'.log2` -/

theorem num_div_den_rat (a : Rat) : (a.num : Rat) / (a.den : Rat) = a := by
  have := Rat.num_divInt_den a
  rw [Rat.divInt_eq_div] at this
  exact this


theorem Rat'.log2_eq_of_bounds {a : Rat} {E : Int} (h1 : (2 : Rat) ^ E ≤ a) (h2 : a < (2 : Rat) ^ (E + 1)) :
    Rat'.log2 a = E := by
  have ha : 0 < a := Std.lt_of_lt_of_le (two_zpow_pos E) h1
  obtain ⟨l1, l2⟩ := Rat'.log2_spec ha
  have := two_zpow_lt_two_zpow_iff.mp (Std.lt_of_le_of_lt h1 l2)
  have := two_zpow_lt_two_zpow_iff.mp (Std.lt_of_le_of_lt l1 h2)
  omega

/-! ## `roundToInt` on a half-integer cell -/

/-- The integer that `roundToInt rm neg` gives on the open cell
`(c/2, (c+1)/2)`. -/
def cellRound (rm : RoundingMode) (neg : Bool) (c : Nat) : Nat :=
  match rm with
  | .nearestEven | .nearestAway => if c % 2 = 0 then c / 2 else c / 2 + 1
  | .towardZero => c / 2
  | .up => if neg then c / 2 else c / 2 + 1
  | .down => if neg then c / 2 + 1 else c / 2
  | .odd => if c / 2 % 2 = 1 then c / 2 else c / 2 + 1

theorem natCast_half_split (c : Nat) :
    (c : Rat) = 2 * ((c / 2 : Nat) : Rat) + ((c % 2 : Nat) : Rat) := by
  have := Nat.div_add_mod c 2
  have : ((2 * (c / 2) + c % 2 : Nat) : Rat) = (c : Rat) := by rw [this]
  rw [← this, Rat.natCast_add, Rat.natCast_mul]; rfl

theorem floor_toNat_of_cell {c : Nat} {x : Rat} (h1 : (c : Rat) / 2 < x) (h2 : x < ((c : Rat) + 1) / 2) :
    x.floor.toNat = c / 2 := by
  have hc := natCast_half_split c
  have hb' : ((c % 2 : Nat) : Rat) ≤ 1 := by exact_mod_cast (show c % 2 ≤ 1 by omega)
  have hb0 : (0 : Rat) ≤ ((c % 2 : Nat) : Rat) := Rat.natCast_nonneg
  have e : x.floor = ((c / 2 : Nat) : Int) := by
    apply Int.le_antisymm
    · have : x.floor < ((c / 2 : Nat) : Int) + 1 := by
        rw [Rat.floor_lt_iff, Rat.intCast_add, Rat.intCast_natCast]
        generalize ((c / 2 : Nat) : Rat) = T at *
        generalize ((c % 2 : Nat) : Rat) = B at *
        generalize (c : Rat) = C at *
        change x < T + 1
        grind
      omega
    · rw [Rat.le_floor_iff, Rat.intCast_natCast]
      generalize ((c / 2 : Nat) : Rat) = T at *
      generalize ((c % 2 : Nat) : Rat) = B at *
      generalize (c : Rat) = C at *
      grind
  rw [e]; rfl

theorem roundToInt_of_cell (rm : RoundingMode) (neg : Bool) {c : Nat} {x : Rat}
    (h1 : (c : Rat) / 2 < x) (h2 : x < ((c : Rat) + 1) / 2) :
    roundToInt rm neg x = cellRound rm neg c := by
  have ft := floor_toNat_of_cell h1 h2
  have hc := natCast_half_split c
  unfold roundToInt
  simp only [ft]
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · have r1 : x - ((c / 2 : Nat) : Rat) < 1/2 := by
      rw [h] at hc; generalize ((c / 2 : Nat) : Rat) = T at *; generalize (c : Rat) = C at *
      change C = 2 * T + 0 at hc; grind
    have r0 : x - ((c / 2 : Nat) : Rat) ≠ 0 := by
      rw [h] at hc; generalize ((c / 2 : Nat) : Rat) = T at *; generalize (c : Rat) = C at *
      change C = 2 * T + 0 at hc; grind
    cases rm <;> cases neg <;> simp [cellRound, h, r1, r0]
  · have r1 : 1/2 < x - ((c / 2 : Nat) : Rat) := by
      rw [h] at hc; generalize ((c / 2 : Nat) : Rat) = T at *; generalize (c : Rat) = C at *
      change C = 2 * T + 1 at hc; grind
    have r1' : ¬ x - ((c / 2 : Nat) : Rat) < 1/2 := by
      rw [h] at hc; generalize ((c / 2 : Nat) : Rat) = T at *; generalize (c : Rat) = C at *
      change C = 2 * T + 1 at hc; grind
    have r0 : x - ((c / 2 : Nat) : Rat) ≠ 0 := by
      rw [h] at hc; generalize ((c / 2 : Nat) : Rat) = T at *; generalize (c : Rat) = C at *
      change C = 2 * T + 1 at hc; grind
    cases rm <;> cases neg <;> simp [cellRound, h, r1, r1', r0]

theorem natCast_ne_of_cell {c : Nat} {x : Rat} (h1 : (c : Rat) / 2 < x) (h2 : x < ((c : Rat) + 1) / 2)
    (n : Nat) : (n : Rat) ≠ x := by
  intro h; subst h
  have a1 : c < 2 * n := by
    have : (c : Rat) < ((2 * n : Nat) : Rat) := by
      rw [Rat.natCast_mul]; generalize (n : Rat) = N at *; generalize (c : Rat) = C at *; change C < 2 * N; grind
    exact_mod_cast this
  have a2 : 2 * n < c + 1 := by
    have : ((2 * n : Nat) : Rat) < ((c + 1 : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_add]; generalize (n : Rat) = N at *; generalize (c : Rat) = C at *
      change 2 * N < C + 1; grind
    exact_mod_cast this
  omega

/-! ## The structure of `round` -/

/-- The common tail of `round`: given the rounded integer significand `m`
at quantum exponent `Q`, handle the carry into the next binade, overflow,
and the subnormal/normal encoding.  `uf` is the underflow flag. -/
def roundFinish (f : Format) (rm : RoundingMode) (neg : Bool) (m : Nat) (Q : Int)
    (inexact uf : Bool) : Value f × Flags :=
  let (m, Q) := if m = 2 ^ f.p then (2 ^ f.fracBits, Q + 1) else (m, Q)
  if f.maxQuantumExp < Q then
    (overflowValue f rm neg, { overflow := true, precision := true })
  else
    let fl : Flags := { precision := inexact, underflow := uf }
    if m < 2 ^ f.fracBits then (.finite neg 0 m, fl)
    else (.finite neg (Q - (f.emin - f.fracBits) + 1).toNat (m - 2 ^ f.fracBits), fl)

/-- Tininess of `(-1)^neg · a`, `a > 0`, as `isTiny` computes it. -/
def tinyOf (f : Format) (rm : RoundingMode) (neg : Bool) (a : Rat) : Bool :=
  let Qu := Rat'.log2 a - f.fracBits
  let mu := roundToInt rm neg (a / (2 : Rat) ^ Qu)
  decide ((mu : Rat) * (2 : Rat) ^ Qu < (2 : Rat) ^ f.emin)

/-- The signed value `(-1)^neg · a`. -/
def signed (neg : Bool) (a : Rat) : Rat := if neg then -a else a

theorem signed_neg_iff {neg : Bool} {a : Rat} (ha : 0 < a) : decide (signed neg a < 0) = neg := by
  cases neg <;> simp [signed] <;> grind

theorem signed_abs (neg : Bool) (a : Rat) :
    (if neg = true then -signed neg a else signed neg a) = a := by
  cases neg <;> simp [signed, Rat.neg_neg]

theorem signed_ne_zero {neg : Bool} {a : Rat} (ha : 0 < a) : signed neg a ≠ 0 := by
  cases neg <;> simp [signed] <;> grind

theorem isTiny_signed (f : Format) (rm : RoundingMode) {neg : Bool} {a : Rat} (ha : 0 < a) :
    isTiny f rm (signed neg a) = tinyOf f rm neg a := by
  unfold isTiny tinyOf; simp only [signed_neg_iff ha, signed_abs]

/-- `round` of a nonzero value, in terms of its sign and magnitude. -/
theorem round_signed (f : Format) (rm : RoundingMode) (neg : Bool) {a : Rat} (ha : 0 < a) :
    round f rm (signed neg a) =
      roundFinish f rm neg (roundToInt rm neg (a / (2 : Rat) ^ f.quantumExp (Rat'.log2 a)))
        (f.quantumExp (Rat'.log2 a))
        (decide (((roundToInt rm neg (a / (2 : Rat) ^ f.quantumExp (Rat'.log2 a)) : Nat) : Rat) *
          (2 : Rat) ^ f.quantumExp (Rat'.log2 a) ≠ a))
        (decide (((roundToInt rm neg (a / (2 : Rat) ^ f.quantumExp (Rat'.log2 a)) : Nat) : Rat) *
          (2 : Rat) ^ f.quantumExp (Rat'.log2 a) ≠ a) && tinyOf f rm neg a) := by
  rw [← isTiny_signed f rm ha]
  unfold round
  simp only [signed_ne_zero ha, ite_false]
  simp only [signed_neg_iff ha, signed_abs]
  rfl

/-- `round` of a positive value. -/
theorem round_pos (f : Format) (rm : RoundingMode) (a : Rat) :
    round f rm a = round f rm (signed false a) := rfl

theorem roundFinish_overflow (f : Format) (rm : RoundingMode) (neg : Bool) (m : Nat) {Q : Int}
    (i u : Bool) (h : f.maxQuantumExp < Q) :
    roundFinish f rm neg m Q i u = (overflowValue f rm neg, { overflow := true, precision := true }) := by
  unfold roundFinish
  by_cases hc : m = 2 ^ f.p
  · simp [hc, show f.maxQuantumExp < Q + 1 by omega]
  · simp [hc, h]

theorem roundFinish_subnormal (f : Format) (rm : RoundingMode) (neg : Bool) {m : Nat} {Q : Int}
    (i u : Bool) (hm : m < 2 ^ f.fracBits) (hm' : m ≠ 2 ^ f.p) (hQ : ¬ f.maxQuantumExp < Q) :
    roundFinish f rm neg m Q i u = (.finite neg 0 m, { precision := i, underflow := u }) := by
  unfold roundFinish
  simp [hm', hQ, hm]

/-! ## Bounds on `roundToInt` -/

theorem floor_toNat_le_roundToInt (rm : RoundingMode) (neg : Bool) (x : Rat) :
    x.floor.toNat ≤ roundToInt rm neg x := by
  unfold roundToInt; cases rm <;> simp only <;> (repeat' split) <;> omega

theorem roundToInt_le_floor_toNat_add_one (rm : RoundingMode) (neg : Bool) (x : Rat) :
    roundToInt rm neg x ≤ x.floor.toNat + 1 := by
  unfold roundToInt; cases rm <;> simp only <;> (repeat' split) <;> omega

theorem floor_toNat_lt_of_lt {x : Rat} {n : Nat} (hn : 0 < n) (h : x < (n : Rat)) : x.floor.toNat < n := by
  have : x.floor < (n : Int) := by rw [Rat.floor_lt_iff, Rat.intCast_natCast]; exact h
  omega

theorem roundToInt_le_of_lt {rm : RoundingMode} {neg : Bool} {x : Rat} {n : Nat} (hn : 0 < n)
    (h : x < (n : Rat)) : roundToInt rm neg x ≤ n := by
  have := floor_toNat_lt_of_lt hn h
  have := roundToInt_le_floor_toNat_add_one rm neg x
  omega

/-! ## Division by powers of two -/

theorem two_zpow_neg_one : (2 : Rat) ^ (-1 : Int) = 1 / 2 := by
  rw [Rat.zpow_neg, Rat.zpow_one, Rat.div_def, Rat.one_mul]

theorem div_two_zpow_lt {a : Rat} {K Q : Int} (h : a < (2 : Rat) ^ K) : a / (2 : Rat) ^ Q < (2 : Rat) ^ (K - Q) := by
  rw [Rat.div_lt_iff (two_zpow_pos Q), ← two_zpow_add, Int.sub_add_cancel]; exact h

theorem two_zpow_le_div {a : Rat} {K Q : Int} (h : (2 : Rat) ^ K ≤ a) : (2 : Rat) ^ (K - Q) ≤ a / (2 : Rat) ^ Q := by
  apply Rat.not_lt.mp; intro h'
  rw [Rat.div_lt_iff (two_zpow_pos Q), ← two_zpow_add, Int.sub_add_cancel] at h'
  exact absurd h (Rat.not_le.mpr h')

theorem div_pos_two_zpow {a : Rat} (ha : 0 < a) (Q : Int) : 0 < a / (2 : Rat) ^ Q := by
  rw [Rat.lt_div_iff (two_zpow_pos Q), Rat.zero_mul]; exact ha

theorem mul_two_zpow_ne_of_ne {m : Nat} {a : Rat} {Q : Int} (h : (m : Rat) ≠ a / (2 : Rat) ^ Q) :
    (m : Rat) * (2 : Rat) ^ Q ≠ a := by
  intro h'; apply h; rw [← h', Rat.mul_div_cancel (two_zpow_ne_zero Q)]

theorem fracBits_int (f : Format) (hp : 1 ≤ f.p) : (f.fracBits : Int) = f.p - 1 := by
  unfold Format.fracBits; omega

/-! ## Overflow and tiny values -/

/-- A value of magnitude at least `2^(emax+1)` overflows. -/
theorem round_of_huge (f : Format) (rm : RoundingMode) (neg : Bool) {a : Rat}
    (ha : (2 : Rat) ^ (f.emax + 1) ≤ a) :
    round f rm (signed neg a) = (overflowValue f rm neg, { overflow := true, precision := true }) := by
  have ha0 : 0 < a := Std.lt_of_lt_of_le (two_zpow_pos _) ha
  rw [round_signed f rm neg ha0]
  apply roundFinish_overflow
  have := two_zpow_lt_two_zpow_iff.mp (Std.lt_of_le_of_lt ha (Rat'.log2_spec ha0).2)
  unfold Format.quantumExp Format.maxQuantumExp; omega

/-- A positive value below half the smallest subnormal, `2^(emin - p)`,
rounds (with sign `neg`) to zero or the smallest subnormal, by direction,
raising underflow and precision. -/
theorem round_of_tiny (f : Format) (rm : RoundingMode) (neg : Bool) (hp : 2 ≤ f.p)
    (he : f.emin ≤ f.emax) {a : Rat} (ha0 : 0 < a) (ha : a < (2 : Rat) ^ (f.emin - f.p)) :
    round f rm (signed neg a) =
      (.finite neg 0 (cellRound rm neg 0), { underflow := true, precision := true }) := by
  rw [round_signed f rm neg ha0]
  have hfb := fracBits_int f (by omega)
  obtain ⟨l1, l2⟩ := Rat'.log2_spec ha0
  have hL : Rat'.log2 a < f.emin - f.p := two_zpow_lt_two_zpow_iff.mp (Std.lt_of_le_of_lt l1 ha)
  have hQ : f.quantumExp (Rat'.log2 a) = f.emin - f.fracBits := by
    unfold Format.quantumExp; omega
  rw [hQ]
  have hx1 : a / (2 : Rat) ^ (f.emin - f.fracBits) < ((0 : Nat) + 1 : Rat) / 2 := by
    have := div_two_zpow_lt (Q := f.emin - f.fracBits) ha
    rw [show f.emin - (f.p : Int) - (f.emin - f.fracBits) = -1 by omega, two_zpow_neg_one] at this
    rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_add]; exact this
  have hx0 : ((0 : Nat) : Rat) / 2 < a / (2 : Rat) ^ (f.emin - f.fracBits) := by
    rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul]
    exact div_pos_two_zpow ha0 (f.emin - f.fracBits)
  rw [roundToInt_of_cell rm neg hx0 hx1]
  have hin : decide (((cellRound rm neg 0 : Nat) : Rat) * (2 : Rat) ^ (f.emin - f.fracBits) ≠ a) = true := by
    simp only [decide_eq_true_eq]
    exact mul_two_zpow_ne_of_ne (natCast_ne_of_cell hx0 hx1 _)
  have htiny : tinyOf f rm neg a = true := by
    unfold tinyOf
    simp only [decide_eq_true_eq]
    have hy : a / (2 : Rat) ^ (Rat'.log2 a - f.fracBits) < ((2 ^ f.p : Nat) : Rat) := by
      have := div_two_zpow_lt (Q := Rat'.log2 a - f.fracBits) l2
      rwa [show Rat'.log2 a + 1 - (Rat'.log2 a - f.fracBits) = (f.p : Int) by omega,
        two_zpow_natCast] at this
    have hmu := roundToInt_le_of_lt (rm := rm) (neg := neg) (Nat.two_pow_pos _) hy
    have hmu' : ((roundToInt rm neg (a / (2 : Rat) ^ (Rat'.log2 a - f.fracBits)) : Nat) : Rat) ≤
        ((2 ^ f.p : Nat) : Rat) := by exact_mod_cast hmu
    have := Rat.mul_le_mul_of_nonneg_right hmu' (Rat.le_of_lt (two_zpow_pos (Rat'.log2 a - f.fracBits)))
    rw [← two_zpow_natCast, ← two_zpow_add,
      show (f.p : Int) + (Rat'.log2 a - f.fracBits) = Rat'.log2 a + 1 by omega] at this
    apply Std.lt_of_le_of_lt this
    exact two_zpow_lt_two_zpow (by omega)
  rw [hin, htiny]
  have hc : cellRound rm neg 0 ≤ 1 := by cases rm <;> cases neg <;> decide
  have h2 : 2 ≤ 2 ^ f.fracBits := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ f.fracBits by unfold Format.fracBits; omega)
    simpa using this
  have h4 : 4 ≤ 2 ^ f.p := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hp
    simpa using this
  rw [roundFinish_subnormal f rm neg _ _ (by omega) (by omega)]
  · rfl
  · unfold Format.maxQuantumExp; omega

/-! ## Values in the same grid cell round the same -/

theorem div_mul_eq_div_div (a b c : Rat) : a / (b * c) = a / b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.mul_comm c⁻¹, Rat.mul_assoc]

/-- Scaling an open unit cell `(k, k+1)` down by `2J` lands inside the
half-integer cell of `⌊k/J⌋`. -/
theorem cell_scale {y : Rat} {k J : Nat} (hJ : 0 < J) (h1 : (k : Rat) < y) (h2 : y < (k : Rat) + 1) :
    ((k / J : Nat) : Rat) / 2 < y / ((2 * J : Nat) : Rat) ∧
      y / ((2 * J : Nat) : Rat) < (((k / J : Nat) : Rat) + 1) / 2 := by
  have hJ' : (0 : Rat) < ((2 * J : Nat) : Rat) := by exact_mod_cast (show 0 < 2 * J by omega)
  have n1 : (k / J) * J ≤ k := Nat.div_mul_le_self k J
  have n2 : k + 1 ≤ (k / J + 1) * J := by
    have := Nat.div_add_mod k J; have := Nat.mod_lt k hJ
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  have r1 : (((k / J) * J : Nat) : Rat) ≤ (k : Rat) := by exact_mod_cast n1
  have r2 : ((k + 1 : Nat) : Rat) ≤ (((k / J + 1) * J : Nat) : Rat) := by exact_mod_cast n2
  rw [Rat.natCast_mul] at r1 r2 hJ' ⊢
  rw [Rat.natCast_add, Rat.natCast_add] at r2
  generalize ((k / J : Nat) : Rat) = C at *
  generalize (J : Rat) = JJ at *
  generalize (k : Rat) = K at *
  rw [show ((1 : Nat) : Rat) = 1 from rfl] at r2
  constructor
  · rw [Rat.lt_div_iff hJ']
    have : C / 2 * (((2 : Nat) : Rat) * JJ) = C * JJ := by
      rw [show ((2 : Nat) : Rat) = 2 from rfl]; grind
    rw [this]; exact Std.lt_of_le_of_lt r1 h1
  · rw [Rat.div_lt_iff hJ']
    have : (C + 1) / 2 * (((2 : Nat) : Rat) * JJ) = (C + 1) * JJ := by
      rw [show ((2 : Nat) : Rat) = 2 from rfl]; grind
    rw [this]; exact Std.lt_of_lt_of_le h2 r2

theorem lt_div_two_zpow_iff {b a : Rat} {G : Int} : b < a / (2 : Rat) ^ G ↔ b * (2 : Rat) ^ G < a :=
  Rat.lt_div_iff (two_zpow_pos G)

theorem div_two_zpow_lt_iff {b a : Rat} {G : Int} : a / (2 : Rat) ^ G < b ↔ a < b * (2 : Rat) ^ G :=
  Rat.div_lt_iff (two_zpow_pos G)

/-- If `a₁` lies in binade `E` and both `a₁` and `a₂` lie strictly inside the
same cell `(k·2^(E-p), (k+1)·2^(E-p))`, then `±a₁` and `±a₂` round to the
same value with the same flags, in every mode.  The grid `2^(E-p)` holds
every midpoint and representable value of the binade (and the tininess
threshold), so nothing distinguishes the two values. -/
theorem round_eq_of_cell (f : Format) (rm : RoundingMode) (neg : Bool) (hp : 1 ≤ f.p)
    {a₁ a₂ : Rat} {E : Int} {k : Nat}
    (hE1 : (2 : Rat) ^ E ≤ a₁) (hE2 : a₁ < (2 : Rat) ^ (E + 1))
    (h1l : (k : Rat) * (2 : Rat) ^ (E - f.p) < a₁) (h1u : a₁ < ((k : Rat) + 1) * (2 : Rat) ^ (E - f.p))
    (h2l : (k : Rat) * (2 : Rat) ^ (E - f.p) < a₂) (h2u : a₂ < ((k : Rat) + 1) * (2 : Rat) ^ (E - f.p)) :
    round f rm (signed neg a₁) = round f rm (signed neg a₂) := by
  have ha1 : 0 < a₁ := Std.lt_of_lt_of_le (two_zpow_pos _) hE1
  have hfb := fracBits_int f hp
  -- units of the grid
  have y1l := lt_div_two_zpow_iff.mpr h1l
  have y1u := div_two_zpow_lt_iff.mpr h1u
  have y2l := lt_div_two_zpow_iff.mpr h2l
  have y2u := div_two_zpow_lt_iff.mpr h2u
  have hk1 : 2 ^ f.p ≤ k := by
    have := two_zpow_le_div (Q := E - f.p) hE1
    rw [show E - (E - (f.p : Int)) = (f.p : Int) by omega, two_zpow_natCast] at this
    have : ((2 ^ f.p : Nat) : Rat) < ((k + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add]; exact Std.lt_of_le_of_lt this y1u
    have := Rat.natCast_lt_natCast.mp this
    omega
  have hk2 : k + 1 ≤ 2 ^ (f.p + 1) := by
    have := div_two_zpow_lt (Q := E - f.p) hE2
    rw [show E + 1 - (E - (f.p : Int)) = ((f.p + 1 : Nat) : Int) by omega, two_zpow_natCast] at this
    have : (k : Rat) < ((2 ^ (f.p + 1) : Nat) : Rat) := Std.lt_of_lt_of_le y1l (Rat.le_of_lt this)
    have := Rat.natCast_lt_natCast.mp this
    omega
  have ha2 : 0 < a₂ := Std.lt_of_le_of_lt
    (Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (two_zpow_pos _))) h2l
  -- `a₂` is in the same binade
  have hL1 : Rat'.log2 a₁ = E := Rat'.log2_eq_of_bounds hE1 hE2
  have hL2 : Rat'.log2 a₂ = E := by
    apply Rat'.log2_eq_of_bounds
    · have : ((2 ^ f.p : Nat) : Rat) ≤ (k : Rat) := by exact_mod_cast hk1
      have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (two_zpow_pos (E - f.p)))
      rw [← two_zpow_natCast, ← two_zpow_add, show (f.p : Int) + (E - f.p) = E by omega] at this
      exact Rat.le_of_lt (Std.lt_of_le_of_lt this h2l)
    · have : ((k + 1 : Nat) : Rat) ≤ ((2 ^ (f.p + 1) : Nat) : Rat) := by exact_mod_cast hk2
      have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (two_zpow_pos (E - f.p)))
      rw [← two_zpow_natCast, ← two_zpow_add, show ((f.p + 1 : Nat) : Int) + (E - f.p) = E + 1 by omega,
        Rat.natCast_add] at this
      exact Std.lt_of_lt_of_le h2u this
  -- the rounding cell at a quantum `Q ≥ E - p + 1`
  have cellAt : ∀ (Q : Int), E - f.p < Q → ∀ a : Rat, (k : Rat) < a / (2 : Rat) ^ (E - f.p) →
      a / (2 : Rat) ^ (E - f.p) < (k : Rat) + 1 →
      ((k / 2 ^ (Q - (E - f.p) - 1).toNat : Nat) : Rat) / 2 < a / (2 : Rat) ^ Q ∧
        a / (2 : Rat) ^ Q < (((k / 2 ^ (Q - (E - f.p) - 1).toNat : Nat) : Rat) + 1) / 2 := by
    intro Q hQ a hl hu
    have hJ : 0 < 2 ^ (Q - (E - f.p) - 1).toNat := Nat.two_pow_pos _
    have e : a / (2 : Rat) ^ Q = a / (2 : Rat) ^ (E - f.p) / ((2 * 2 ^ (Q - (E - f.p) - 1).toNat : Nat) : Rat) := by
      rw [← div_mul_eq_div_div, show 2 * 2 ^ (Q - (E - f.p) - 1).toNat = 2 ^ (Q - (E - f.p)).toNat by
          rw [← Nat.pow_succ']; congr 1; omega,
        ← two_zpow_natCast, Int.toNat_of_nonneg (by omega), ← two_zpow_add]
      congr 2; omega
    rw [e]; exact cell_scale hJ hl hu
  rw [round_signed f rm neg ha1, round_signed f rm neg ha2]
  unfold tinyOf
  rw [hL1, hL2]
  dsimp only
  have hQ : E - f.p < f.quantumExp E := by unfold Format.quantumExp; omega
  obtain ⟨c1l, c1u⟩ := cellAt _ hQ a₁ y1l y1u
  obtain ⟨c2l, c2u⟩ := cellAt _ hQ a₂ y2l y2u
  have hQu : E - f.p < E - f.fracBits := by omega
  obtain ⟨d1l, d1u⟩ := cellAt _ hQu a₁ y1l y1u
  obtain ⟨d2l, d2u⟩ := cellAt _ hQu a₂ y2l y2u
  rw [roundToInt_of_cell rm neg c1l c1u, roundToInt_of_cell rm neg c2l c2u,
    roundToInt_of_cell rm neg d1l d1u, roundToInt_of_cell rm neg d2l d2u]
  have i1 := mul_two_zpow_ne_of_ne (natCast_ne_of_cell c1l c1u
    (cellRound rm neg (k / 2 ^ (f.quantumExp E - (E - f.p) - 1).toNat)))
  have i2 := mul_two_zpow_ne_of_ne (natCast_ne_of_cell c2l c2u
    (cellRound rm neg (k / 2 ^ (f.quantumExp E - (E - f.p) - 1).toNat)))
  simp only [i1, i2, ne_eq, not_false_eq_true, decide_true]

end IEEEFloat
