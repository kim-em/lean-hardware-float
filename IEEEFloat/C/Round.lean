/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.C.Permitted
public import IEEEFloat.Theory.RoundIntegral

@[expose] public section

/-!
# Rounding to integers in C: the results C permits

C11 7.12.9 and F.10.6 specify `rint`, `nearbyint`, `trunc`, `floor`,
`ceil`, `round`, `lrint` and `llrint`; `roundeven` is IEEE 754-2019
`roundToIntegralTiesToEven` (§5.9), which C11 does not name.  Each
rounding function returns the operand rounded to an integral value in its
direction (`RoundFn.mode`): `rint` and `nearbyint` in the current
rounding direction, the others in a fixed one.  The rules:

* **Value.**  A finite or infinite operand that is not a signalling NaN
  gives exactly `Spec.roundIntegral refPolicy` of it in that direction:
  the integer, with the operand's sign when it is zero (F.10.6.1 to
  F.10.6.8 give `±0` for `±0`, and a value in `(-1, 0)` rounding to zero
  gives `-0`), and the operand itself when it is infinite or
  integral.  A quiet NaN gives a quiet NaN (`QuietRel`).  A signalling NaN
  permits anything (F.2.1, as for the other operations of the C contract).
* **Flags.**  No divide-by-zero, overflow or underflow, and no invalid
  unless the operand is a signalling NaN.  `rint` raises inexact exactly
  when the result differs from a finite operand (F.10.6.4); `nearbyint`
  never raises it (F.10.6.3); `ceil`, `floor`, `round` and `trunc` may,
  but need not, raise it for a finite non-integral operand (F.10.6.1,
  F.10.6.2, F.10.6.6, F.10.6.8), and never for an integral one; this
  library's views raise none.  `roundeven` never raises it: it is
  `roundToIntegralTiesToEven`, which does not signal inexact (IEEE 754-2019
  §5.9).  The
  denormal flag, which is not a C exception, is unconstrained.
* **`lrint`, `llrint`** (F.10.6.5, 7.12.9.5): the operand rounded in the
  current direction, as a `w`-bit signed integer; inexact exactly when
  that changed the value; out of range, a NaN or an infinity raises
  invalid and leaves the value unspecified.  `LrintPermitted` is
  `ToIntPermitted` in direction `rm`.

`RoundPermitted` and `LrintPermitted` are decidable.  The generic theorems
`roundIntegral_permitted` and `toInt_rm_permitted` give them for any
policy that does not flush the operand and quiets a quiet NaN without
flags; `lrint_comp_permitted` covers `lrint` built as rounding followed by
a truncating conversion (AArch64).
-/

namespace IEEEFloat
namespace C

variable {f : Format}

/-- The C functions that round to an integral value. -/
inductive RoundFn where
  | rint | nearbyint | trunc | floor | ceil | round | roundeven
deriving DecidableEq, Repr, Inhabited

/-- The direction a C rounding function rounds in, under the current
rounding direction `rm`. -/
def RoundFn.mode (fn : RoundFn) (rm : RoundingMode) : RoundingMode :=
  match fn with
  | .rint | .nearbyint => rm
  | .trunc => .towardZero
  | .floor => .down
  | .ceil => .up
  | .round => .nearestAway
  | .roundeven => .nearestEven

/-- Whether the function must raise inexact when the value changes
(`rint`). -/
def RoundFn.exact (fn : RoundFn) : Bool := fn == .rint

/-- The operand is finite and rounding it changes its value. -/
def changes (rm : RoundingMode) (a : Bits f) : Bool :=
  a.isFinite && decide ((Spec.roundInt f rm (decode a) : Rat) ≠ (decode a).rat)

/-- The flags C permits for the rounding function `fn` on a non-signalling
operand `a`. -/
def roundFlagsOK (fn : RoundFn) (rm : RoundingMode) (a : Bits f) (fl : Flags) : Bool :=
  !fl.invalid && toIntFlagsOK fl &&
    match fn with
    | .rint => fl.precision == changes rm a
    | .nearbyint | .roundeven => !fl.precision
    | _ => !fl.precision || changes (fn.mode rm) a

/-- C permits the result `r` and the flags `fl` for the rounding function
`fn` on `a` under the rounding direction `rm`. -/
def RoundPermitted (fn : RoundFn) (rm : RoundingMode) (a r : Bits f) (fl : Flags) : Prop :=
  if a.isSNaN then True
  else QuietRel r (Spec.roundIntegral refPolicy f (fn.mode rm) false a).1 ∧
    roundFlagsOK fn rm a fl = true

instance decRoundPermitted (fn : RoundFn) (rm : RoundingMode) (a r : Bits f) (fl : Flags) :
    Decidable (RoundPermitted fn rm a r fl) :=
  inferInstanceAs (Decidable (ite _ _ _))

/-- C permits the value `r` and the flags `fl` for `lrint(a)` (`w` = 64,
also `llrint`) under the rounding direction `rm`: anything for a
signalling NaN; otherwise the rounded integer, with inexact exactly when
it differs from `a`, when it is in range, and invalid without inexact when
it is not (F.10.6.5: out of range, the value is unspecified and invalid is
raised; the rounding that went out of range raises nothing else). -/
def LrintPermitted (rm : RoundingMode) (w : Nat) (a : Bits f) (r : BitVec w) (fl : Flags) : Prop :=
  if a.isSNaN then True
  else toIntFlagsOK fl = true ∧
    (match Spec.toIntRound? f rm (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
    | some t => decide (r = BitVec.ofInt w t) && !fl.invalid &&
        (fl.precision == ((t : Rat) != (decode a).rat))
    | none => fl.invalid && !fl.precision) = true

instance decLrintPermitted (rm : RoundingMode) (w : Nat) (a : Bits f) (r : BitVec w) (fl : Flags) :
    Decidable (LrintPermitted rm w a r fl) :=
  inferInstanceAs (Decidable (ite _ _ _))

/-! ## The generic theorems -/

/-- A policy quiets a quiet NaN without flags (it returns a quiet NaN). -/
def QuietsQNaN (P : Policy) (f : Format) : Prop :=
  ∀ a : Bits f, a.isNaN = true → a.isSNaN = false →
    ∃ r, P.nan.nan1 a = some (r, {}) ∧ r.isQNaN = true

private theorem not_nan_of_finite {a : Bits f} (h : a.isFinite = true) : a.isNaN = false := by
  unfold Bits.isNaN; unfold Bits.isFinite at h
  generalize decode a = v at h; cases v <;> simp_all [Value.isNaN, Value.isFinite]

private theorem cases_bits (a : Bits f) :
    a.isFinite = true ∨ a.isInf = true ∨ a.isNaN = true := by
  unfold Bits.isFinite Bits.isInf Bits.isNaN
  generalize decode a = v; cases v <;> simp [Value.isNaN, Value.isFinite, Value.isInf]

/-- **Rounding to an integral value is permitted**, for a policy that does
not flush the operand and quiets a quiet NaN without flags, when `exact`
is set for `rint` and not for the other functions. -/
theorem roundIntegral_permitted (P : Policy) (hf : f.WF) (hpe : f.fracBits ≤ f.bias)
    (hfl : P.flushInput f = none) (hN : P.nan.Lawful) (hq : QuietsQNaN P f)
    (fn : RoundFn) (rm : RoundingMode) (a : Bits f) :
    RoundPermitted fn rm a (Spec.roundIntegral P f (fn.mode rm) fn.exact a).1
      (Spec.roundIntegral P f (fn.mode rm) fn.exact a).2 := by
  unfold RoundPermitted
  split
  · trivial
  rename_i hs
  simp only [Bool.not_eq_true] at hs
  rcases cases_bits a with ha | ha | ha
  · -- finite
    have hn := not_nan_of_finite ha
    rw [Spec.roundIntegral_eq_core P hfl hN _ _ a hn,
      Spec.roundIntegral_eq_core refPolicy rfl refNaN_lawful _ _ a hn]
    have hfin := Spec.roundIntegral_finite P hf hpe hfl hN (fn.mode rm) fn.exact a ha
    rw [Spec.roundIntegral_eq_core P hfl hN _ _ a hn] at hfin
    obtain ⟨-, hfl'⟩ := hfin
    have hcore : (Spec.roundIntegralCore f (fn.mode rm) fn.exact a).1 =
        (Spec.roundIntegralCore f (fn.mode rm) false a).1 := by
      unfold Spec.roundIntegralCore; split <;> rfl
    rw [hcore]
    refine ⟨⟨fun _ => rfl, fun h => ?_⟩, ?_⟩
    · -- the result is not a NaN
      have h2 := Spec.roundIntegral_finite refPolicy hf hpe rfl refNaN_lawful (fn.mode rm) false a ha
      rw [Spec.roundIntegral_eq_core refPolicy rfl refNaN_lawful _ _ a hn] at h2
      obtain ⟨h2, -⟩ := h2
      unfold Bits.toRat? at h2; unfold Bits.isNaN at h
      generalize decode _ = v at h h2; cases v <;> simp_all [Value.toRat?, Value.isNaN]
    · rw [hfl']
      unfold roundFlagsOK changes toIntFlagsOK
      cases fn <;> simp [RoundFn.exact, RoundFn.mode, ha] <;> by_cases hc : (Spec.roundInt f rm (decode a) : Rat) = (decode a).rat <;> simp [hc]
  · -- infinite
    have hn : a.isNaN = false := by
      unfold Bits.isNaN; unfold Bits.isInf at ha
      generalize decode a = v at ha; cases v <;> simp_all [Value.isNaN, Value.isInf]
    rw [Spec.roundIntegral_of_isInf P hfl hN _ _ a ha,
      Spec.roundIntegral_of_isInf refPolicy rfl refNaN_lawful _ _ a ha]
    refine ⟨⟨fun _ => rfl, fun h => by rw [hn] at h; cases h⟩, ?_⟩
    have hfa : a.isFinite = false := by
      unfold Bits.isFinite; unfold Bits.isInf at ha
      generalize decode a = v at ha; cases v <;> simp_all [Value.isFinite, Value.isInf]
    unfold roundFlagsOK changes toIntFlagsOK
    cases fn <;> simp [hfa]
  · -- a quiet NaN
    obtain ⟨r, hr, hrq⟩ := hq a ha hs
    have e1 : Spec.roundIntegral P f (fn.mode rm) fn.exact a = (r, {}) := by
      unfold Spec.roundIntegral Policy.unpack1; rw [hfl]; dsimp only; rw [hr]
    have e2 : Spec.roundIntegral refPolicy f (fn.mode rm) false a =
        (refQNaN f a.sign, { invalid := a.isSNaN }) := by
      simp [Spec.roundIntegral, Policy.unpack1, refPolicy, refNaN, ha]
    rw [e1, e2]
    refine ⟨⟨fun h => ?_, fun _ => hrq⟩, ?_⟩
    · rw [refQNaN_isNaN hf] at h; exact absurd h (by decide)
    have hfa : a.isFinite = false := by
      unfold Bits.isFinite; unfold Bits.isNaN at ha
      generalize decode a = v at ha; cases v <;> simp_all [Value.isFinite, Value.isNaN]
    unfold roundFlagsOK changes toIntFlagsOK
    cases fn <;> simp [hfa]

/-- **A conversion to integers in direction `rm` is permitted as `lrint`**,
for a policy that does not flush the operand and whose `intInvalid`
raises invalid and none of divide-by-zero, overflow and underflow. -/
theorem toInt_rm_permitted (P : Policy) (hfl : P.flushInput f = none) (w : Nat)
    (hinv : ∀ a : Bits f,
      (P.intInvalid true w a).2.invalid = true ∧ toIntFlagsOK (P.intInvalid true w a).2 = true ∧
        (P.intInvalid true w a).2.precision = false)
    (rm : RoundingMode) (a : Bits f) :
    LrintPermitted rm w a (Spec.toInt P f rm true w a).1 (Spec.toInt P f rm true w a).2 := by
  unfold LrintPermitted
  split
  · trivial
  unfold Spec.toInt Policy.unpack1
  rw [hfl]
  simp only [Bool.cond_true]
  split
  · rename_i t h; simp only [h]; exact ⟨rfl, by simp⟩
  · rename_i h; simp only [h]
    exact ⟨(hinv _).2.1, by simp [(hinv _).1, (hinv _).2.2]⟩

private theorem toRat?_eq_rat {b : Bits f} {q : Rat} (h : b.toRat? = some q) :
    b.isFinite = true ∧ (decode b).rat = q := by
  unfold Bits.toRat? at h; unfold Bits.isFinite
  generalize hd : decode b = v at h
  cases v with
  | finite s be m => exact ⟨rfl, Option.some.inj h⟩
  | inf => simp [Value.toRat?] at h
  | nan => simp [Value.toRat?] at h

/-- **`lrint` as rounding to an integral value followed by a truncating
conversion is permitted**: the flags are those of the two steps together,
as a sequence of instructions accumulates them.  `hw`: every value that is
not an integer rounds into range (true for binary32 and binary64 into 64
bits), so no inexact accompanies an out-of-range result. -/
theorem lrint_comp_permitted (P : Policy) (hf : f.WF) (hpe : f.fracBits ≤ f.bias)
    (hfl : P.flushInput f = none) (hN : P.nan.Lawful) (hq : QuietsQNaN P f) (w : Nat)
    (hinv : ∀ a : Bits f,
      (P.intInvalid true w a).2.invalid = true ∧ toIntFlagsOK (P.intInvalid true w a).2 = true ∧
        (P.intInvalid true w a).2.precision = false)
    (hw : ((2 ^ f.fracBits : Nat) : Int) ≤ 2 ^ (w - 1) - 1)
    (rm : RoundingMode) (a : Bits f) :
    LrintPermitted rm w a
      (Spec.toInt P f .towardZero true w (Spec.roundIntegral P f rm true a).1).1
      ((Spec.roundIntegral P f rm true a).2 |||
        (Spec.toInt P f .towardZero true w (Spec.roundIntegral P f rm true a).1).2) := by
  unfold LrintPermitted
  split
  · trivial
  rename_i hs
  simp only [Bool.not_eq_true] at hs
  have hconv : ∀ b : Bits f, Spec.toInt P f .towardZero true w b =
      match Spec.toIntRound? f .towardZero (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) b with
      | none => P.intInvalid true w b
      | some t => (BitVec.ofInt w t, { precision := ((t : Rat) != (decode b).rat) }) := by
    intro b; unfold Spec.toInt Policy.unpack1; rw [hfl]; rfl
  rcases cases_bits a with ha | ha | ha
  · -- finite
    obtain ⟨hr, hfl'⟩ := Spec.roundIntegral_finite P hf hpe hfl hN rm true a ha
    generalize Spec.roundIntegral P f rm true a = r at hr hfl'
    obtain ⟨hrf, hrv⟩ := toRat?_eq_rat hr
    rw [hconv, hfl']
    generalize ht : Spec.roundInt f rm (decode a) = t at hrv
    have htz : Spec.roundInt f .towardZero (decode r.1) = t := by
      show Spec.truncate f (decode r.1) = t
      exact Spec.truncate_of_rat_eq_int hrv
    by_cases hin : -(2 ^ (w - 1) : Int) ≤ t ∧ t ≤ 2 ^ (w - 1) - 1
    · have e1 : Spec.toIntRound? f .towardZero (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) r.1 = some t :=
        (Spec.toIntRound?_eq_some_iff _ _ _ _ _).2 ⟨hrf, htz, hin⟩
      have e2 : Spec.toIntRound? f rm (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a = some t :=
        (Spec.toIntRound?_eq_some_iff _ _ _ _ _).2 ⟨ha, ht, hin⟩
      rw [e1, e2]
      simp only [hrv, bne_self_eq_false]
      refine ⟨rfl, ?_⟩
      simp [Flags.or_empty]
      by_cases hc : (t : Rat) = (decode a).rat <;> simp [hc]
    · have e1 : Spec.toIntRound? f .towardZero (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) r.1 = none := by
        cases h : Spec.toIntRound? f .towardZero (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) r.1 with
        | none => rfl
        | some t' =>
          obtain ⟨-, h1, h2⟩ := (Spec.toIntRound?_eq_some_iff _ _ _ _ _).1 h
          rw [htz] at h1; subst h1; exact absurd h2 hin
      have e2 : Spec.toIntRound? f rm (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a = none := by
        cases h : Spec.toIntRound? f rm (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
        | none => rfl
        | some t' =>
          obtain ⟨-, h1, h2⟩ := (Spec.toIntRound?_eq_some_iff _ _ _ _ _).1 h
          rw [ht] at h1; subst h1; exact absurd h2 hin
      rw [e1, e2]
      -- a value that rounds out of range is an integer (`hw`): no inexact
      have hd : decide ((t : Rat) ≠ (decode a).rat) = false := by
        refine decide_eq_false fun hne => hin ?_
        have hb := Fast.roundInt_natAbs_le_of_ne rm a ((Bits.isFinite_iff a).1 ha) (by rw [ht]; exact hne)
        rw [ht] at hb
        have hb' : (t.natAbs : Int) ≤ ((2 ^ f.fracBits : Nat) : Int) := by exact_mod_cast hb
        constructor <;> lia
      obtain ⟨hi1, hi2, hi3⟩ := hinv r.1
      dsimp only
      refine ⟨?_, ?_⟩ <;> simp only [HOr.hOr, OrOp.or, toIntFlagsOK] at hi2 ⊢ <;> simp_all
  · -- infinite
    rw [Spec.roundIntegral_of_isInf P hfl hN rm true a ha, Flags.empty_or, hconv]
    have e : ∀ rm', Spec.toIntRound? f rm' (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a = none :=
      fun rm' => (Spec.toIntRound?_eq_none_iff _ _ _ _).2 (Or.inr (Or.inl ha))
    rw [e, e]
    exact ⟨(hinv a).2.1, by simp [(hinv a).1, (hinv a).2.2]⟩
  · -- a quiet NaN
    obtain ⟨r, hr, hrq⟩ := hq a ha hs
    have e1 : Spec.roundIntegral P f rm true a = (r, {}) := by
      unfold Spec.roundIntegral Policy.unpack1; rw [hfl]; dsimp only; rw [hr]
    have hrn : r.isNaN = true := by
      unfold Bits.isQNaN at hrq; unfold Bits.isNaN
      generalize decode r = v at hrq
      cases v with
      | nan => rfl
      | inf => simp [Value.isQNaN, Value.cls] at hrq
      | finite s be m =>
        simp only [Value.isQNaN, Value.cls] at hrq; split at hrq <;> (try split at hrq) <;> simp at hrq
    rw [e1, Flags.empty_or, hconv]
    have e2 : Spec.toIntRound? f .towardZero (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) r = none :=
      (Spec.toIntRound?_eq_none_iff _ _ _ _).2 (Or.inl hrn)
    have e3 : Spec.toIntRound? f rm (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a = none :=
      (Spec.toIntRound?_eq_none_iff _ _ _ _).2 (Or.inl ha)
    rw [e2, e3]
    exact ⟨(hinv r).2.1, by simp [(hinv r).1, (hinv r).2.2]⟩

/-! ## Conversion in a direction through rounding to an integral value -/

/-- A NaN or an infinity converts as it does toward zero: the direction
does not matter when there is no value to round. -/
theorem toInt_of_not_finite (P : Policy) (hfl : P.flushInput f = none) (rm : RoundingMode)
    (signed : Bool) (w : Nat) (a : Bits f) (ha : a.isFinite = false) :
    Spec.toInt P f rm signed w a = Spec.toInt P f .towardZero signed w a := by
  have e : ∀ rm' lo hi, Spec.toIntRound? f rm' lo hi a = none := by
    intro rm' lo hi
    rcases cases_bits a with h | h | h
    · rw [ha] at h; cases h
    · exact (Spec.toIntRound?_eq_none_iff _ _ _ _).2 (Or.inr (Or.inl h))
    · exact (Spec.toIntRound?_eq_none_iff _ _ _ _).2 (Or.inl h)
  unfold Spec.toInt Policy.unpack1
  rw [hfl]
  dsimp only
  rw [e, e]

/-- **A finite operand converts in direction `rm` as its rounding to an
integral value converts toward zero**, with the inexact flag of the
rounding when the result is in range and only the conversion's flags when
it is not.  `hsat`: the policy's out-of-range result depends only on the
sign (the rounded value keeps the operand's sign); `hinv`: it raises
invalid. -/
theorem toInt_finite_comp (P : Policy) (hf : f.WF) (hpe : f.fracBits ≤ f.bias)
    (hfl : P.flushInput f = none) (hN : P.nan.Lawful) (w : Nat)
    (hsat : ∀ b c : Bits f, b.sign = c.sign → P.intInvalid true w b = P.intInvalid true w c)
    (hinv : ∀ b : Bits f, (P.intInvalid true w b).2.invalid = true)
    (rm : RoundingMode) (a : Bits f) (ha : a.isFinite = true) :
    Spec.toInt P f rm true w a =
      ((Spec.toInt P f .towardZero true w (Spec.roundIntegral P f rm true a).1).1,
        if (Spec.toInt P f .towardZero true w (Spec.roundIntegral P f rm true a).1).2.invalid then
          (Spec.toInt P f .towardZero true w (Spec.roundIntegral P f rm true a).1).2
        else (Spec.roundIntegral P f rm true a).2 |||
          (Spec.toInt P f .towardZero true w (Spec.roundIntegral P f rm true a).1).2) := by
  have hconv : ∀ rm' (b : Bits f), Spec.toInt P f rm' true w b =
      match Spec.toIntRound? f rm' (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) b with
      | none => P.intInvalid true w b
      | some t => (BitVec.ofInt w t, { precision := ((t : Rat) != (decode b).rat) }) := by
    intro rm' b; unfold Spec.toInt Policy.unpack1; rw [hfl]; rfl
  have hsign := Spec.roundIntegral_sign P hf hpe hfl hN rm true a ha
  obtain ⟨hr, hfl'⟩ := Spec.roundIntegral_finite P hf hpe hfl hN rm true a ha
  generalize Spec.roundIntegral P f rm true a = r at hr hfl' hsign
  obtain ⟨hrf, hrv⟩ := toRat?_eq_rat hr
  rw [hconv, hconv, hfl']
  generalize ht : Spec.roundInt f rm (decode a) = t at hrv
  have htz : Spec.roundInt f .towardZero (decode r.1) = t := by
    show Spec.truncate f (decode r.1) = t
    exact Spec.truncate_of_rat_eq_int hrv
  by_cases hin : -(2 ^ (w - 1) : Int) ≤ t ∧ t ≤ 2 ^ (w - 1) - 1
  · have e1 : Spec.toIntRound? f .towardZero (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) r.1 = some t :=
      (Spec.toIntRound?_eq_some_iff _ _ _ _ _).2 ⟨hrf, htz, hin⟩
    have e2 : Spec.toIntRound? f rm (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a = some t :=
      (Spec.toIntRound?_eq_some_iff _ _ _ _ _).2 ⟨ha, ht, hin⟩
    rw [e1, e2]
    simp only [hrv, bne_self_eq_false, Flags.or_empty]
    by_cases hc : (t : Rat) = (decode a).rat <;> simp [hc]
  · have e1 : Spec.toIntRound? f .towardZero (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) r.1 = none := by
      cases h : Spec.toIntRound? f .towardZero (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) r.1 with
      | none => rfl
      | some t' =>
        obtain ⟨-, h1, h2⟩ := (Spec.toIntRound?_eq_some_iff _ _ _ _ _).1 h
        rw [htz] at h1; subst h1; exact absurd h2 hin
    have e2 : Spec.toIntRound? f rm (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a = none := by
      cases h : Spec.toIntRound? f rm (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
      | none => rfl
      | some t' =>
        obtain ⟨-, h1, h2⟩ := (Spec.toIntRound?_eq_some_iff _ _ _ _ _).1 h
        rw [ht] at h1; subst h1; exact absurd h2 hin
    rw [e1, e2]
    dsimp only
    rw [hinv r.1, ite_eq_left rfl, hsat r.1 a hsign]

/-! ## Changing the flags -/

/-- The denormal flag, which is not a C exception, does not matter. -/
theorem RoundPermitted.of_flags {fn : RoundFn} {rm : RoundingMode} {a b : Bits f} {fl fl' : Flags}
    (h : RoundPermitted fn rm a b fl) (hi : fl'.invalid = fl.invalid)
    (ho : toIntFlagsOK fl' = toIntFlagsOK fl) (hp : fl'.precision = fl.precision) :
    RoundPermitted fn rm a b fl' := by
  unfold RoundPermitted at *
  split
  · trivial
  rename_i hs
  rw [ite_eq_right hs] at h
  refine ⟨h.1, ?_⟩
  have := h.2
  unfold roundFlagsOK at *
  rw [hi, ho, hp]; exact this

/-- `rint` in the direction of `fn`, with inexact cleared, is permitted as
`fn` (any function but `rint`). -/
theorem RoundPermitted.clear {fn : RoundFn} (hfn : fn ≠ .rint) {rm : RoundingMode} {a b : Bits f}
    {fl fl' : Flags} (h : RoundPermitted .rint (fn.mode rm) a b fl) (hi : fl'.invalid = fl.invalid)
    (ho : toIntFlagsOK fl' = toIntFlagsOK fl) (hp : fl'.precision = false) :
    RoundPermitted fn rm a b fl' := by
  unfold RoundPermitted at *
  split
  · trivial
  rename_i hs
  rw [ite_eq_right hs] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  unfold roundFlagsOK at *
  rw [hi, ho, hp]
  simp only [Bool.and_eq_true] at h2
  cases fn <;> simp_all

/-- The result bits do not depend on `exact`. -/
theorem roundIntegral_fst_exact (P : Policy) (hfl : P.flushInput f = none) (rm : RoundingMode)
    (e : Bool) (a : Bits f) :
    (Spec.roundIntegral P f rm e a).1 = (Spec.roundIntegral P f rm true a).1 := by
  unfold Spec.roundIntegral Policy.unpack1
  rw [hfl]
  dsimp only
  cases P.nan.nan1 a with
  | some r => rfl
  | none => unfold Spec.roundIntegralCore; generalize decode a = v; cases v <;> rfl

end C
end IEEEFloat
