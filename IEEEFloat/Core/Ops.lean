/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.Sqrt
public import IEEEFloat.Spec.Generic
public import IEEEFloat.Theory.PolicyBits

@[expose] public section

/-!
# Lean core's float operations are the generic operations, up to NaNs

For every policy that, on format `f`, neither flushes inputs nor outputs and
whose NaN processing gives a NaN whenever an operand is a NaN
(`Policy.CoreCompatible`), core's model operation on unpacked encodings,
packed again, is the generic operation in round-to-nearest-even with every
NaN result replaced by core's canonical NaN (`Core.canon`):

`canon (Spec.add P f .nearestEven a b).1 = pack (UnpackedFloat.add (unpack a) (unpack b))`

and the same for `sub`, `mul`, `div`, `sqrt` and `fma`.  The architecture
layers instantiate these at their default-environment policies.
-/

namespace IEEEFloat

/-- A policy whose results on format `f` core's float model can match: no
input or output flushing, lawful NaN rules, and NaN processing that returns a
NaN whenever an operand is a NaN. -/
structure Policy.CoreCompatible (P : Policy) (f : Format) : Prop where
  flushInput : P.flushInput f = none
  flushOutput : P.flushOutput f = none
  lawful : P.nan.Lawful
  nan1 : ∀ a : Bits f, a.isNaN = true → (P.nan.nan1 a).map (·.1.isNaN) = some true
  nan2 : ∀ a b : Bits f, (a.isNaN || b.isNaN) = true → (P.nan.nan2 a b).map (·.1.isNaN) = some true
  nan3 : ∀ x y z : Bits f, (x.isNaN || y.isNaN || z.isNaN) = true →
    (P.nan.nan3 x y z).map (·.1.isNaN) = some true

namespace Core

open Float.Model UnpackedFloat RatPow

variable {f : Format} [hf : f.IsWF]

/-! ## NaNs and values -/

theorem canon_of_isNaN {b : Bits f} (h : b.isNaN = true) : canon b = pack f.toCore .notANumber := by
  rw [pack_notANumber_eq]; unfold canon; rw [ite_eq_left h]

omit hf in
theorem canon_of_not_isNaN {b : Bits f} (h : b.isNaN = false) : canon b = b := by
  unfold canon; rw [ite_eq_right (by simp [h])]

omit hf in
theorem ofValue_nan (s : Bool) (m : Nat) : ofValue (Value.nan s m : Value f) = .notANumber := rfl

omit hf in
theorem ofValue_decode_of_isNaN {a : Bits f} (h : a.isNaN = true) : ofValue (decode a) = .notANumber := by
  unfold Bits.isNaN at h
  generalize decode a = v at h
  cases v <;> simp_all [Value.isNaN] <;> rfl

omit hf in
theorem sig_eq_zero {s : Bool} {be m : Nat} :
    (Value.finite s be m : Value f).sig = 0 ↔ be = 0 ∧ m = 0 := by
  unfold Value.sig
  by_cases h : be = 0
  · simp [h]
  · have := Nat.two_pow_pos f.fracBits
    simp [h] <;> lia

/-- `pack` of the unpacked view of a valid non-NaN value is its encoding. -/
theorem pack_ofValue {v : Value f} (hv : v.Valid) (hn : v.isNaN = false) :
    (pack f.toCore (ofValue v) : Bits f) = encode v := by
  cases v with
  | nan _ _ => simp [Value.isNaN] at hn
  | inf s => exact pack_infinity_eq s
  | finite s be m =>
    dsimp only [ofValue]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := sig_eq_zero.1 h
      exact pack_zero_eq s
    · rename_i h
      have hb := Grid.bias_eq hf.wf
      have hp := Grid.two_pow_p hf.wf
      obtain ⟨hbe, hm⟩ := hv
      have hmaxB : f.maxBExp = 2 ^ f.e - 1 := rfl
      have hQe : f.minQuantumExp = 1 - (f.bias : Int) - f.fracBits := rfl
      have hQx : f.maxQuantumExp = (f.bias : Int) - f.fracBits := rfl
      have hemin : f.emin = 1 - (f.bias : Int) := rfl
      have h4 : 4 ≤ 2 ^ f.e := by
        have := Nat.pow_le_pow_right (n := 2) (by lia) hf.wf.1; simpa using this
      by_cases h0 : be = 0
      · subst h0
        rw [pack_finite_eq s _ (by simp [Value.sig]; lia) (by simp [Value.qexp]; lia)]
        simp only [Value.sig, Value.qexp, ite_true, show max 0 1 = 1 from rfl]
        rw [ite_eq_right (by lia), ite_eq_left hm]
      · rw [pack_finite_eq s _ (by simp only [Value.sig, h0, ite_false]; lia) (by simp [Value.qexp]; lia)]
        simp only [Value.sig, Value.qexp, h0, ite_false]
        rw [ite_eq_right (by lia), ite_eq_right (by lia)]
        congr 2
        · lia
        · lia

theorem pack_ofValue_decode {a : Bits f} (h : a.isNaN = false) :
    (pack f.toCore (ofValue (decode a)) : Bits f) = a := by
  rw [pack_ofValue (decode_valid a) h, encode_decode]

/-- Rounding the value of a finite nonzero encoding gives it back. -/
theorem finite_rat_self {a : Bits f} (hfin : (decode a).isFinite = true)
    (hnz : (decode a).rat ≠ 0) (zs : Bool) :
    (Spec.finite f .nearestEven (decode a).rat zs).1 = a := by
  unfold Spec.finite; rw [ite_eq_right hnz, roundBits_rat hf.wf .nearestEven a hfin hnz]

omit hf in
/-- Without output flushing, a policy's finite result has the bits of `Spec.finite`. -/
theorem policy_finite_fst {P : Policy} (h : P.flushOutput f = none) (rm : RoundingMode) (q : Rat)
    (zs : Bool) : (P.finite f rm q zs).1 = (Spec.finite f rm q zs).1 := by
  unfold Policy.finite Spec.finite Policy.roundBits Policy.round roundBits
  split
  · rfl
  · rw [h]
    simp only
    rw [show ∀ (c : Bool) (r : Value f × Flags) (g : Flags), (bif c then (r.1, g) else r).1 = r.1 from
      fun c _ _ => by cases c <;> rfl]
    rw [PolicyBits.roundWith_fst P.tininess .afterRounding q]; rfl

theorem canon_of_valid (b : Bits f) (hv : f.toCore.Valid b) : canon b = b := by
  unfold canon
  by_cases h : b.isNaN = true
  · rw [ite_eq_left h]
    have := Bits.isNaN_iff b |>.1 h
    have e := hv.eq_packedNaN (by
        rw [← BitVec.toNat_inj, toNat_unpackExponent, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
        exact this.1)
      (by intro h'; apply this.2; rw [← toNat_unpackMantissa, h']; rfl)
    rw [← packedNaN_eq]; exact e.symm
  · rw [ite_eq_right h]

/-- Core's packed results are canonical: their NaN is core's NaN. -/
theorem canon_pack (u : UnpackedFloat) : canon (pack f.toCore u : Bits f) = pack f.toCore u :=
  canon_of_valid _ valid_pack

omit hf in
/-- The three shapes of a non-NaN decoded value. -/
theorem classify {a : Bits f} (h : a.isNaN = false) :
    (∃ s, decode a = .inf s) ∨ (∃ s, decode a = .finite s 0 0) ∨
      (∃ s be m, decode a = .finite s be m ∧ (Value.finite s be m : Value f).sig ≠ 0) := by
  unfold Bits.isNaN at h
  generalize decode a = v at h
  cases v with
  | nan => simp [Value.isNaN] at h
  | inf s => exact Or.inl ⟨s, rfl⟩
  | finite s be m =>
    by_cases hs : (Value.finite s be m : Value f).sig = 0
    · obtain ⟨rfl, rfl⟩ := sig_eq_zero.1 hs; exact Or.inr (Or.inl ⟨s, rfl⟩)
    · exact Or.inr (Or.inr ⟨s, be, m, rfl, hs⟩)

omit hf in
theorem ofValue_zero (s : Bool) : ofValue (Value.finite s 0 0 : Value f) = .zero (sgn s) := by
  simp [ofValue, Value.sig]

omit hf in
theorem ofValue_finite {s : Bool} {be m : Nat} (h : (Value.finite s be m : Value f).sig ≠ 0) :
    ofValue (Value.finite s be m : Value f) =
      .finite (sgn s) (Value.finite s be m : Value f).sig (Value.finite s be m : Value f).qexp
        (Nat.pos_of_ne_zero h) := by
  simp only [ofValue, h]; rfl

theorem sgn_beq (s t : Bool) : (sgn s == sgn t) = (s == t) := by cases s <;> cases t <;> rfl
theorem neg_sgn (s : Bool) : -sgn s = sgn (!s) := by cases s <;> rfl
theorem sgn_mul (s t : Bool) : sgn s * sgn t = sgn (s != t) := by cases s <;> cases t <;> rfl
theorem sgn_div (s t : Bool) : sgn s / sgn t = sgn (s != t) := by cases s <;> cases t <;> rfl
theorem apply_sgn (s : Bool) (m : Nat) : (sgn s).apply m = if s then -(m : Int) else m := by
  cases s <;> rfl

/-! ## Arithmetic -/

variable {P : Policy}

omit hf in
theorem nan2_result (hP : P.CoreCompatible f) {a b : Bits f} (hn : (a.isNaN || b.isNaN) = true) :
    ∃ r, P.nan.nan2 a b = some r ∧ r.1.isNaN = true := by
  have h := hP.nan2 a b hn
  cases hr : P.nan.nan2 a b with
  | none => rw [hr] at h; simp at h
  | some r => rw [hr] at h; simp at h; exact ⟨r, rfl, h⟩

omit hf in
theorem not_nan2 {a b : Bits f} (hn : ¬ (a.isNaN || b.isNaN) = true) :
    a.isNaN = false ∧ b.isNaN = false := by
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp_all

/-- Two finite operands as core sees them, aligned to the smaller exponent. -/
theorem aligned_val (s₁ s₂ : Bool) (m₁ m₂ : Nat) (e₁ e₂ : Int) :
    (((sgn s₁).apply (m₁ <<< (e₁ - min e₁ e₂).toNat) + (sgn s₂).apply (m₂ <<< (e₂ - min e₁ e₂).toNat) : Int)
        : Rat) * 2 ^ (min e₁ e₂) =
      Value.signRat s₁ * m₁ * 2 ^ e₁ + Value.signRat s₂ * m₂ * 2 ^ e₂ := by
  have e : ∀ q : Int, min e₁ e₂ ≤ q →
      ((2 ^ (q - min e₁ e₂).toNat : Nat) : Rat) * 2 ^ min e₁ e₂ = 2 ^ q := by
    intro q hq
    rw [two_zpow_toNat (by lia), ← two_zpow_add]
    congr 1; lia
  have term : ∀ (s : Bool) (m : Nat) (q : Int), min e₁ e₂ ≤ q →
      (((if s then -((m * 2 ^ (q - min e₁ e₂).toNat : Nat) : Int) else ((m * 2 ^ (q - min e₁ e₂).toNat : Nat) : Int))
        : Int) : Rat) * 2 ^ min e₁ e₂ = Value.signRat s * m * 2 ^ q := by
    intro s m q hq
    have hm : (((m * 2 ^ (q - min e₁ e₂).toNat : Nat) : Int) : Rat) * 2 ^ min e₁ e₂ = (m : Rat) * 2 ^ q := by
      rw [Rat.intCast_natCast, Rat.natCast_mul, Rat.mul_assoc, e q hq]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [hm, show Value.signRat false = 1 from rfl, Rat.one_mul]
    · rw [Rat.intCast_neg, Rat.neg_mul, hm, show Value.signRat true = -1 from rfl, Rat.neg_mul,
        Rat.one_mul, Rat.neg_mul]
  rw [apply_sgn, apply_sgn, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Rat.intCast_add, Rat.add_mul,
    term s₁ m₁ e₁ (Int.min_le_left _ _), term s₂ m₂ e₂ (Int.min_le_right _ _)]

theorem canon_eq_pack {x : Bits f} {u : UnpackedFloat} (h : x = pack f.toCore u) :
    canon x = pack f.toCore u := h ▸ canon_pack u

omit hf in
theorem ofValue_inf (s : Bool) : ofValue (Value.inf s : Value f) = .infinity (sgn s) := rfl

omit hf in
theorem rat_finite (s : Bool) (be m : Nat) :
    (Value.finite s be m : Value f).rat =
      Value.signRat s * (Value.finite s be m : Value f).sig * 2 ^ (Value.finite s be m : Value f).qexp :=
  Ref.rat_eq _

omit hf in
theorem rat_ne_zero {s : Bool} {be m : Nat} (h : (Value.finite s be m : Value f).sig ≠ 0) :
    (Value.finite s be m : Value f).rat ≠ 0 := by
  rw [rat_finite]
  have h1 : (0 : Rat) < (Value.finite s be m : Value f).sig := by exact_mod_cast Nat.pos_of_ne_zero h
  have h2 := two_zpow_pos (Value.finite s be m : Value f).qexp
  have h3 := Value.signRat_ne_zero s
  intro h0
  rcases Rat.mul_eq_zero.1 h0 with h0 | h0
  · rcases Rat.mul_eq_zero.1 h0 with h0 | h0
    · exact h3 h0
    · grind
  · grind

omit hf in
theorem rat_zero (s : Bool) : (Value.finite s 0 0 : Value f).rat = 0 := by
  rw [rat_finite]; simp [Value.sig]

/-- Rounding the value of a valid finite nonzero value gives its encoding. -/
theorem finite_self {v : Value f} (hv : v.Valid) (hfin : v.isFinite = true) (hnz : v.rat ≠ 0)
    (zs : Bool) : (Spec.finite f .nearestEven v.rat zs).1 = encode v := by
  have h := finite_rat_self (a := encode v) (by rw [decode_encode hv]; exact hfin)
    (by rw [decode_encode hv]; exact hnz) zs
  rwa [decode_encode hv] at h

omit hf in
theorem finite_zero_rat (zs : Bool) :
    (Spec.finite f .nearestEven 0 zs).1 = encode (Value.zero zs : Value f) := by
  unfold Spec.finite; rw [ite_eq_left rfl]

theorem pack_finite_sum (s t : Bool) (be m be' m' : Nat)
    (hsa : (Value.finite s be m : Value f).sig ≠ 0) (hsb : (Value.finite t be' m' : Value f).sig ≠ 0)
    (q : Rat) (hq : q = (Value.finite s be m : Value f).rat + (Value.finite t be' m' : Value f).rat) :
    (pack f.toCore (UnpackedFloat.add f.toCore (ofValue (Value.finite s be m : Value f))
      (ofValue (Value.finite t be' m' : Value f))) : Bits f) = (Spec.finite f .nearestEven q false).1 := by
  rw [ofValue_finite hsa, ofValue_finite hsb]
  simp only [UnpackedFloat.add, decreaseExponent]
  rw [show (Sign.positive) = sgn false from rfl, pack_normalize, hq, aligned_val, rat_finite, rat_finite]

omit hf in
/-- The Ref rounding of `±n/d · 2^k` (`n, d > 0`) is the finite result of
that rational. -/
theorem ref_round_eq_finite (neg : Bool) {n d : Nat} (hn : 0 < n) (hd : 0 < d) (k : Int) {q : Rat}
    (hq : q = Value.signRat neg * ((n : Rat) / d) * 2 ^ k) (zs : Bool) :
    encode (Ref.round f .nearestEven neg n d k).1 = (Spec.finite f .nearestEven q zs).1 := by
  have hq0 : q ≠ 0 := by
    rw [hq]
    have h1 := Ref.natDiv_pos hn hd
    have h2 := two_zpow_pos k
    have h3 := Value.signRat_ne_zero neg
    intro h0
    rcases Rat.mul_eq_zero.1 h0 with h0 | h0
    · rcases Rat.mul_eq_zero.1 h0 with h0 | h0
      · exact h3 h0
      · grind
    · grind
  unfold Spec.finite roundBits
  rw [ite_eq_right hq0, Ref.round_eq _ _ _ _ _ _ hd, ← hq]

/-- The significand and quantum exponent of a valid finite value are canonical. -/
theorem canonical {s : Bool} {be m : Nat} (hv : (Value.finite s be m : Value f).Valid) :
    (Value.finite s be m : Value f).sig < 2 ^ f.p ∧
      f.minQuantumExp ≤ (Value.finite s be m : Value f).qexp ∧
      ((Value.finite s be m : Value f).qexp = f.minQuantumExp ∨
        2 ^ f.fracBits ≤ (Value.finite s be m : Value f).sig) := by
  have hp := Grid.two_pow_p hf.wf
  obtain ⟨hbe, hm⟩ := hv
  have hQe : f.minQuantumExp = 1 - (f.bias : Int) - f.fracBits := rfl
  by_cases h0 : be = 0
  · subst h0; simp only [Value.sig, Value.qexp, ite_true]; refine ⟨by lia, by lia, Or.inl (by lia)⟩
  · simp only [Value.sig, Value.qexp, h0, ite_false]; refine ⟨by lia, by lia, Or.inr (by lia)⟩

theorem minQuantumExp_neg : f.minQuantumExp < 0 := by
  have := Grid.one_le_fracBits hf.wf
  have hQe : f.minQuantumExp = 1 - (f.bias : Int) - f.fracBits := rfl
  have hb := Grid.bias_eq hf.wf
  have h4 : 4 ≤ 2 ^ f.e := by
    have := Nat.pow_le_pow_right (n := 2) (by lia) hf.wf.1; simpa using this
  lia

/-- Core's product of two canonical finite values is rounded correctly. -/
theorem pack_mul_finite {s t : Bool} {be m be' m' : Nat}
    (hva : (Value.finite s be m : Value f).Valid) (hvb : (Value.finite t be' m' : Value f).Valid)
    (hsa : (Value.finite s be m : Value f).sig ≠ 0) (hsb : (Value.finite t be' m' : Value f).sig ≠ 0)
    (zs : Bool) :
    (pack f.toCore (roundWithAccuracy f.toCore (sgn s * sgn t)
        ((Value.finite s be m : Value f).sig * (Value.finite t be' m' : Value f).sig)
        ((Value.finite s be m : Value f).qexp + (Value.finite t be' m' : Value f).qexp) .exact) : Bits f) =
      (Spec.finite f .nearestEven ((Value.finite s be m : Value f).rat * (Value.finite t be' m' : Value f).rat)
        zs).1 := by
  have ca := canonical hva
  have cb := canonical hvb
  rw [rat_finite, rat_finite]
  generalize (Value.finite s be m : Value f).sig = m₁ at *
  generalize (Value.finite t be' m' : Value f).sig = m₂ at *
  generalize (Value.finite s be m : Value f).qexp = e₁ at *
  generalize (Value.finite t be' m' : Value f).qexp = e₂ at *
  have h1 : 0 < m₁ * m₂ := Nat.mul_pos (Nat.pos_of_ne_zero hsa) (Nat.pos_of_ne_zero hsb)
  have hk : e₁ + e₂ ≤ f.quantumExp (Ref.log2 (m₁ * m₂) 1 (e₁ + e₂)) := by
    rw [log2_of_div h1 Nat.one_pos _ (by simpa using h1), Nat.div_one]
    have hmn := minQuantumExp_neg (f := f)
    have hq := Grid.minQuantumExp_le (f := f) (((m₁ * m₂).log2 : Int) + (e₁ + e₂))
    unfold Format.quantumExp at *
    rcases ca.2.2 with ha | ha
    · rcases cb.2.2 with hb | hb
      · lia
      · have : f.fracBits ≤ (m₁ * m₂).log2 := (Nat.le_log2 (by lia)).2
          (Nat.le_trans hb (Nat.le_mul_of_pos_left _ (by lia)))
        lia
    · have : f.fracBits ≤ (m₁ * m₂).log2 := (Nat.le_log2 (by lia)).2
        (Nat.le_trans ha (Nat.le_mul_of_pos_right _ (by lia)))
      lia
  have h := pack_roundWithAccuracy (f := f) (s != t) h1 Nat.one_pos hk
  rw [Nat.div_one, Nat.mod_one, accuracyOfFraction_zero, ← sgn_mul] at h
  rw [h]
  apply ref_round_eq_finite _ h1 Nat.one_pos
  rw [Rat.natCast_mul, two_zpow_add]
  cases s <;> cases t <;> simp [Value.signRat] <;> grind

theorem add_eq (hP : P.CoreCompatible f) (a b : Bits f) :
    canon (Spec.add P f .nearestEven a b).1 =
      pack f.toCore (UnpackedFloat.add f.toCore (UnpackedFloat.unpack f.toCore a)
        (UnpackedFloat.unpack f.toCore b)) := by
  rw [unpack_eq, unpack_eq]
  unfold Spec.add Policy.unpack2
  rw [hP.flushInput]
  simp only
  by_cases hn : (a.isNaN || b.isNaN) = true
  · obtain ⟨r, hr, hrn⟩ := nan2_result hP hn
    rw [hr]; simp only
    rw [canon_of_isNaN hrn]
    congr 1
    cases ha : a.isNaN
    · rw [ofValue_decode_of_isNaN (a := b) (by simpa [ha] using hn)]
      generalize ofValue (decode a) = u; cases u <;> rfl
    · rw [ofValue_decode_of_isNaN ha]; rfl
  · obtain ⟨ha, hb⟩ := not_nan2 hn
    rw [hP.lawful.nan2_none a b ha hb]
    simp only
    have hva := decode_valid a
    have hvb := decode_valid b
    rcases classify ha with ⟨s, hda⟩ | ⟨s, hda⟩ | ⟨s, be, m, hda, hsa⟩ <;>
    rcases classify hb with ⟨t, hdb⟩ | ⟨t, hdb⟩ | ⟨t, be', m', hdb, hsb⟩ <;>
    rw [hda, hdb] <;> rw [hda] at hva <;> rw [hdb] at hvb <;> simp only
    · -- ∞ + ∞
      by_cases hst : s = t
      · subst hst
        rw [ite_eq_left (by simp)]
        apply canon_eq_pack
        simp only [ofValue_inf, UnpackedFloat.add, beq_self_eq_true, ite_true]
        exact (pack_infinity_eq (f := f) s).symm
      · rw [ite_eq_right (by simpa using hst),
          canon_of_isNaN (PolicyIndependence.invalid_isNaN (f := f) hP.lawful hf.wf)]
        congr 1
        cases s <;> cases t <;> simp at hst <;> rfl
    · apply canon_eq_pack
      simp only [ofValue_inf, ofValue_zero, UnpackedFloat.add]
      exact (pack_infinity_eq (f := f) s).symm
    · apply canon_eq_pack
      simp only [ofValue_inf, ofValue_finite hsb, UnpackedFloat.add]
      exact (pack_infinity_eq (f := f) s).symm
    · apply canon_eq_pack
      simp only [ofValue_inf, ofValue_zero, UnpackedFloat.add]
      exact (pack_infinity_eq (f := f) t).symm
    · -- 0 + 0
      apply canon_eq_pack
      rw [policy_finite_fst hP.flushOutput, rat_zero, rat_zero, Rat.add_zero, finite_zero_rat]
      simp only [ofValue_zero, UnpackedFloat.add, sgn_beq]
      unfold Spec.sumZeroSign
      cases s <;> cases t <;> simp [Value.isZero, Value.cls, Value.sign] <;>
        first | exact (pack_zero_eq (f := f) _).symm | rfl
    · -- 0 + y
      apply canon_eq_pack
      rw [policy_finite_fst hP.flushOutput, rat_zero, Rat.zero_add, finite_self hvb rfl (rat_ne_zero hsb)]
      simp only [ofValue_zero, ofValue_finite hsb, UnpackedFloat.add]
      rw [← ofValue_finite hsb, pack_ofValue hvb rfl]
    · apply canon_eq_pack
      simp only [ofValue_inf, ofValue_finite hsa, UnpackedFloat.add]
      exact (pack_infinity_eq (f := f) t).symm
    · -- x + 0
      apply canon_eq_pack
      rw [policy_finite_fst hP.flushOutput, rat_zero, Rat.add_zero, finite_self hva rfl (rat_ne_zero hsa)]
      simp only [ofValue_zero, ofValue_finite hsa, UnpackedFloat.add]
      rw [← ofValue_finite hsa, pack_ofValue hva rfl]
    · -- x + y
      apply canon_eq_pack
      rw [policy_finite_fst hP.flushOutput, pack_finite_sum s t be m be' m' hsa hsb _ rfl]
      congr 2
      unfold Spec.sumZeroSign
      have : (Value.finite s be m : Value f).isZero = false := by
        have h1 : ¬ (be = 0 ∧ m = 0) := fun h => hsa (sig_eq_zero.2 h)
        simp only [Value.isZero, Value.cls]; split <;> simp_all
      simp [this]

omit hf in
theorem isZero_zero (s : Bool) : (Value.finite s 0 0 : Value f).isZero = true := by
  simp [Value.isZero, Value.cls]

omit hf in
theorem isZero_finite {s : Bool} {be m : Nat} (h : (Value.finite s be m : Value f).sig ≠ 0) :
    (Value.finite s be m : Value f).isZero = false := by
  have h1 : ¬ (be = 0 ∧ m = 0) := fun h' => h (sig_eq_zero.2 h')
  simp only [Value.isZero, Value.cls]; split <;> simp_all

omit hf in
theorem isZero_inf (s : Bool) : (Value.inf s : Value f).isZero = false := rfl

omit hf in
theorem sign_of_decode {a : Bits f} {v : Value f} (h : decode a = v) : a.sign = v.sign := by
  rw [← Ref.decode_sign, h]

/-- Shared tail of the binary operations: the NaN case and the special-value case split. -/
theorem binop_nan {R : Bits f × Flags} (hP : P.CoreCompatible f)
    {a b : Bits f} (hn : (a.isNaN || b.isNaN) = true)
    (op : UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (hop1 : ∀ u, op .notANumber u = .notANumber) (hop2 : ∀ u, op u .notANumber = .notANumber) :
    canon ((match P.nan.nan2 a b with
      | some r => r
      | none => R).1) = pack f.toCore (op (ofValue (decode a)) (ofValue (decode b))) := by
  obtain ⟨r, hr, hrn⟩ := nan2_result hP hn
  rw [hr]; simp only
  rw [canon_of_isNaN hrn]
  congr 1
  cases ha : a.isNaN
  · rw [ofValue_decode_of_isNaN (a := b) (by simpa [ha] using hn), hop2]
  · rw [ofValue_decode_of_isNaN ha, hop1]

theorem mul_eq (hP : P.CoreCompatible f) (a b : Bits f) :
    canon (Spec.mul P f .nearestEven a b).1 =
      pack f.toCore (UnpackedFloat.mul f.toCore (UnpackedFloat.unpack f.toCore a)
        (UnpackedFloat.unpack f.toCore b)) := by
  rw [unpack_eq, unpack_eq]
  unfold Spec.mul Policy.unpack2
  rw [hP.flushInput]
  simp only
  by_cases hn : (a.isNaN || b.isNaN) = true
  · exact binop_nan hP hn (UnpackedFloat.mul f.toCore) (fun u => rfl) (fun u => by cases u <;> rfl)
  · obtain ⟨ha, hb⟩ := not_nan2 hn
    rw [hP.lawful.nan2_none a b ha hb]
    simp only
    have hva := decode_valid a
    have hvb := decode_valid b
    have hinv := canon_of_isNaN (PolicyIndependence.invalid_isNaN (f := f) hP.lawful hf.wf)
    rcases classify ha with ⟨s, hda⟩ | ⟨s, hda⟩ | ⟨s, be, m, hda, hsa⟩ <;>
    rcases classify hb with ⟨t, hdb⟩ | ⟨t, hdb⟩ | ⟨t, be', m', hdb, hsb⟩ <;>
    rw [sign_of_decode hda, sign_of_decode hdb] <;>
    rw [hda, hdb] <;> rw [hda] at hva <;> rw [hdb] at hvb <;>
    (try simp only [isZero_finite hsa]) <;> (try simp only [isZero_finite hsb]) <;>
    simp only [isZero_zero, isZero_inf, ite_true, Value.sign] <;>
    first
    | (rw [hinv]; rfl)
    | (apply canon_eq_pack
       (try simp only [ofValue_finite hsa]); (try simp only [ofValue_finite hsb])
       simp only [ofValue_inf, ofValue_zero, UnpackedFloat.mul, sgn_mul]
       first
       | exact (pack_infinity_eq (f := f) _).symm
       | (rw [policy_finite_fst hP.flushOutput]
          first
          | (rw [rat_zero, Rat.zero_mul, finite_zero_rat]; exact (pack_zero_eq (f := f) _).symm)
          | (rw [rat_zero, Rat.mul_zero, finite_zero_rat]; exact (pack_zero_eq (f := f) _).symm)
          | (rw [← sgn_mul, pack_mul_finite hva hvb hsa hsb])))

theorem rat_zero_sub (x : Rat) : 0 - x = -x := by grind
theorem rat_sub_zero (x : Rat) : x - 0 = x := by grind

theorem apply_sub (s t : Bool) (m₁ m₂ : Nat) :
    (sgn s).apply m₁ - (sgn t).apply m₂ = (sgn s).apply m₁ + (sgn (!t)).apply m₂ := by
  cases t <;> simp [apply_sgn] <;> lia

omit hf in
theorem rat_flip (t : Bool) (be m : Nat) :
    (Value.finite (!t) be m : Value f).rat = -(Value.finite t be m : Value f).rat :=
  Ref.rat_finite_not t be m

omit hf in
theorem flip_valid {t : Bool} {be m : Nat} (h : (Value.finite t be m : Value f).Valid) :
    (Value.finite (!t) be m : Value f).Valid := h

omit hf in
theorem sig_flip (t : Bool) (be m : Nat) :
    (Value.finite (!t) be m : Value f).sig = (Value.finite t be m : Value f).sig := rfl

omit hf in
theorem qexp_flip (t : Bool) (be m : Nat) :
    (Value.finite (!t) be m : Value f).qexp = (Value.finite t be m : Value f).qexp := rfl

theorem sub_eq (hP : P.CoreCompatible f) (a b : Bits f) :
    canon (Spec.sub P f .nearestEven a b).1 =
      pack f.toCore (UnpackedFloat.sub f.toCore (UnpackedFloat.unpack f.toCore a)
        (UnpackedFloat.unpack f.toCore b)) := by
  rw [unpack_eq, unpack_eq]
  unfold Spec.sub Policy.unpack2
  rw [hP.flushInput]
  simp only
  by_cases hn : (a.isNaN || b.isNaN) = true
  · exact binop_nan hP hn (UnpackedFloat.sub f.toCore) (fun u => rfl) (fun u => by cases u <;> rfl)
  · obtain ⟨ha, hb⟩ := not_nan2 hn
    rw [hP.lawful.nan2_none a b ha hb]
    simp only
    have hva := decode_valid a
    have hvb := decode_valid b
    have hinv := canon_of_isNaN (PolicyIndependence.invalid_isNaN (f := f) hP.lawful hf.wf)
    rcases classify ha with ⟨s, hda⟩ | ⟨s, hda⟩ | ⟨s, be, m, hda, hsa⟩ <;>
    rcases classify hb with ⟨t, hdb⟩ | ⟨t, hdb⟩ | ⟨t, be', m', hdb, hsb⟩ <;>
    rw [hda, hdb] <;> rw [hda] at hva <;> rw [hdb] at hvb <;> simp only
    · by_cases hst : s = t
      · subst hst
        rw [ite_eq_right (by simp), hinv]
        congr 1
        cases s <;> rfl
      · rw [ite_eq_left (by simpa using hst)]
        apply canon_eq_pack
        simp only [ofValue_inf, UnpackedFloat.sub]
        rw [ite_eq_left (by cases s <;> cases t <;> simp_all <;> rfl)]
        exact (pack_infinity_eq (f := f) s).symm
    · apply canon_eq_pack
      simp only [ofValue_inf, ofValue_zero, UnpackedFloat.sub]
      exact (pack_infinity_eq (f := f) s).symm
    · apply canon_eq_pack
      simp only [ofValue_inf, ofValue_finite hsb, UnpackedFloat.sub]
      exact (pack_infinity_eq (f := f) s).symm
    · apply canon_eq_pack
      simp only [ofValue_inf, ofValue_zero, UnpackedFloat.sub, neg_sgn]
      exact (pack_infinity_eq (f := f) _).symm
    · -- 0 - 0
      apply canon_eq_pack
      rw [policy_finite_fst hP.flushOutput, rat_zero, rat_zero, Rat.sub_self, finite_zero_rat]
      simp only [ofValue_zero, UnpackedFloat.sub, neg_sgn, sgn_beq]
      unfold Spec.sumZeroSign
      cases s <;> cases t <;> simp [Value.isZero, Value.cls, Value.sign] <;>
        first | exact (pack_zero_eq (f := f) _).symm | rfl
    · -- 0 - y
      apply canon_eq_pack
      rw [policy_finite_fst hP.flushOutput, rat_zero, rat_zero_sub, ← rat_flip,
        finite_self (flip_valid hvb) rfl (by rw [rat_flip]; intro h; exact rat_ne_zero hsb (by grind))]
      simp only [ofValue_zero, ofValue_finite hsb, UnpackedFloat.sub, neg_sgn]
      have hsb' : (Value.finite (!t) be' m' : Value f).sig ≠ 0 := hsb
      have e := pack_ofValue (f := f) (flip_valid hvb) rfl
      rw [ofValue_finite hsb'] at e
      exact e.symm
    · apply canon_eq_pack
      simp only [ofValue_inf, ofValue_finite hsa, UnpackedFloat.sub, neg_sgn]
      exact (pack_infinity_eq (f := f) _).symm
    · -- x - 0
      apply canon_eq_pack
      rw [policy_finite_fst hP.flushOutput, rat_zero, rat_sub_zero, finite_self hva rfl (rat_ne_zero hsa)]
      simp only [ofValue_zero, ofValue_finite hsa, UnpackedFloat.sub]
      rw [← ofValue_finite hsa, pack_ofValue hva rfl]
    · -- x - y
      apply canon_eq_pack
      have hsb' : (Value.finite (!t) be' m' : Value f).sig ≠ 0 := hsb
      rw [policy_finite_fst hP.flushOutput]
      have e := pack_finite_sum (f := f) s (!t) be m be' m' hsa hsb' _ rfl
      rw [ofValue_finite hsa, ofValue_finite hsb'] at e
      simp only [UnpackedFloat.add] at e
      simp only [ofValue_finite hsa, ofValue_finite hsb, UnpackedFloat.sub]
      rw [← sig_flip t be' m', ← qexp_flip t be' m', apply_sub, e, rat_flip, ← Rat.sub_eq_add_neg]
      congr 2
      unfold Spec.sumZeroSign
      simp [isZero_finite hsa]

/-- Core's quotient of two finite nonzero values is rounded correctly. -/
theorem pack_div_finite {s t : Bool} {m₁ m₂ : Nat} {e₁ e₂ : Int} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (zs : Bool) :
    (pack f.toCore (roundWithAccuracy f.toCore (sgn s / sgn t) (divCore f.toCore m₁ e₁ m₂ e₂).1
        (divCore f.toCore m₁ e₁ m₂ e₂).2.1 (divCore f.toCore m₁ e₁ m₂ e₂).2.2) : Bits f) =
      (Spec.finite f .nearestEven
        ((Value.signRat s * m₁ * 2 ^ e₁) / (Value.signRat t * m₂ * 2 ^ e₂)) zs).1 := by
  unfold divCore
  simp only
  generalize ht : min (e₁ - e₂) (f.toCore.targetExponent (totalExponent m₁ e₁ - totalExponent m₂ e₂)) = T
  have hT1 : T ≤ e₁ - e₂ := by rw [← ht]; exact Int.min_le_left _ _
  have hT2 : T ≤ f.toCore.targetExponent (totalExponent m₁ e₁ - totalExponent m₂ e₂) := by
    rw [← ht]; exact Int.min_le_right _ _
  have hn : 0 < m₁ <<< (e₁ - e₂ - T).toNat := by
    rw [Nat.shiftLeft_eq]; exact Nat.mul_pos h₁ (Nat.two_pow_pos _)
  have hval : ((m₁ <<< (e₁ - e₂ - T).toNat : Nat) : Rat) / m₂ * 2 ^ T = (m₁ : Rat) / m₂ * 2 ^ (e₁ - e₂) := by
    rw [Nat.shiftLeft_eq, Rat.natCast_mul, natCast_two_pow]
    have : (2 : Rat) ^ (((e₁ - e₂ - T).toNat : Nat) : Int) * 2 ^ T = 2 ^ (e₁ - e₂) := by
      rw [← two_zpow_add]; congr 1; lia
    grind
  have hk : T ≤ f.quantumExp (Ref.log2 (m₁ <<< (e₁ - e₂ - T).toNat) m₂ T) := by
    refine Int.le_trans hT2 ?_
    rw [targetExponent_eq]
    apply Grid.quantumExp_mono
    rw [Ref.log2_eq _ _ _ hn h₂, hval]
    have hq : 0 < (m₁ : Rat) / m₂ * 2 ^ (e₁ - e₂) := Rat.mul_pos (Ref.natDiv_pos h₁ h₂) (two_zpow_pos _)
    have hb := (natLog2_bounds m₁ m₂ h₁ h₂).1
    have : (2 : Rat) ^ ((Nat.log2 m₁ : Int) - Nat.log2 m₂ - 1 + (e₁ - e₂)) ≤ (m₁ : Rat) / m₂ * 2 ^ (e₁ - e₂) := by
      rw [two_zpow_add]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hb) (Rat.le_of_lt (two_zpow_pos _))
    have := Grid.le_log2_of_pow_le hq this
    unfold totalExponent; lia
  have h := pack_roundWithAccuracy (f := f) (s != t) hn h₂ hk
  rw [← sgn_div] at h
  rw [h]
  apply ref_round_eq_finite _ hn h₂
  rw [Rat.mul_assoc (Value.signRat (s != t)), hval]
  have hp1 := two_zpow_ne_zero e₂
  have hm2 : (m₂ : Rat) ≠ 0 := by exact_mod_cast (show m₂ ≠ 0 by lia)
  rw [show (2 : Rat) ^ (e₁ - e₂) = 2 ^ e₁ / 2 ^ e₂ from two_zpow_sub _ _]
  cases s <;> cases t <;> simp [Value.signRat] <;> grind

theorem rat_zero_div (x : Rat) : 0 / x = 0 := by grind

theorem div_eq (hP : P.CoreCompatible f) (a b : Bits f) :
    canon (Spec.div P f .nearestEven a b).1 =
      pack f.toCore (UnpackedFloat.div f.toCore (UnpackedFloat.unpack f.toCore a)
        (UnpackedFloat.unpack f.toCore b)) := by
  rw [unpack_eq, unpack_eq]
  unfold Spec.div Policy.unpack2
  rw [hP.flushInput]
  simp only
  by_cases hn : (a.isNaN || b.isNaN) = true
  · exact binop_nan hP hn (UnpackedFloat.div f.toCore) (fun u => rfl) (fun u => by cases u <;> rfl)
  · obtain ⟨ha, hb⟩ := not_nan2 hn
    rw [hP.lawful.nan2_none a b ha hb]
    simp only
    have hinv := canon_of_isNaN (PolicyIndependence.invalid_isNaN (f := f) hP.lawful hf.wf)
    rcases classify ha with ⟨s, hda⟩ | ⟨s, hda⟩ | ⟨s, be, m, hda, hsa⟩ <;>
    rcases classify hb with ⟨t, hdb⟩ | ⟨t, hdb⟩ | ⟨t, be', m', hdb, hsb⟩ <;>
    rw [sign_of_decode hda, sign_of_decode hdb] <;>
    rw [hda, hdb] <;>
    (try simp only [isZero_finite hsa]) <;> (try simp only [isZero_finite hsb]) <;>
    simp only [isZero_zero, ite_true, ite_false, Value.sign, Bool.false_eq_true] <;>
    first
    | (rw [hinv]; rfl)
    | (apply canon_eq_pack
       (try simp only [ofValue_finite hsa]); (try simp only [ofValue_finite hsb])
       simp only [ofValue_inf, ofValue_zero, UnpackedFloat.div, sgn_div]
       first
       | exact (pack_infinity_eq (f := f) _).symm
       | exact (pack_zero_eq (f := f) _).symm
       | (rw [policy_finite_fst hP.flushOutput]
          first
          | (rw [rat_zero, rat_zero_div, finite_zero_rat]; exact (pack_zero_eq (f := f) _).symm)
          | (rw [rat_finite, rat_finite, ← sgn_div]
             exact (pack_div_finite (Nat.pos_of_ne_zero hsa) (Nat.pos_of_ne_zero hsb) _).symm)))

omit hf in
theorem nan1_result (hP : P.CoreCompatible f) {a : Bits f} (hn : a.isNaN = true) :
    ∃ r, P.nan.nan1 a = some r ∧ r.1.isNaN = true := by
  have h := hP.nan1 a hn
  cases hr : P.nan.nan1 a with
  | none => rw [hr] at h; simp at h
  | some r => rw [hr] at h; simp at h; exact ⟨r, rfl, h⟩

omit hf in
/-- The bits of the square root under a policy without output flushing do not depend on the
tininess rule or exact-tiny underflow. -/
theorem sqrtPosP_fst_eq (hP : P.flushOutput f = none) (rm : RoundingMode) (x : Rat) :
    (Spec.sqrtPosP P f rm x).1 = (Spec.sqrtPos f rm x).1 := by
  unfold Spec.sqrtPosP
  rw [hP]
  simp only
  have : (Spec.sqrtPosWith P.tininess f rm x).1 = (Spec.sqrtPos f rm x).1 := by
    cases P.tininess <;> rfl
  cases (P.exactTinyUnderflow && Spec.sqrtTiny P.tininess f rm x) <;> exact this

theorem sqrt_eq (hP : P.CoreCompatible f) (a : Bits f) :
    canon (Spec.sqrt P f .nearestEven a).1 =
      pack f.toCore (UnpackedFloat.sqrt f.toCore (UnpackedFloat.unpack f.toCore a)) := by
  rw [unpack_eq]
  unfold Spec.sqrt Policy.unpack1
  rw [hP.flushInput]
  simp only
  cases ha : a.isNaN
  · rw [hP.lawful.nan1_none a ha]
    simp only
    have hva := decode_valid a
    have hinv := canon_of_isNaN (PolicyIndependence.invalid_isNaN (f := f) hP.lawful hf.wf)
    rcases classify ha with ⟨s, hda⟩ | ⟨s, hda⟩ | ⟨s, be, m, hda, hsa⟩
    · rw [hda]; cases s
      · apply canon_eq_pack
        exact (pack_infinity_eq (f := f) false).symm
      · rw [hinv]; rfl
    · rw [hda]
      simp only [isZero_zero, ite_true]
      rw [canon_of_not_isNaN ha, ofValue_zero]
      rw [← encode_decode a, hda]
      exact (pack_zero_eq (f := f) s).symm
    · rw [hda]
      simp only [isZero_finite hsa, Bool.false_eq_true, ite_false, Value.sign]
      rw [ofValue_finite hsa]
      cases s
      · simp only [Bool.false_eq_true, ite_false]
        apply canon_eq_pack
        rw [sqrtPosP_fst_eq hP.flushOutput, rat_finite]
        simp only [Value.signRat, ite_false, Bool.false_eq_true, Rat.one_mul]
        rw [hda] at hva
        have ca := canonical hva
        exact (pack_sqrtCore (Nat.pos_of_ne_zero hsa) ca.1 ca.2.1).symm
      · simp only [ite_true]
        rw [hinv]; rfl
  · obtain ⟨r, hr, hrn⟩ := nan1_result hP ha
    rw [hr]; simp only
    rw [canon_of_isNaN hrn, ofValue_decode_of_isNaN ha]
    rfl

/-! ## Fused multiply-add -/

omit hf in
theorem nan3_result (hP : P.CoreCompatible f) {x y z : Bits f}
    (hn : (x.isNaN || y.isNaN || z.isNaN) = true) :
    ∃ r, P.nan.nan3 x y z = some r ∧ r.1.isNaN = true := by
  have h := hP.nan3 x y z hn
  cases hr : P.nan.nan3 x y z with
  | none => rw [hr] at h; simp at h
  | some r => rw [hr] at h; simp at h; exact ⟨r, rfl, h⟩

/-- Core's fused multiply-add of three finite nonzero values. -/
theorem pack_fma_finite (s t u : Bool) (be m be' m' be'' m'' : Nat)
    (hsx : (Value.finite s be m : Value f).sig ≠ 0) (hsy : (Value.finite t be' m' : Value f).sig ≠ 0)
    (hsz : (Value.finite u be'' m'' : Value f).sig ≠ 0) :
    (pack f.toCore (UnpackedFloat.fma f.toCore (ofValue (Value.finite s be m : Value f))
      (ofValue (Value.finite t be' m' : Value f)) (ofValue (Value.finite u be'' m'' : Value f))) : Bits f) =
      (Spec.finite f .nearestEven ((Value.finite s be m : Value f).rat * (Value.finite t be' m' : Value f).rat +
        (Value.finite u be'' m'' : Value f).rat) false).1 := by
  rw [ofValue_finite hsx, ofValue_finite hsy, ofValue_finite hsz]
  simp only [UnpackedFloat.fma, decreaseExponent]
  rw [show (Sign.positive) = sgn false from rfl, pack_normalize, sgn_mul, aligned_val,
    rat_finite, rat_finite, rat_finite, Rat.natCast_mul, two_zpow_add]
  cases s <;> cases t <;> simp [Value.signRat] <;> grind

theorem rat_zero_add (x : Rat) : 0 + x = x := by grind
theorem rat_add_zero (x : Rat) : x + 0 = x := by grind
theorem rat_zero_mul (x : Rat) : 0 * x = 0 := by grind
theorem rat_mul_zero (x : Rat) : x * 0 = 0 := by grind

theorem fma_eq (hP : P.CoreCompatible f) (x y z : Bits f) :
    canon (Spec.fma P f .nearestEven x y z).1 =
      pack f.toCore (UnpackedFloat.fma f.toCore (UnpackedFloat.unpack f.toCore x)
        (UnpackedFloat.unpack f.toCore y) (UnpackedFloat.unpack f.toCore z)) := by
  rw [unpack_eq, unpack_eq, unpack_eq]
  unfold Spec.fma Policy.unpack3
  rw [hP.flushInput]
  simp only
  by_cases hn : (x.isNaN || y.isNaN || z.isNaN) = true
  · obtain ⟨r, hr, hrn⟩ := nan3_result hP hn
    have hinv := PolicyIndependence.invalid_isNaN (f := f) hP.lawful hf.wf
    rw [hr]; simp only
    have hl : canon (bif P.fmaZeroInfQNaN && ((decode x).isZero && (decode y).isInf ||
        (decode x).isInf && (decode y).isZero) && z.isQNaN && !x.isNaN && !y.isNaN then P.invalid f
        else r).1 = pack f.toCore .notANumber := by
      cases (P.fmaZeroInfQNaN && ((decode x).isZero && (decode y).isInf ||
        (decode x).isInf && (decode y).isZero) && z.isQNaN && !x.isNaN && !y.isNaN)
      · exact canon_of_isNaN hrn
      · exact canon_of_isNaN hinv
    rw [hl]
    congr 1
    cases hx : x.isNaN
    · cases hy : y.isNaN
      · have hz : z.isNaN = true := by simpa [hx, hy] using hn
        rw [ofValue_decode_of_isNaN hz]
        cases ofValue (decode x) <;> cases ofValue (decode y) <;> rfl
      · rw [ofValue_decode_of_isNaN hy]
        cases ofValue (decode x) <;> rfl
    · rw [ofValue_decode_of_isNaN hx]; rfl
  · have hx : x.isNaN = false := by cases h : x.isNaN <;> simp_all
    have hy : y.isNaN = false := by cases h : y.isNaN <;> simp_all
    have hz : z.isNaN = false := by cases h : z.isNaN <;> simp_all
    rw [hP.lawful.nan3_none x y z hx hy hz]
    simp only
    have hvx := decode_valid x
    have hvy := decode_valid y
    have hvz := decode_valid z
    have hinv := canon_of_isNaN (PolicyIndependence.invalid_isNaN (f := f) hP.lawful hf.wf)
    rcases classify hx with ⟨s, hdx⟩ | ⟨s, hdx⟩ | ⟨s, be, m, hdx, hsx⟩ <;>
    rcases classify hy with ⟨t, hdy⟩ | ⟨t, hdy⟩ | ⟨t, be', m', hdy, hsy⟩ <;>
    rcases classify hz with ⟨u, hdz⟩ | ⟨u, hdz⟩ | ⟨u, be'', m'', hdz, hsz⟩ <;>
    rw [hdx, hdy, hdz] <;> rw [hdx] at hvx <;> rw [hdy] at hvy <;> rw [hdz] at hvz <;>
    (try simp only [isZero_finite hsx]) <;> (try simp only [isZero_finite hsy]) <;>
    (try simp only [isZero_finite hsz]) <;>
    (try simp only [ofValue_finite hsx]) <;> (try simp only [ofValue_finite hsy]) <;>
    (try simp only [ofValue_finite hsz]) <;>
    simp only [isZero_zero, isZero_inf, Value.isInf, Value.sign, ofValue_inf, ofValue_zero,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_false,
      Bool.or_true, ite_true, ite_false, Bool.false_eq_true, UnpackedFloat.fma,
      sgn_mul, sgn_beq] <;>
    first
    | exact hinv
    | exact canon_eq_pack (pack_infinity_eq (f := f) _).symm
    | (cases s <;> cases t <;> cases u <;> simp (config := { decide := true }) only [ite_true, ite_false] <;>
       first
       | exact hinv
       | exact canon_eq_pack (pack_infinity_eq (f := f) _).symm)
    | (rw [policy_finite_fst hP.flushOutput]
       first
       | (have h := pack_fma_finite s t u be m be' m' be'' m'' hsx hsy hsz
          simp only [ofValue_finite hsx, ofValue_finite hsy, ofValue_finite hsz, UnpackedFloat.fma,
            sgn_mul] at h
          exact canon_eq_pack h.symm)
       | (rw [rat_zero u, rat_add_zero]
          apply canon_eq_pack
          rw [← sgn_mul, pack_mul_finite hvx hvy hsx hsy])
       | (simp only [rat_zero, rat_zero_mul, rat_mul_zero, rat_zero_add, rat_add_zero]
          apply canon_eq_pack
          rw [finite_self hvz rfl (rat_ne_zero hsz), ← ofValue_finite hsz]
          exact (pack_ofValue hvz rfl).symm)
       | (simp only [rat_zero, rat_zero_mul, rat_mul_zero, rat_add_zero, decide_true,
            Bool.true_and]
          rw [finite_zero_rat]
          cases s <;> cases t <;> cases u <;> simp (config := { decide := true }) only [ite_true, ite_false] <;>
          exact canon_eq_pack (pack_zero_eq (f := f) _).symm))

/-! ## From NaN-canonical agreement to bit equality

Each agreement theorem above has the form `canon x = pack u`.  The two lemmas
below turn it into the form a `@[csimp]` lemma consumes: `x` is a NaN exactly
when core's result is, and otherwise `x` is core's result bit for bit. -/

theorem isNaN_canonNaN : (encode (Value.nan false (Value.quietBit f)) : Bits f).isNaN = true := by
  unfold Bits.isNaN
  rw [decode_encode (v := Value.nan false (Value.quietBit f))
    ⟨Nat.two_pow_pos _, Bits.quietBit_lt hf.wf⟩]
  rfl

theorem isNaN_canon (x : Bits f) : (canon x).isNaN = x.isNaN := by
  unfold canon
  cases h : x.isNaN
  · simp only [Bool.false_eq_true, ite_false]; exact h
  · simp only [ite_true]; exact isNaN_canonNaN

theorem isNaN_of_canon_eq {x : Bits f} {u : UnpackedFloat} (h : canon x = pack f.toCore u) :
    x.isNaN = Bits.isNaN (f := f) (pack f.toCore u) := by
  rw [← isNaN_canon, h]

theorem eq_of_canon_eq {x : Bits f} {u : UnpackedFloat} (h : canon x = pack f.toCore u)
    (hn : Bits.isNaN (f := f) (pack f.toCore u) = false) : x = pack f.toCore u := by
  rw [← h, canon_of_not_isNaN (by rw [isNaN_of_canon_eq h]; exact hn)]

/-- Core's reading of the canonicalised encoding is its reading of the encoding: unpacking
ignores NaN payloads. -/
theorem unpack_pack_unpack (x : Bits f) :
    UnpackedFloat.unpack f.toCore (pack f.toCore (UnpackedFloat.unpack f.toCore x) : Bits f) =
      UnpackedFloat.unpack f.toCore x := by
  rw [unpack_eq (f := f) x]
  cases h : x.isNaN
  · have e := pack_ofValue_decode (f := f) h
    erw [e]; exact unpack_eq x
  · rw [ofValue_decode_of_isNaN h]
    erw [pack_notANumber_eq, unpack_eq]
    rw [decode_encode (v := Value.nan false (Value.quietBit f)) ⟨Nat.two_pow_pos _, Bits.quietBit_lt hf.wf⟩]
    rfl

end Core
end IEEEFloat