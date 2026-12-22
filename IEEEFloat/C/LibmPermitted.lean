/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.C.LibmExact
public import IEEEFloat.C.Permitted
public import IEEEFloat.Theory.DefaultNaN
public import IEEEFloat.Theory.PolicyBits
public import IEEEFloat.Fast.NatBits

@[expose] public section

/-!
# Results C permits for the exactly specified library functions

The rules of `IEEEFloat/C/Permitted.lean`, for the functions of
`IEEEFloat/C/LibmSpec.lean`: against the target-independent reference (the
specification at `refPolicy`, rounding to nearest), a non-NaN result is
forced exactly; a NaN result may be any quiet NaN (F.2.1, F.10 ¶11); and if
an operand is a signalling NaN, every result is permitted (F.2.1).  The
integer outputs follow 7.12:

* `remquo`'s quotient (7.12.10.3), for finite `x` and `y ≠ 0`, has the
  sign of `x / y` and a magnitude congruent to the integral quotient modulo
  `2^3` (`RemquoPermitted`), and for finite `x` and infinite `y`, where the
  integral quotient is `0`, a magnitude that is a multiple of `2^3` with the
  sign of the zero `x / y`; C leaves it unspecified when the result is a
  NaN;
* `frexp`'s exponent (7.12.6.4) is the reference one for a finite value,
  unspecified for an infinity or a NaN (`FrexpPermitted`);
* `ilogb` (7.12.6.5) gives the exponent of a finite nonzero value,
  `INT_MAX` for an infinity, `FP_ILOGB0` for a zero and `FP_ILOGBNAN` for a
  NaN, where `FP_ILOGB0` is `INT_MIN` or `-INT_MAX` and `FP_ILOGBNAN` is
  `INT_MAX` or `INT_MIN` (`IlogbPermitted`).

The flags are not part of the predicates, as for the operations of
`IEEEFloat/C/Permitted.lean`; `IEEEFloat/C/LibmExact.lean` gives those of
the exact functions.

An architecture's results are permitted when its NaN rules are lawful and
quiet (`NaNRules.Quiet`: a NaN operand gives a quiet NaN, and the default
NaN is quiet) and it does not flush results: `fmod_permitted` and the
others.  `fdim` and `nexttoward` take the architecture's subtraction and
NaN conversion, with the hypotheses they need.
-/

namespace IEEEFloat

/-- NaN rules whose NaN results are quiet: a NaN operand of a one- or
two-operand operation gives a quiet NaN, and the default NaN is quiet. -/
structure NaNRules.Quiet (N : NaNRules) : Prop where
  nan1_some : ∀ {f : Format}, f.WF → ∀ a : Bits f, a.isNaN = true →
    ∃ r, N.nan1 a = some r ∧ r.1.isQNaN = true
  nan2_some : ∀ {f : Format}, f.WF → ∀ a b : Bits f, (a.isNaN || b.isNaN) = true →
    ∃ r, N.nan2 a b = some r ∧ r.1.isQNaN = true
  defaultNaN_isQNaN : ∀ {f : Format}, f.WF → (N.defaultNaN f).isQNaN = true

namespace C

variable {f : Format}

theorem isNaN_of_isQNaN {a : Bits f} (h : a.isQNaN = true) : a.isNaN = true := by
  rw [Fast.N.isQNaN_eq] at h; cases h1 : a.isNaN <;> simp_all

theorem refQNaN_isQNaN (hf : f.WF) (s : Bool) : (refQNaN f s).isQNaN = true := by
  rw [Fast.N.isQNaN_eq, refQNaN_isNaN hf]
  have hlt : Value.quietBit f < 2 ^ f.fracBits := by
    unfold Value.quietBit
    exact Nat.pow_lt_pow_right (by decide) (by unfold Format.fracBits; have := hf.2; lia)
  show (true && !(decode (encode (Value.nan s (Value.quietBit f) : Value f))).isSNaN) = true
  rw [decode_encode (v := (Value.nan s (Value.quietBit f) : Value f)) ⟨Nat.two_pow_pos _, hlt⟩]
  simp only [Value.isSNaN, Value.cls]
  have : Value.quietBit f / Value.quietBit f % 2 = 1 := by
    rw [Nat.div_self (by unfold Value.quietBit; exact Nat.two_pow_pos _)]
  simp [this]

/-- The reference NaN rules are quiet. -/
theorem refNaN_quiet : refNaN.Quiet where
  nan1_some {f} hf a ha := by
    refine ⟨(refQNaN f a.sign, { invalid := a.isSNaN }), ?_, refQNaN_isQNaN hf _⟩
    show (if a.isNaN then some _ else none) = _
    rw [ha]; rfl
  nan2_some {f} hf a b h := by
    refine ⟨(refQNaN f (if a.isNaN then a else b).sign, { invalid := a.isSNaN || b.isSNaN }), ?_,
      refQNaN_isQNaN hf _⟩
    show (if (a.isNaN || b.isNaN) then some _ else none) = _
    rw [h]; rfl
  defaultNaN_isQNaN hf := refQNaN_isQNaN hf false

/-! ## The predicate -/

/-- `r` is permitted for a function with operands `ops` and reference result
`x`: any result if an operand is a signalling NaN, otherwise `QuietRel`. -/
def LibmPermittedBy (ops : List (Bits f)) (r x : Bits f) : Prop :=
  ops.any (·.isSNaN) = true ∨ QuietRel r x

instance (ops : List (Bits f)) (r x : Bits f) : Decidable (LibmPermittedBy ops r x) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Two results that are both non-NaN and equal, or a quiet NaN against a
NaN, are related. -/
theorem quietRel_of (r x : Bits f) (h : (x.isNaN = false ∧ r = x) ∨ (x.isNaN = true ∧ r.isQNaN = true)) :
    QuietRel r x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun h => (by rw [h1] at h; cases h)⟩
  · exact ⟨fun h => (by rw [h1] at h; cases h), fun _ => h2⟩

theorem quietRel_self (r : Bits f) (h : r.isNaN = false) : QuietRel r r :=
  quietRel_of r r (Or.inl ⟨h, rfl⟩)

/-- The reference `fdim` subtracts with the reference policy. -/
def refSub (f : Format) (a b : Bits f) : Bits f × Flags := Spec.sub refPolicy f .nearestEven a b

/-- The reference NaN conversion of `nexttoward`'s `y`. -/
def refConv (g f : Format) (b : Bits g) : Bits f × Flags := refPolicy.nan.convert g f b

/-- `fmod(x, y)` permitted results. -/
def FmodPermitted (a b r : Bits f) : Prop := LibmPermittedBy [a, b] r (fmod refPolicy a b).1
/-- `remainder(x, y)` permitted results. -/
def RemainderPermitted (a b r : Bits f) : Prop := LibmPermittedBy [a, b] r (remainder refPolicy a b).1
/-- `ldexp`, `scalbn`, `scalbln` permitted results, in the default rounding. -/
def ScalbnPermitted (a : Bits f) (n : Int) (r : Bits f) : Prop :=
  LibmPermittedBy [a] r (scalbn refPolicy .nearestEven a n).1
/-- `logb(x)` permitted results. -/
def LogbPermitted (a r : Bits f) : Prop := LibmPermittedBy [a] r (logb refPolicy a).1
/-- `nextafter(x, y)` permitted results. -/
def NextafterPermitted (a b r : Bits f) : Prop := LibmPermittedBy [a, b] r (nextafter refPolicy a b).1
/-- `nexttoward(x, y)` permitted results, `y` of format `g`. -/
def NexttowardPermitted {g : Format} (a : Bits f) (b : Bits g) (r : Bits f) : Prop :=
  a.isSNaN = true ∨ b.isSNaN = true ∨ QuietRel r (nexttoward refPolicy (refConv g f) a b).1
/-- `fdim(x, y)` permitted results, in the default rounding. -/
def FdimPermitted (a b r : Bits f) : Prop :=
  LibmPermittedBy [a, b] r (fdim refPolicy (refSub f) a b).1

/-- `frexp(x, &e)`: the fraction as `LibmPermittedBy`, and for a finite `x`
the reference exponent. -/
def FrexpPermitted (a r : Bits f) (e : Int) : Prop :=
  LibmPermittedBy [a] r (frexp refPolicy a).1.1 ∧ (a.isFinite = true → e = (frexp refPolicy a).2)

/-- The integral quotient of `remainder`, where it is defined. -/
def remquoN (a b : Bits f) : Int := remQuot true ((decode a).rat / (decode b).rat)

/-- `remquo(x, y, &q)`: the remainder as `RemainderPermitted`, and, for finite
`x` and `y ≠ 0`, a quotient with the sign of `x / y` and a
magnitude congruent to the integral quotient modulo `2^3` (7.12.10.3).  For
a finite `x` and an infinite `y` the integral quotient is `0` (`x / y` is a
zero, negative when the signs of `x` and `y` differ), so the magnitude is a multiple of
`2^3` and a nonzero `q` has that sign. -/
def RemquoPermitted (a b r : Bits f) (q : Int) : Prop :=
  RemainderPermitted a b r ∧ ((decode a).isFinite = true → (decode b).isFinite = true →
    (decode b).isZero = false →
    q.natAbs % 8 = (remquoN a b).natAbs % 8 ∧
      (q < 0 → (decode a).rat / (decode b).rat < 0) ∧ (0 < q → 0 < (decode a).rat / (decode b).rat)) ∧
    ((decode a).isFinite = true → (decode b).isInf = true →
      q.natAbs % 8 = 0 ∧ (q < 0 → a.sign = !b.sign) ∧ (0 < q → a.sign = b.sign))

/-- `ilogb(x)` permitted results (7.12.6.5, F.10.3.5). -/
def IlogbPermitted (a : Bits f) (n : Int) : Prop :=
  match decode a with
  | x@(.finite ..) => if x.isZero then n = -2 ^ 31 ∨ n = -(2 ^ 31 - 1) else n = logbInt x
  | .inf _ => n = 2 ^ 31 - 1
  | .nan .. => n = 2 ^ 31 - 1 ∨ n = -2 ^ 31

instance (a b r : Bits f) : Decidable (FmodPermitted a b r) := by unfold FmodPermitted; infer_instance
instance (a b r : Bits f) : Decidable (RemainderPermitted a b r) := by
  unfold RemainderPermitted; infer_instance
instance (a b r : Bits f) : Decidable (NextafterPermitted a b r) := by
  unfold NextafterPermitted; infer_instance

/-! ## Architectures with quiet NaN rules give permitted results -/

/-! ## Steps are not NaNs -/

/-- A step from a non-NaN encoding other than the infinity of the direction is
not a NaN. -/
theorem next_isNaN (hf : f.WF) (up : Bool) {a : Bits f} (ha : a.isNaN = false)
    (h : decode a ≠ .inf (!up)) : (Bits.next up a).isNaN = false := by
  refine (Libm.next_key hf.1 (by have := hf.2; lia) up a ha ?_).1
  rintro ⟨h1, h2⟩
  apply h
  unfold Bits.isInf at h1
  rw [← h2]
  unfold Bits.sign
  rw [decode_eq_decodeFields] at h1 ⊢
  unfold decodeFields at h1 ⊢
  split at h1
  · split at h1
    · rename_i h3 h4; rw [ite_eq_left h3, ite_eq_left h4]; rfl
    · simp [Value.isInf] at h1
  · simp [Value.isInf] at h1

/-- `+∞` is below nothing and `−∞` above nothing. -/
theorem cmp_inf {g : Format} {a : Bits f} {b : Bits g} (s : Bool) (ha : decode a = .inf s) :
    cmpAcross a b ≠ (if s then .gt else .lt) := by
  unfold cmpAcross
  rw [ha]
  generalize decode b = y
  cases s <;> rcases y with ⟨_, _, _⟩ | ⟨_ | _⟩ | ⟨_, _⟩ <;>
    simp [Value.isNaN] <;> (repeat' split) <;> simp_all <;> grind

theorem spec_cmp_inf {a b : Bits f} (s : Bool) (ha : decode a = .inf s) :
    Spec.cmp f a b ≠ (if s then .gt else .lt) := by
  unfold Spec.cmp
  rw [ha]
  generalize decode b = y
  cases s <;> rcases y with ⟨_, _, _⟩ | ⟨_ | _⟩ | ⟨_, _⟩ <;>
    simp [Value.isNaN] <;> (repeat' split) <;> simp_all <;> grind

/-- The step `nextafter` takes is not a NaN. -/
theorem next_of_cmp_isNaN (hf : f.WF) {a : Bits f} (ha : a.isNaN = false) {c : Spec.Cmp}
    (hc : c = .lt ∨ c = .gt) (hnot : ∀ s, decode a = .inf s → c ≠ (if s then .gt else .lt)) :
    (Bits.next (c == .lt) a).isNaN = false := by
  apply next_isNaN hf _ ha
  intro h
  rcases hc with hc | hc <;> subst hc
  · exact hnot false h rfl
  · exact hnot true h rfl

section
variable (P : Policy) (hN : P.nan.Lawful) (hQ : P.nan.Quiet) (hfl : ∀ g, P.flushOutput g = none)
  (hf : f.WF)

theorem finite_rel (hfl : ∀ g, P.flushOutput g = none) (hf : f.WF) (rm : RoundingMode) (q : Rat) (s : Bool) :
    QuietRel (P.finite f rm q s).1 (refPolicy.finite f rm q s).1 := by
  rw [PolicyBits.finite_fst (Q := refPolicy) (fun h => absurd (hfl f) h) (by funext g; exact hfl g)]
  exact quietRel_self _ (Policy.finite_isNaN _ hf _ _ _)

theorem invalid_rel (hQ : P.nan.Quiet) (hf : f.WF) : QuietRel (P.invalid f).1 (refPolicy.invalid f).1 :=
  quietRel_of _ _ (Or.inr ⟨isNaN_of_isQNaN (refQNaN_isQNaN hf false), hQ.defaultNaN_isQNaN hf⟩)

/-- The NaN case of a two-operand function. -/
theorem nan2_rel (hQ : P.nan.Quiet) (hf : f.WF) {a b : Bits f} (hn : (a.isNaN || b.isNaN) = true)
    (k k' : Bits f × Flags) :
    QuietRel (match P.nan.nan2 a b with | some r => r | none => k).1
      (match refPolicy.nan.nan2 a b with | some r => r | none => k').1 := by
  obtain ⟨r, hr, hq⟩ := hQ.nan2_some hf a b hn
  obtain ⟨r', hr', hq'⟩ := refNaN_quiet.nan2_some hf a b hn
  show QuietRel (match P.nan.nan2 a b with | some r => r | none => k).1
    (match refNaN.nan2 a b with | some r => r | none => k').1
  rw [hr, hr']
  exact quietRel_of _ _ (Or.inr ⟨isNaN_of_isQNaN hq', hq⟩)

theorem nan1_rel (hQ : P.nan.Quiet) (hf : f.WF) {a : Bits f} (hn : a.isNaN = true)
    (k k' : Bits f × Flags) :
    QuietRel (match P.nan.nan1 a with | some r => r | none => k).1
      (match refPolicy.nan.nan1 a with | some r => r | none => k').1 := by
  obtain ⟨r, hr, hq⟩ := hQ.nan1_some hf a hn
  obtain ⟨r', hr', hq'⟩ := refNaN_quiet.nan1_some hf a hn
  show QuietRel (match P.nan.nan1 a with | some r => r | none => k).1
    (match refNaN.nan1 a with | some r => r | none => k').1
  rw [hr, hr']
  exact quietRel_of _ _ (Or.inr ⟨isNaN_of_isQNaN hq', hq⟩)

theorem not_nan2 {a b : Bits f} (hn : ¬(a.isNaN || b.isNaN) = true) :
    a.isNaN = false ∧ b.isNaN = false := by
  constructor <;> (cases h : a.isNaN <;> cases h' : b.isNaN <;> simp_all)

include hN hQ hfl hf

theorem remGen_rel (near : Bool) (a b : Bits f) :
    QuietRel (remGen P near a b).1 (remGen refPolicy near a b).1 := by
  unfold remGen
  by_cases hn : (a.isNaN || b.isNaN) = true
  · exact nan2_rel P hQ hf hn _ _
  · obtain ⟨ha, hb⟩ := not_nan2 hn
    rw [hN.nan2_none a b ha hb]
    show QuietRel _ (match refNaN.nan2 a b with | some r => r | none => _).1
    rw [refNaN_lawful.nan2_none a b ha hb]
    simp only
    generalize decode a = x
    generalize decode b = y
    rcases x with ⟨_, _, _⟩ | _ | ⟨_, _⟩ <;> rcases y with ⟨_, _, _⟩ | _ | ⟨_, _⟩ <;>
      simp only <;>
      first
      | exact invalid_rel P hQ hf
      | exact quietRel_self _ ha
      | (split <;> first | exact invalid_rel P hQ hf | exact finite_rel P hfl hf _ _ _)

theorem fmod_permitted (a b : Bits f) : FmodPermitted a b (fmod P a b).1 :=
  Or.inr (remGen_rel P hN hQ hfl hf false a b)

theorem remainder_permitted (a b : Bits f) : RemainderPermitted a b (remainder P a b).1 :=
  Or.inr (remGen_rel P hN hQ hfl hf true a b)

theorem scalbn_permitted (a : Bits f) (n : Int) : ScalbnPermitted a n (scalbn P .nearestEven a n).1 := by
  refine Or.inr ?_
  unfold scalbn
  by_cases hn : a.isNaN = true
  · exact nan1_rel P hQ hf hn _ _
  · have ha : a.isNaN = false := by simpa using hn
    rw [hN.nan1_none a ha]
    show QuietRel _ (match refNaN.nan1 a with | some r => r | none => _).1
    rw [refNaN_lawful.nan1_none a ha]
    simp only
    generalize decode a = x
    rcases x with ⟨_, _, _⟩ | _ | ⟨_, _⟩ <;> simp only <;>
      first | exact quietRel_self _ ha | (split <;> first | exact quietRel_self _ ha | exact finite_rel P hfl hf _ _ _)

theorem logb_permitted (a : Bits f) : LogbPermitted a (logb P a).1 := by
  refine Or.inr ?_
  unfold logb
  by_cases hn : a.isNaN = true
  · exact nan1_rel P hQ hf hn _ _
  · have ha : a.isNaN = false := by simpa using hn
    rw [hN.nan1_none a ha]
    show QuietRel _ (match refNaN.nan1 a with | some r => r | none => _).1
    rw [refNaN_lawful.nan1_none a ha]
    simp only
    have hi : ∀ s, (Spec.inf f s).isNaN = false := fun s => by
      unfold Spec.inf Bits.isNaN
      rw [decode_encode (v := (Value.inf s : Value f)) trivial]; rfl
    generalize decode a = x
    rcases x with ⟨_, _, _⟩ | _ | ⟨_, _⟩ <;> simp only <;>
      first | exact quietRel_self _ (hi _) | (split <;> first | exact quietRel_self _ (hi _) | exact finite_rel P hfl hf _ _ _)

theorem frexp_permitted (a : Bits f) :
    FrexpPermitted a (frexp P a).1.1 (frexp P a).2 := by
  unfold FrexpPermitted
  by_cases hn : a.isNaN = true
  · obtain ⟨r, hr, hq⟩ := hQ.nan1_some hf a hn
    obtain ⟨r', hr', hq'⟩ := refNaN_quiet.nan1_some hf a hn
    have hr2 : refPolicy.nan.nan1 a = some r' := hr'
    unfold frexp
    rw [hr, hr2]
    refine ⟨Or.inr (quietRel_of _ _ (Or.inr ⟨isNaN_of_isQNaN hq', hq⟩)), fun hfin => ?_⟩
    exfalso
    unfold Bits.isFinite at hfin; unfold Bits.isNaN at hn
    generalize decode a = x at hfin hn
    cases x <;> simp_all [Value.isFinite, Value.isNaN]
  · have ha : a.isNaN = false := by simpa using hn
    unfold frexp
    have h2 : refPolicy.nan.nan1 a = none := refNaN_lawful.nan1_none a ha
    rw [hN.nan1_none a ha, h2]
    simp only
    generalize decode a = x
    rcases x with ⟨_, _, _⟩ | _ | ⟨_, _⟩ <;> simp only
    · split
      · exact ⟨Or.inr (quietRel_self _ ha), fun _ => rfl⟩
      · exact ⟨Or.inr (finite_rel P hfl hf _ _ _), fun _ => rfl⟩
    · exact ⟨Or.inr (quietRel_self _ ha), fun _ => trivial⟩
    · exact ⟨Or.inr (quietRel_self _ ha), fun _ => trivial⟩

omit hfl in
theorem nextafter_permitted (a b : Bits f) : NextafterPermitted a b (nextafter P a b).1 := by
  refine Or.inr ?_
  unfold nextafter
  by_cases hn : (a.isNaN || b.isNaN) = true
  · exact nan2_rel P hQ hf hn _ _
  · obtain ⟨ha, hb⟩ := not_nan2 hn
    rw [hN.nan2_none a b ha hb]
    show QuietRel _ (match refNaN.nan2 a b with | some r => r | none => _).1
    rw [refNaN_lawful.nan2_none a b ha hb]
    simp only
    have hnot : ∀ s, decode a = .inf s → Spec.cmp f a b ≠ (if s then .gt else .lt) :=
      fun s h => spec_cmp_inf s h
    generalize hc : Spec.cmp f a b = c at hnot
    cases c <;> simp only
    · exact quietRel_self _ (next_of_cmp_isNaN hf ha (Or.inl rfl) hnot)
    · exact quietRel_self _ hb
    · exact quietRel_self _ (next_of_cmp_isNaN hf ha (Or.inr rfl) hnot)
    · exfalso; unfold Spec.cmp at hc
      have ha' : (decode a).isNaN = false := ha
      have hb' : (decode b).isNaN = false := hb
      simp only [ha', hb', Bool.or_false, Bool.false_eq_true, ite_false] at hc
      revert hc; (repeat' split) <;> simp

omit hfl in
theorem fdim_permitted (sub : Bits f → Bits f → Bits f × Flags)
    (hsub : ∀ a b, a.isNaN = false → b.isNaN = false → Spec.cmp f a b = .gt →
      (sub a b).1 = (refSub f a b).1 ∧ (sub a b).1.isNaN = false) (a b : Bits f) :
    FdimPermitted a b (fdim P sub a b).1 := by
  refine Or.inr ?_
  unfold fdim
  by_cases hn : (a.isNaN || b.isNaN) = true
  · exact nan2_rel P hQ hf hn _ _
  · obtain ⟨ha, hb⟩ := not_nan2 hn
    rw [hN.nan2_none a b ha hb]
    show QuietRel _ (match refNaN.nan2 a b with | some r => r | none => _).1
    rw [refNaN_lawful.nan2_none a b ha hb]
    simp only
    split
    · rename_i h
      have := hsub a b ha hb (by simpa using h)
      rw [this.1]; exact quietRel_self _ (this.1 ▸ this.2)
    · exact quietRel_self _ (by
        unfold Spec.zero Bits.isNaN
        rw [decode_encode (v := (Value.zero false : Value f))
          ⟨by unfold Format.maxBExp; have := Nat.pow_le_pow_right (show 0 < 2 by decide) hf.1;
              simp at this; lia, Nat.two_pow_pos _⟩]; rfl)

omit hfl in
theorem nexttoward_permitted {g : Format} (conv : Bits g → Bits f × Flags)
    (hconv : ∀ b, b.isNaN = true → (conv b).1.isNaN = true) (a : Bits f) (b : Bits g) :
    NexttowardPermitted a b (nexttoward P conv a b).1 := by
  refine Or.inr (Or.inr ?_)
  unfold nexttoward
  by_cases hbn : b.isNaN = true
  · rw [ite_eq_left hbn, ite_eq_left hbn]
    simp only
    have hn1 : (a.isNaN || (conv b).1.isNaN) = true := by rw [hconv b hbn]; simp
    obtain ⟨r, hr, hq⟩ := hQ.nan2_some hf a _ hn1
    have hn2 : (a.isNaN || (refConv g f b).1.isNaN) = true := by
      have : (refConv g f b).1.isNaN = true := isNaN_of_isQNaN (refQNaN_isQNaN hf _)
      rw [this]; simp
    obtain ⟨r', hr', hq'⟩ := refNaN_quiet.nan2_some hf a _ hn2
    have hr2 : refPolicy.nan.nan2 a (refConv g f b).1 = some r' := hr'
    rw [hr, hr2]
    exact quietRel_of _ _ (Or.inr ⟨isNaN_of_isQNaN hq', hq⟩)
  · rw [ite_eq_right hbn, ite_eq_right hbn]
    have hb : b.isNaN = false := by simpa using hbn
    by_cases han : a.isNaN = true
    · exact nan1_rel P hQ hf han _ _
    · have ha : a.isNaN = false := by simpa using han
      rw [hN.nan1_none a ha]
      have h2 : refPolicy.nan.nan1 a = none := refNaN_lawful.nan1_none a ha
      rw [h2]
      simp only
      have hnot : ∀ s, decode a = .inf s → cmpAcross a b ≠ (if s then .gt else .lt) :=
        fun s h => cmp_inf s h
      generalize hc : cmpAcross a b = c at hnot
      cases c <;> simp only
      · exact quietRel_self _ (next_of_cmp_isNaN hf ha (Or.inl rfl) hnot)
      · split
        · exact quietRel_self _ (by
            unfold Bits.isNaN
            rw [decode_encode (v := (Value.zero b.sign : Value f))
              ⟨by unfold Format.maxBExp; have := Nat.pow_le_pow_right (show 0 < 2 by decide) hf.1;
                  simp at this; lia, Nat.two_pow_pos _⟩]; rfl)
        · exact quietRel_self _ ha
      · exact quietRel_self _ (next_of_cmp_isNaN hf ha (Or.inr rfl) hnot)
      · exfalso; unfold cmpAcross at hc
        have ha' : (decode a).isNaN = false := ha
        have hb' : (decode b).isNaN = false := hb
        simp only [ha', hb', Bool.or_false, Bool.false_eq_true, ite_false] at hc
        revert hc; (repeat' split) <;> simp

end

/-! ## The integer outputs -/

/-- A negative integral quotient comes from a negative quotient. -/
theorem remQuot_neg {near : Bool} {q : Rat} (h : remQuot near q < 0) : q < 0 := by
  unfold remQuot at h
  by_cases hq : q < 0
  · exact hq
  · exfalso
    rw [ite_eq_right hq] at h
    simp only [hq, ite_false] at h
    have h0 : (0 : Rat) ≤ q := Rat.not_lt.mp hq
    have hf : 0 ≤ q.floor := by
      exact Rat.le_floor_iff.mpr (by simpa using h0)
    revert h; split <;> (try split) <;> (try split) <;> (try split) <;> intro h <;> lia

/-- A positive integral quotient comes from a positive quotient. -/
theorem remQuot_pos {near : Bool} {q : Rat} (h : 0 < remQuot near q) : 0 < q := by
  by_cases hq0 : q = 0
  · subst hq0
    have h0 : remQuot near 0 = 0 := by cases near <;> decide +kernel
    rw [h0] at h; exact absurd h (Int.lt_irrefl 0)
  unfold remQuot at h
  by_cases hq : q < 0
  · exfalso
    rw [ite_eq_left hq] at h
    simp only [hq, ite_true] at h
    have h0 : (0 : Rat) ≤ -q := by have := Rat.neg_lt_neg hq; rw [Rat.neg_zero] at this; exact Rat.le_of_lt this
    have hf : 0 ≤ (-q).floor := by
      exact Rat.le_floor_iff.mpr (by simpa using h0)
    revert h; split <;> (try split) <;> (try split) <;> (try split) <;> intro h <;> lia
  · rcases Rat.le_iff_lt_or_eq.mp (Rat.not_lt.mp hq) with h1 | h1
    · exact h1
    · exact absurd h1.symm hq0

/-- `remquo`'s quotient, for `k = 3`, of finite operands with a nonzero
divisor: the sign of `x / y`, and the magnitude of the integral quotient
modulo `2^3`. -/
theorem remquoQuot_spec {a b : Bits f} (ha : (decode a).isFinite = true) (hb : (decode b).isFinite = true)
    (hz : (decode b).isZero = false) :
    (remquoQuot 3 a b).natAbs % 8 = (remquoN a b).natAbs % 8 ∧
      (remquoQuot 3 a b < 0 → (decode a).rat / (decode b).rat < 0) ∧
      (0 < remquoQuot 3 a b → 0 < (decode a).rat / (decode b).rat) := by
  unfold remquoQuot remquoN
  generalize hx : decode a = x at ha hz ⊢
  generalize hy : decode b = y at hb hz ⊢
  rcases x with ⟨sx, bx, mx⟩ | _ | ⟨_, _⟩ <;> simp [Value.isFinite] at ha
  rcases y with ⟨sy, by_, my⟩ | _ | ⟨_, _⟩ <;> simp [Value.isFinite] at hb
  simp only
  rw [ite_eq_right (by rw [hz]; decide)]
  have h8 : (2 : Nat) ^ 3 = 8 := rfl
  rw [h8]
  have hneg := @remQuot_neg true
    ((Value.finite sx bx mx : Value f).rat / (Value.finite sy by_ my : Value f).rat)
  have hpos := @remQuot_pos true
    ((Value.finite sx bx mx : Value f).rat / (Value.finite sy by_ my : Value f).rat)
  generalize remQuot true _ = n at hneg hpos ⊢
  by_cases h : n < 0
  · rw [ite_eq_left h]
    refine ⟨by rw [Int.natAbs_neg, Int.natAbs_natCast, Nat.mod_mod], fun _ => hneg h, fun h' => ?_⟩
    exfalso; have := Int.natCast_nonneg (n.natAbs % 8); lia
  · rw [ite_eq_right h]
    refine ⟨by rw [Int.natAbs_natCast, Nat.mod_mod], fun h' => ?_, fun h' => hpos (by lia)⟩
    exfalso; have := Int.natCast_nonneg (n.natAbs % 8); lia

/-- `remquo`'s quotient is `0` for an infinite divisor. -/
theorem remquoQuot_inf {k : Nat} {a b : Bits f} (hb : (decode b).isInf = true) :
    remquoQuot k a b = 0 := by
  unfold remquoQuot
  generalize decode b = y at hb ⊢
  rcases y with ⟨_, _, _⟩ | _ | ⟨_, _⟩ <;> simp [Value.isInf] at hb
  split <;> simp_all

theorem remquo_permitted (P : Policy) (hN : P.nan.Lawful) (hQ : P.nan.Quiet)
    (hfl : ∀ g, P.flushOutput g = none) (hf : f.WF) (a b : Bits f) :
    RemquoPermitted a b (remainder P a b).1 (remquoQuot 3 a b) :=
  ⟨remainder_permitted P hN hQ hfl hf a b, fun ha hb hz => remquoQuot_spec ha hb hz,
    fun _ hb => by
      rw [remquoQuot_inf hb]
      exact ⟨rfl, fun h => absurd h (Int.lt_irrefl 0), fun h => absurd h (Int.lt_irrefl 0)⟩⟩

/-- `ilogb` with C11's values of `FP_ILOGB0` and `FP_ILOGBNAN` is permitted. -/
theorem ilogb_permitted (K : ILogbConsts) (h0 : K.ilogb0 = -2 ^ 31 ∨ K.ilogb0 = -(2 ^ 31 - 1))
    (hn : K.ilogbNaN = 2 ^ 31 - 1 ∨ K.ilogbNaN = -2 ^ 31) (a : Bits f) :
    IlogbPermitted a (ilogb K a).1 := by
  unfold IlogbPermitted ilogb
  generalize decode a = x
  rcases x with ⟨_, _, _⟩ | _ | ⟨_, _⟩ <;> simp only
  · split
    · exact h0
    · rfl
  · exact hn


/-- `ilogb`'s result fits a 32-bit `int` when the format's exponents and the
constants do. -/
theorem ilogb_int32 (K : ILogbConsts) (h0 : -2 ^ 31 ≤ K.ilogb0 ∧ K.ilogb0 < 2 ^ 31)
    (hn : -2 ^ 31 ≤ K.ilogbNaN ∧ K.ilogbNaN < 2 ^ 31) (hf : f.WF)
    (hE : f.emax < 2 ^ 31 ∧ -2 ^ 31 ≤ f.emin - f.fracBits) (a : Bits f) :
    (Int32.ofInt (ilogb K a).1).toInt = (ilogb K a).1 := by
  have hv := decode_valid a
  have hp : 1 ≤ f.p := by have := hf.2; unfold Format.p; lia
  unfold ilogb
  revert hv
  generalize decode a = x
  intro hv
  rcases x with ⟨s, be, m⟩ | _ | ⟨_, _⟩ <;> simp only
  · split
    · exact Int32.toInt_ofInt_of_le h0.1 h0.2
    · rename_i hz
      have hs := Libm.sig_pos (Bool.not_eq_true _ ▸ hz)
      have hsl := Libm.sig_lt hp hv
      have hq := Libm.qexp_bounds hf hv
      have hL : Nat.log2 (Value.finite s be m : Value f).sig < f.p :=
        (Nat.log2_lt (Nat.pos_iff_ne_zero.mp hs)).mpr hsl
      unfold logbInt
      rw [Libm.floorLog2_abs _ hs]
      apply Int32.toInt_ofInt_of_le <;> lia
  · decide
  · exact Int32.toInt_ofInt_of_le hn.1 hn.2



/-- The reference subtraction of `x > y` is not a NaN. -/
theorem refSub_gt (hf : f.WF) {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hc : Spec.cmp f a b = .gt) : (refSub f a b).1.isNaN = false := by
  have h0 := refNaN_lawful.nan2_none a b ha hb
  change refPolicy.nan.nan2 a b = none at h0
  unfold refSub Spec.sub Policy.unpack2
  simp only [show refPolicy.flushInput f = none from rfl, h0]
  have hfin : ∀ q s, (refPolicy.finite f .nearestEven q s).1.isNaN = false :=
    fun q s => Policy.finite_isNaN _ hf _ _ _
  have hinf : ∀ s, (Spec.inf f s).isNaN = false := fun s => by
    unfold Bits.isNaN Spec.inf; rw [decode_encode (v := (Value.inf s : Value f)) True.intro]; rfl
  unfold Spec.cmp at hc
  revert hc
  generalize decode a = x
  generalize decode b = y
  intro hc
  rcases x with ⟨s1, _, _⟩ | s1 | ⟨_, _⟩ <;> rcases y with ⟨s2, _, _⟩ | s2 | ⟨_, _⟩ <;>
    simp only [Value.isNaN, Bool.or_true, Bool.true_or, ite_true, reduceCtorEq] at hc ⊢
  · exact hfin _ _
  all_goals first
    | exact hinf _
    | (cases s1 <;> cases s2 <;> simp_all)

/-- A subtraction with the reference's rounding and lawful NaN rules gives
the reference result on `x > y`: the hypothesis of `fdim_permitted`. -/
theorem sub_gt (P : Policy) (hPQ : P.SameRounding refPolicy) (hN : P.nan.Lawful) (hf : f.WF)
    (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false) (hc : Spec.cmp f a b = .gt) :
    (Spec.sub P f .nearestEven a b).1 = (refSub f a b).1 ∧
      (Spec.sub P f .nearestEven a b).1.isNaN = false := by
  have hr := refSub_gt hf ha hb hc
  have h := Spec.sub_bits (P := refPolicy) (Q := P) hPQ.symm refNaN_lawful hN hf a b ha hb hr
  exact ⟨h, h ▸ hr⟩


/-- `ilogb` as a 32-bit `int` is permitted, with C11's values of the macros. -/
theorem ilogb_int32_permitted (K : ILogbConsts) (h0 : K.ilogb0 = -2 ^ 31 ∨ K.ilogb0 = -(2 ^ 31 - 1))
    (hn : K.ilogbNaN = 2 ^ 31 - 1 ∨ K.ilogbNaN = -2 ^ 31) (hf : f.WF)
    (hE : f.emax < 2 ^ 31 ∧ -2 ^ 31 ≤ f.emin - f.fracBits) (a : Bits f) :
    IlogbPermitted a (Int32.ofInt (ilogb K a).1).toInt := by
  rw [ilogb_int32 K (by rcases h0 with h | h <;> rw [h] <;> decide)
    (by rcases hn with h | h <;> rw [h] <;> decide) hf hE]
  exact ilogb_permitted K h0 hn a

end C
end IEEEFloat
