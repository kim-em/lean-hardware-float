/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.ParseCorrect
public import IEEEFloat.Literal.ConvertCorrect
public import IEEEFloat.Literal.Convert
public import IEEEFloat.Literal.RoundNat
public import IEEEFloat.Literal.RoundNatCorrect
public import IEEEFloat.Theory.RoundBasic
public import IEEEFloat.Literal.Parse
public import IEEEFloat.Literal.Grammar
public import IEEEFloat.Literal.Shortest
public import IEEEFloat.Literal.HexPrint
public import IEEEFloat.Literal.Digits
public import IEEEFloat.Literal.Value
public import IEEEFloat.Literal.Spec
public import IEEEFloat.Theory.RoundInterval
public import IEEEFloat.Spec.Bijection
public import IEEEFloat.Ref.BasicCorrect

open IEEEFloat

@[expose] public section

/-!
# The printers through the C parser, for any format

The format-generic part of the bridge between the printers and the public
C parsers (`X86Float/Literal/Bridge.lean` states it for `F64` and `F32`,
`X86Float/X87/Literal/Print.lean` for the x87 format and
`AArch64Float/F128/Literal/Print.lean` for binary128): the signed parser
`signedLiteral f ty` for any format and C type, its grammar characterisation,
the round trips of the shortest decimal and hex strings, the retyping of a
printed constant by a suffix, and the minimality and closeness of the
shortest decimal string over accepted strings.
-/

namespace IEEEFloat.Literal.Bridge
open IEEEFloat.Literal Grammar RoundInterval

/-! ## Digit characters -/

private theorem digitChar_facts : ∀ d < 16,
    isDigit 16 (digitChar d) = true ∧ digitValue (digitChar d) = d ∧
      (d < 10 → isDigit 10 (digitChar d) = true) := by decide

private theorem numeral_map_digitChar (b : Nat) (ds : List Nat) (hds : ∀ d ∈ ds, d < 16) :
    numeral b (ds.map digitChar) = ofDigits b ds := by
  unfold numeral ofDigits
  rw [List.foldl_map]
  generalize 0 = a
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [(digitChar_facts d (hds d (by simp))).2.1]
    exact ih (fun x hx => hds x (by simp [hx])) _

private theorem digitSeqOpt_map (b : Nat) (hb : b = 10 ∨ b = 16) (ds : List Nat) (hds : ∀ d ∈ ds, d < b) :
    DigitSeqOpt b (ds.map digitChar) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  have := hds d hd
  rcases hb with rfl | rfl
  · exact (digitChar_facts d (by lia)).2.2 this
  · exact (digitChar_facts d this).1

private theorem digitsW_lt' {b : Nat} (hb : b = 10 ∨ b = 16) (w n : Nat) : ∀ d ∈ digitsW b w n, d < b :=
  digitsW_lt (by lia) w n

private theorem natChars_digitSeq (n : Nat) : DigitSeq 10 (natChars 10 n) := by
  refine ⟨?_, digitSeqOpt_map 10 (.inl rfl) _ (digitsW_lt' (.inl rfl) _ _)⟩
  unfold natChars; simpa using digitsW_ne_nil n

private theorem numeral_natChars (n : Nat) : numeral 10 (natChars 10 n) = n := by
  unfold natChars
  rw [numeral_map_digitChar _ _ (fun d hd => by have := digitsW_lt' (.inl rfl) _ _ d hd; lia)]
  exact ofDigits_natChars_aux (by decide) n

private theorem digitSeq_single {d0 : Nat} {rest : List Nat} (h : ∀ x ∈ d0 :: rest, x < 10) :
    DigitSeq 10 [digitChar d0] :=
  ⟨by simp, digitSeqOpt_map 10 (.inl rfl) [d0] (fun x hx => h x (by simp at hx; simp [hx]))⟩

/-! ## The public signed parsers, for any format -/

/-- The public signed parsers (`X86Float.F64.ofSignedLiteral?`,
`X86Float.X87.ofSignedLiteral?`, …) for any format `f` and C type `ty`: an
optionally signed constant of type `ty`, rounded to nearest-even, with the
sign applied afterwards. -/
def signedLiteral (f : Format) (ty : CType) (s : String) : Except ParseError (Bits f × Flags) := do
  let (neg, l) ← parseSigned s
  if l.type = ty then
    let r := l.toBits f .nearestEven
    pure (if neg then Spec.neg f r.1 else r.1, r.2)
  else throw (.wrongType ty l.type)

theorem toBits_eq (f : Format) (rm : RoundingMode) (l : IEEEFloat.CLiteral) :
    l.toBits f rm = roundBits f rm l.value := by
  unfold IEEEFloat.CLiteral.toBits IEEEFloat.CLiteral.value
  cases l.kind <;> rfl

/-- What the public signed parsers accept and return: an optionally signed
constant of the right type, its exact value rounded to nearest-even, with
the sign applied afterwards (`readSigned`). -/
theorem signedLiteral_ok_iff (f : Format) (ty : CType) (s : String) (b : Bits f) (fl : Flags) :
    signedLiteral f ty s = .ok (b, fl) ↔
      ∃ neg l, parseSigned s = .ok (neg, l) ∧ l.type = ty ∧ b = readSigned f neg l.value ∧
        fl = (roundBits f .nearestEven l.value).2 := by
  unfold signedLiteral
  cases hp : parseSigned s with
  | error e => simp [bind, Except.bind]
  | ok p =>
    obtain ⟨neg, l⟩ := p
    simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq]
    by_cases ht : l.type = ty
    · simp only [ht, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, toBits_eq,
        readSigned]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨neg, l, ⟨rfl, rfl⟩, ht, h1.symm, h2.symm⟩
      · rintro ⟨neg', l', ⟨rfl, rfl⟩, _, h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
    · simp only [ht, ite_false, throw, throwThe, MonadExceptOf.throw,
        reduceCtorEq, false_iff]
      rintro ⟨neg', l', ⟨rfl, rfl⟩, h, _⟩; exact ht h

/-! ## Signs -/

private theorem round_sign_of_nonneg (f : Format) {q : Rat} (hq : 0 ≤ q) :
    (round f .nearestEven q).1.sign = false := by
  by_cases h0 : q = 0
  · subst h0; simp [round, roundWith, Value.zero, Value.sign]
  have h2 : decide (q < 0) = false := by simp; exact Rat.not_lt.mpr hq
  unfold round roundWith
  simp only [h0, ite_false, h2, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals first
    | rfl
    | (unfold overflowValue; rfl)

/-- A signed reading carries the sign it was given (also for zeros). -/
private theorem readSigned_sign {f : Format} (hf : f.WF) (neg : Bool) {q : Rat} (hq : 0 ≤ q) :
    (readSigned f neg q).sign = neg := by
  have hr : (roundBits f .nearestEven q).1.sign = false := by
    rw [roundBits_fst, ← Ref.decode_sign, decode_encode (round_ne_valid hf q)]
    exact round_sign_of_nonneg f hq
  unfold readSigned
  cases neg
  · exact hr
  · simp only [ite_true, sign_neg, hr]; rfl

/-! ## Grammar derivations of the printed strings -/

/-- The C type the `f` suffix flag selects. -/
def sfxType (sfx : Bool) : CType := if sfx then .float else .double

private theorem suffixOpt_sfx (sfx : Bool) : SuffixOpt (if sfx then ['f'] else []) (sfxType sfx).toSuffix := by
  cases sfx <;> simp [SuffixOpt, sfxType, CType.toSuffix]

theorem signOpt_ite (neg : Bool) (c : Char) (hc : c = '-') :
    SignOpt (if neg then [c] else []) neg := by
  subst hc; cases neg <;> simp [SignOpt]

private theorem expPart_decExpChars (E : Int) : ExpPart ['e', 'E'] ('e' :: decExpChars E) E := by
  refine ⟨'e', if decide (E < 0) then ['-'] else [], natChars 10 E.natAbs, decide (E < 0), ?_, by simp,
    signOpt_ite _ _ rfl, natChars_digitSeq _, ?_⟩
  · simp [decExpChars]
  · rw [numeral_natChars]; by_cases h : E < 0 <;> simp [h] <;> lia

/-- The rendered decimal, after its sign, is a C11 decimal floating constant
denoting exactly `d.m · 10^d.e`. -/
theorem render_floatingConstant (d : Decimal) (sfx : Bool) :
    ∃ r, d.render sfx = (if d.neg then ['-'] else []) ++ r ∧
      FloatingConstant r .decimal d.m d.e (sfxType sfx).toSuffix := by
  have hds := digitsW_lt' (b := 10) (.inl rfl) (numDigits 10 d.m) d.m
  have hne := digitsW_ne_nil d.m
  have hof := ofDigits_natChars_aux (b := 10) (by decide) d.m
  have hex := expPart_decExpChars (d.e + (((digitsW 10 (numDigits 10 d.m) d.m).length - 1 : Nat) : Int))
  unfold Decimal.render
  simp only
  generalize digitsW 10 (numDigits 10 d.m) d.m = ds at hds hne hof hex
  cases ds with
  | nil => exact absurd rfl hne
  | cons d0 rest =>
    have h16 : ∀ x ∈ d0 :: rest, x < 16 := fun x hx => by have := hds x hx; lia
    have hnum : numeral 10 ((d0 :: rest).map digitChar) = d.m := by
      rw [numeral_map_digitChar _ _ h16, hof]
    refine ⟨_, by simp only [List.append_assoc]; rfl, ?_⟩
    by_cases hrest : rest = []
    · subst hrest
      simp only [List.length_cons, List.length_nil, Nat.sub_self, Int.natCast_zero, Int.add_zero] at hex
      have h := FloatingConstant.decInt (ds := [digitChar d0]) (digitSeq_single hds) hex (suffixOpt_sfx sfx)
      simp only [List.map_cons, List.map_nil] at hnum
      rw [hnum] at h
      simpa using h
    · have hfc : FracConst 10 ([digitChar d0] ++ '.' :: rest.map digitChar) [digitChar d0]
          (rest.map digitChar) :=
        ⟨rfl, digitSeqOpt_map 10 (.inl rfl) [d0] (fun x hx => hds x (by simp at hx; simp [hx])),
          digitSeqOpt_map 10 (.inl rfl) rest (fun x hx => hds x (by simp [hx])), .inl (by simp)⟩
      have h := FloatingConstant.decFrac hfc (.inr hex) (suffixOpt_sfx sfx)
      have hm : numeral 10 ([digitChar d0] ++ rest.map digitChar) = d.m := by simpa using hnum
      rw [hm] at h
      simp only [List.length_cons, List.length_map, Nat.add_sub_cancel] at h
      simpa [hrest, Int.add_sub_cancel] using h

private theorem expPart_expChars (e : Int) : ExpPart ['p', 'P'] ('p' :: expChars e) e := by
  refine ⟨'p', [if e < 0 then '-' else '+'], natChars 10 e.natAbs, decide (e < 0), ?_, by simp, ?_,
    natChars_digitSeq _, ?_⟩
  · simp [expChars]
  · by_cases h : e < 0 <;> simp [h, SignOpt]
  · rw [numeral_natChars]; by_cases h : e < 0 <;> simp [h] <;> lia

private theorem two_zpow_sub_four_mul (e : Int) (n : Nat) :
    (2 : Rat) ^ (e - 4 * (n : Int)) = (2 : Rat) ^ e / ((16 ^ n : Nat) : Rat) := by
  rw [zpow_sub' (by decide), show 4 * (n : Int) = ((4 * n : Nat) : Int) by lia,
    show (2 : Rat) = ((2 : Nat) : Rat) from rfl, zpow_natCast', Nat.pow_mul]

/-- The rendered hex float (with an optional `f`), after its sign, is a C11
hexadecimal floating constant whose exact value is the printed magnitude. -/
theorem hexRender_floatingConstant (h : HexNum) (hl : h.lead < 16) (hd : ∀ d ∈ h.frac, d < 16)
    (sfx : Bool) :
    ∃ r m e, h.render ++ (if sfx then ['f'] else []) = (if h.neg then ['-'] else []) ++ r ∧
      FloatingConstant r .hex m e (sfxType sfx).toSuffix ∧ hexValue m e = h.magnitude := by
  have hpre : (['0', 'x'] = ['0', 'x'] ∨ ['0', 'x'] = ['0', 'X']) := .inl rfl
  have hlead : DigitSeqOpt 16 [digitChar h.lead] :=
    digitSeqOpt_map 16 (.inr rfl) [h.lead] (by simpa using hl)
  have hnl : numeral 16 [digitChar h.lead] = h.lead := by
    have := numeral_map_digitChar 16 [h.lead] (by simpa using hl); simpa [ofDigits] using this
  unfold HexNum.render
  by_cases hf : h.frac = []
  · have hc := FloatingConstant.hexInt hpre ⟨by simp, hlead⟩ (expPart_expChars h.exp) (suffixOpt_sfx sfx)
    rw [hnl] at hc
    refine ⟨_, _, _, ?_, hc, ?_⟩
    · simp [hf]
    · simp [hexValue, HexNum.magnitude, hf, ofDigits, Rat.div_def, Rat.add_zero]
  · have hfc : FracConst 16 ([digitChar h.lead] ++ '.' :: h.frac.map digitChar) [digitChar h.lead]
        (h.frac.map digitChar) := ⟨rfl, hlead, digitSeqOpt_map 16 (.inr rfl) _ hd, .inl (by simp)⟩
    have hc := FloatingConstant.hexFrac hpre hfc (expPart_expChars h.exp) (suffixOpt_sfx sfx)
    refine ⟨_, _, _, ?_, hc, ?_⟩
    · simp [hf]
    · rw [numeral_append, hnl, numeral_map_digitChar _ _ hd]
      simp only [hexValue, HexNum.magnitude, List.length_map]
      rw [two_zpow_sub_four_mul]
      have hP : ((16 ^ h.frac.length : Nat) : Rat) ≠ 0 := by
        have := Nat.pow_pos (n := h.frac.length) (show 0 < 16 by decide)
        intro h0; have := Rat.natCast_inj.mp (h0.trans (by rfl : (0 : Rat) = ((0 : Nat) : Rat))); lia
      simp only [Rat.natCast_add, Rat.natCast_mul]
      generalize ((16 ^ h.frac.length : Nat) : Rat) = P at hP ⊢
      rw [Rat.div_def, Rat.div_def]
      generalize (2 : Rat) ^ h.exp = X
      generalize (h.lead : Rat) = a
      generalize ((ofDigits 16 h.frac : Nat) : Rat) = F
      have hi : P * P⁻¹ = 1 := Rat.mul_inv_cancel P hP
      grind

/-! ## Round trips through the public parser -/

theorem isFinite_iff {f : Format} (b : Bits f) : b.isFinite = true ↔ b.bexp ≠ f.maxBExp := by
  unfold Bits.isFinite; simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
  by_cases h : b.bexp = f.maxBExp
  · simp only [h, ite_true, ne_eq, not_true_eq_false, iff_false]; split <;> simp [Value.isFinite]
  · simp [h, Value.isFinite]

/-- The constant `parseSigned` reads from the shortest decimal string: the
sign, and exactly the printed significand and exponent. -/
theorem parseSigned_toShortestDecimal {f : Format} {b : Bits f} (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) :
    parseSigned (toShortestDecimal f b sfx) =
      .ok ((toShortestDec b).neg, ⟨.decimal, (toShortestDec b).m, (toShortestDec b).e, sfxType sfx⟩) := by
  obtain ⟨r, hr, hc⟩ := render_floatingConstant (toShortestDec b) sfx
  refine (parseSigned_ok_iff _ _ _).2 ⟨_, r, ?_, signOpt_ite _ _ rfl, hc⟩
  rw [toShortestDecimal_of_finite hfin, String.toList_ofList, hr]

/-- **Round trip of the shortest decimal through the public parser**, for any
format: every finite `b`, including both zeros and subnormals. -/
theorem signedLiteral_toShortestDecimal {f : Format} (hf : f.WF) (b : Bits f)
    (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) :
    signedLiteral f (sfxType sfx) (toShortestDecimal f b sfx) =
      .ok (b, (roundBits f .nearestEven (decimalValue (toShortestDec b).m (toShortestDec b).e)).2) :=
  (signedLiteral_ok_iff _ _ _ _ _).2 ⟨_, _, parseSigned_toShortestDecimal hfin sfx, rfl,
    (readSigned_toShortestDec hf b hfin).symm, rfl⟩

/-- The constant `parseSigned` reads from a finite hex string: `b`'s sign,
and a hexadecimal constant whose exact value is `|b|`'s printed magnitude. -/
theorem parseSigned_toHexString {f : Format} (b : Bits f) (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) :
    ∃ l, parseSigned (toHexString f b sfx) = .ok (b.sign, l) ∧ l.kind = .hex ∧
      l.type = sfxType sfx ∧ l.value = (toHexNum b).magnitude := by
  obtain ⟨r, m, e, hr, hc, hv⟩ :=
    hexRender_floatingConstant (toHexNum b) (toHexNum_lead_lt b) (toHexNum_frac_lt b) sfx
  refine ⟨⟨.hex, m, e, sfxType sfx⟩, (parseSigned_ok_iff _ _ _).2 ⟨_, r, ?_, signOpt_ite _ _ rfl, hc⟩,
    rfl, rfl, hv⟩
  have hs : hexSuffixChars b sfx = if sfx then ['f'] else [] := by
    unfold hexSuffixChars; cases sfx <;> simp [hfin]
  unfold toHexString toHexChars
  simp only [hfin, ↓reduceIte]
  rw [String.toList_ofList, hs, hr]; rfl

/-- **Round trip of the hex string through the public parser**, for any
format: every finite `b`, including both zeros and subnormals. -/
theorem signedLiteral_toHexString {f : Format} (hf : f.WF) (b : Bits f)
    (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) :
    signedLiteral f (sfxType sfx) (toHexString f b sfx) =
      .ok (b, (roundBits f .nearestEven (toHexNum b).magnitude).2) := by
  obtain ⟨l, hp, _, ht, hv⟩ := parseSigned_toHexString b hfin sfx
  refine (signedLiteral_ok_iff _ _ _ _ _).2 ⟨_, l, hp, ht, ?_, by rw [hv]⟩
  rw [hv]; exact (readSigned_toHexNum hf b hfin).symm


/-! ## Retyping by a suffix -/

/-- A constant with no suffix, given the suffix `c`, is a constant of the
type `c` names, with the same kind and value. -/
theorem floatingConstant_retype {r : List Char} {k : Kind} {m : Nat} {e : Int}
    (h : FloatingConstant r k m e .none) {c : Char} {sfx : Suffix} (hc : SuffixOpt [c] sfx) :
    FloatingConstant (r ++ [c]) k m e sfx := by
  have nil : ∀ {sf : List Char}, SuffixOpt sf .none → sf = [] := by
    intro sf hs
    match sf with
    | [] => rfl
    | [_] => simp [SuffixOpt] at hs
    | _ :: _ :: _ => simp [SuffixOpt] at hs
  cases h with
  | decFrac h1 h2 h3 =>
    rw [nil h3, List.append_nil]; exact FloatingConstant.decFrac h1 h2 hc
  | decInt h1 h2 h3 =>
    rw [nil h3, List.append_nil]; exact FloatingConstant.decInt h1 h2 hc
  | hexFrac h0 h1 h2 h3 =>
    rw [nil h3, List.append_nil]; exact FloatingConstant.hexFrac h0 h1 h2 hc
  | hexInt h0 h1 h2 h3 =>
    rw [nil h3, List.append_nil]; exact FloatingConstant.hexInt h0 h1 h2 hc

theorem suffixOpt_L : SuffixOpt ['L'] CType.longDouble.toSuffix := by
  simp [SuffixOpt, CType.toSuffix]

/-! ## Significant digits of strings -/

/-- The number of significant digits of a significand `m`: its decimal
digits without leading or trailing zeros.  `0` counts as one digit. -/
def sigDigitsNat (m : Nat) : Nat := numDigits 10 (strip10 m m 0).1

/-- The optionally signed *decimal* floating constant that `s` spells, as
`parseSigned` reads it (sign and literal); `none` if `parseSigned` rejects
`s` or `s` is hexadecimal.  The suffix may be any of C's. -/
def decimalLiteral? (s : String) : Option (Bool × IEEEFloat.CLiteral) :=
  match parseSigned s with
  | .ok (neg, l) => if l.kind = .decimal then some (neg, l) else none
  | .error _ => none

/-- The number of significant digits of a string `s` that is an optionally
signed decimal floating constant (`decimalLiteral?`): the digits of its
significand — integer and fraction parts together, not the exponent — with
leading and trailing zeros removed, and at least one.  For example
`"0.0120e5"` and `"-12."` have 2, `"100e-3"` has 1, and `"0.0"` has 1.
Any other string has `0`. -/
def sigDigits (s : String) : Nat :=
  match decimalLiteral? s with
  | some (_, l) => sigDigitsNat l.mant
  | none => 0

/-- The exact magnitude (value without the sign) of an optionally signed
decimal floating constant `s`; `0` for any other string. -/
def decimalMagnitude (s : String) : Rat :=
  match decimalLiteral? s with
  | some (_, l) => l.value
  | none => 0

private theorem strip10_fst (fuel c : Nat) (n n' : Int) : (strip10 fuel c n).1 = (strip10 fuel c n').1 := by
  induction fuel generalizing c n n' with
  | zero => rfl
  | succ fuel ih =>
    unfold strip10; split
    · exact ih _ _ _
    · rfl

theorem sigDigitsNat_of_mod {m : Nat} (hm : m = 0 ∨ m % 10 ≠ 0) : sigDigitsNat m = numDigits 10 m := by
  unfold sigDigitsNat
  rcases hm with rfl | hm
  · rfl
  · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by lia⟩
    conv => lhs; rw [hk]
    unfold strip10
    simp only [show ¬(k + 1 ≠ 0 ∧ (k + 1) % 10 = 0) by lia, ↓reduceIte]
    rw [← hk]

/-- A decimal constant has a significand without trailing zeros of
`sigDigits` digits denoting the same value. -/
private theorem decimalLiteral?_strip {s : String} {neg : Bool} {l : IEEEFloat.CLiteral}
    (h : decimalLiteral? s = some (neg, l)) :
    parseSigned s = .ok (neg, l) ∧ ∃ m e, sigDigits s = numDigits 10 m ∧
      decimalMagnitude s = decimalValue m e ∧ l.value = decimalValue m e := by
  unfold decimalLiteral? at h
  split at h
  · rename_i neg' l' hp
    split at h
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hval : l'.value = decimalValue l'.mant l'.exp := by
        unfold IEEEFloat.CLiteral.value; rw [hk]; rfl
      obtain ⟨s1, -, -⟩ := strip10_spec l'.mant l'.mant l'.exp (Nat.le_refl _)
      refine ⟨hp, (strip10 l'.mant l'.mant l'.exp).1, (strip10 l'.mant l'.mant l'.exp).2, ?_, ?_, ?_⟩
      · unfold sigDigits decimalLiteral?; simp only [hp, hk, ite_true]
        unfold sigDigitsNat; rw [strip10_fst _ _ 0 l'.exp]
      · unfold decimalMagnitude decimalLiteral?; simp only [hp, hk, ite_true]
        rw [hval]; exact s1.symm
      · rw [hval]; exact s1.symm
    · simp at h
  · simp at h

/-- A decimal string accepted by a public signed parser with result `b`
carries `b`'s sign, and its exact magnitude, written with a significand of
`sigDigits s` digits, reads back as `b`. -/
theorem signedLiteral_decimal {f : Format} (hf : f.WF) {ty : CType} {s : String} {b : Bits f}
    {fl : Flags} (hs : signedLiteral f ty s = .ok (b, fl)) (hd : (decimalLiteral? s).isSome) :
    ∃ m e, sigDigits s = numDigits 10 m ∧ decimalMagnitude s = decimalValue m e ∧
      readSigned f b.sign (decimalValue m e) = b := by
  obtain ⟨⟨neg, l⟩, hdl⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨hp, m, e, h1, h2, h3⟩ := decimalLiteral?_strip hdl
  obtain ⟨neg', l', hp', _, hb, _⟩ := (signedLiteral_ok_iff _ _ _ _ _).1 hs
  rw [hp] at hp'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hp'
  obtain ⟨rfl, rfl⟩ := hp'
  rw [h3] at hb
  have hsg : b.sign = neg := by rw [hb]; exact readSigned_sign hf neg (decimalValue_nonneg m e)
  exact ⟨m, e, h1, h2, by rw [hsg]; exact hb.symm⟩

theorem decimalLiteral?_toShortestDecimal {f : Format} {b : Bits f} (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) :
    decimalLiteral? (toShortestDecimal f b sfx) =
      some ((toShortestDec b).neg, ⟨.decimal, (toShortestDec b).m, (toShortestDec b).e, sfxType sfx⟩) := by
  unfold decimalLiteral?; rw [parseSigned_toShortestDecimal hfin]; rfl

/-- The shortest decimal string has `numDigits 10 (toShortestDec b).m`
significant digits (its significand has no trailing zeros). -/
theorem sigDigits_toShortestDecimal {f : Format} {b : Bits f} (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) :
    sigDigits (toShortestDecimal f b sfx) = numDigits 10 (toShortestDec b).m := by
  unfold sigDigits; rw [decimalLiteral?_toShortestDecimal hfin]
  simp only
  apply sigDigitsNat_of_mod
  by_cases h : (toShortestDec b).m = 0
  · exact .inl h
  · exact .inr ((toShortestDec_m b).2 h)

theorem decimalMagnitude_toShortestDecimal {f : Format} {b : Bits f} (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) :
    decimalMagnitude (toShortestDecimal f b sfx) = (toShortestDec b).magnitude := by
  unfold decimalMagnitude; rw [decimalLiteral?_toShortestDecimal hfin]; rfl

/-- **Minimality, on strings accepted by the public parser.**  Every
optionally signed decimal string that the public signed parser (any format
`f`, either C type) reads as the finite `b` has at least as many
significant digits as the shortest decimal string of `b`. -/
theorem sigDigits_toShortestDecimal_le {f : Format} (hf : f.WF) (b : Bits f)
    (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) {ty : CType} {s : String} {fl : Flags}
    (hs : signedLiteral f ty s = .ok (b, fl)) (hd : (decimalLiteral? s).isSome) :
    sigDigits (toShortestDecimal f b sfx) ≤ sigDigits s := by
  obtain ⟨m, e, h1, -, h3⟩ := signedLiteral_decimal hf hs hd
  rw [sigDigits_toShortestDecimal hfin, h1]
  exact toShortestDec_minimal hf b hfin m e h3

/-- **Closeness, on strings accepted by the public parser, with the tie
rule.**  Among optionally signed decimal strings that the public signed
parser reads as the finite `b` and that have at most as many significant
digits, the shortest decimal string's exact magnitude is closest to `|b|`
(`magnitude b`); if another one is equally close (with a different value),
the output is an even multiple of `10^(decExp |b| - k + 1)`, `k` its number
of significant digits. -/
theorem toShortestDecimal_closest {f : Format} (hf : f.WF) (b : Bits f)
    (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) {ty : CType} {s : String} {fl : Flags}
    (hs : signedLiteral f ty s = .ok (b, fl)) (hd : (decimalLiteral? s).isSome)
    (hk : sigDigits s ≤ sigDigits (toShortestDecimal f b sfx)) :
    absDiff (decimalMagnitude (toShortestDecimal f b sfx)) (magnitude b) ≤
        absDiff (decimalMagnitude s) (magnitude b) ∧
      (absDiff (decimalMagnitude s) (magnitude b) =
          absDiff (decimalMagnitude (toShortestDecimal f b sfx)) (magnitude b) →
        decimalMagnitude s ≠ decimalMagnitude (toShortestDecimal f b sfx) →
        ∃ c : Nat, c % 2 = 0 ∧ decimalMagnitude (toShortestDecimal f b sfx) =
          (c : Rat) * 10 ^ (decExp (magnitude b) - sigDigits (toShortestDecimal f b sfx) + 1)) := by
  obtain ⟨m, e, h1, h2, h3⟩ := signedLiteral_decimal hf hs hd
  rw [sigDigits_toShortestDecimal hfin, h1] at hk
  rw [sigDigits_toShortestDecimal hfin, decimalMagnitude_toShortestDecimal hfin, h2]
  exact toShortestDec_closest hf b hfin m e hk h3

end IEEEFloat.Literal.Bridge
