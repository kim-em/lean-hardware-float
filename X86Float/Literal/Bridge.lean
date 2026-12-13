/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Literal.API
public import X86Float.Literal.ParseCorrect
public import X86Float.Literal.Shortest

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Literal.HexNum.magnitude.eq_1
  have := @IEEEFloat.Literal.decExpChars.eq_1
  have := @IEEEFloat.Literal.hexValue.eq_1
  have := @IEEEFloat.Literal.readSigned.eq_1
  trivial
namespace X86Float.Literal.HexNum
export IEEEFloat.Literal.HexNum (magnitude.eq_1)
end X86Float.Literal.HexNum
namespace X86Float.Literal
export IEEEFloat.Literal (decExpChars.eq_1 hexValue.eq_1 readSigned.eq_1)
end X86Float.Literal
-- END GENERATED ALIASES

/-!
# The printers through the public C parser

The printers' own round-trip theorems (`readDecimalString_toShortestDecimal`,
`parseHexOutput_toHexString`) and the minimality and closeness theorems
(`toShortestDec_minimal`, `toShortestDec_closest`) are stated with the
printers' output parsers and with `(mantissa, exponent)` pairs.  This file
connects them to the public C parser `F64/F32.ofSignedLiteral?`:

* **Round trips.**  For every finite `b`, both zeros included,
  `F64.ofSignedLiteral?` accepts `toShortestDecimal F64.fmt b` and
  `toHexString F64.fmt b` and returns `b`; `F32.ofSignedLiteral?` does the
  same for the `f`-suffixed strings (`suffix := true`).
* **Minimality and closeness over accepted strings.**  For every optionally
  signed decimal string `s` that the public parser reads as `b`,
  `sigDigits s` (the significand's digits without leading or trailing
  zeros) is at least that of the shortest decimal string, and among such
  strings with at most as many significant digits, the shortest decimal
  string is closest to `|b|` (with the tie rule of `toShortestDec_closest`).

The format-generic statements are about `signedLiteral f ty`, which is the
public parser for any format (`F64.ofSignedLiteral?_eq`,
`F32.ofSignedLiteral?_eq`).  Everything goes through the parser's grammar
theorem `parseSigned_ok_iff` and the specification `ofDecimal`/`ofHex`.
-/

namespace X86Float
namespace Literal

open Grammar RoundInterval

/-! ## Digit characters -/

theorem digitChar_facts : ∀ d < 16,
    isDigit 16 (digitChar d) = true ∧ digitValue (digitChar d) = d ∧
      (d < 10 → isDigit 10 (digitChar d) = true) := by decide

theorem numeral_map_digitChar (b : Nat) (ds : List Nat) (hds : ∀ d ∈ ds, d < 16) :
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

theorem digitSeqOpt_map (b : Nat) (hb : b = 10 ∨ b = 16) (ds : List Nat) (hds : ∀ d ∈ ds, d < b) :
    DigitSeqOpt b (ds.map digitChar) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  have := hds d hd
  rcases hb with rfl | rfl
  · exact (digitChar_facts d (by omega)).2.2 this
  · exact (digitChar_facts d this).1

theorem digitsW_lt' {b : Nat} (hb : b = 10 ∨ b = 16) (w n : Nat) : ∀ d ∈ digitsW b w n, d < b :=
  digitsW_lt (by omega) w n

theorem natChars_digitSeq (n : Nat) : DigitSeq 10 (natChars 10 n) := by
  refine ⟨?_, digitSeqOpt_map 10 (.inl rfl) _ (digitsW_lt' (.inl rfl) _ _)⟩
  unfold natChars; simpa using digitsW_ne_nil n

theorem numeral_natChars (n : Nat) : numeral 10 (natChars 10 n) = n := by
  unfold natChars
  rw [numeral_map_digitChar _ _ (fun d hd => by have := digitsW_lt' (.inl rfl) _ _ d hd; omega)]
  exact ofDigits_natChars_aux (by decide) n

theorem digitSeq_single {d0 : Nat} {rest : List Nat} (h : ∀ x ∈ d0 :: rest, x < 10) :
    DigitSeq 10 [digitChar d0] :=
  ⟨by simp, digitSeqOpt_map 10 (.inl rfl) [d0] (fun x hx => h x (by simp at hx; simp [hx]))⟩

/-! ## The public signed parsers, for any format -/

/-- The public signed parsers `F64.ofSignedLiteral?` / `F32.ofSignedLiteral?`,
for any format `f` and C type `ty`. -/
def signedLiteral (f : Format) (ty : CType) (s : String) : Except ParseError (Bits f × Flags) := do
  let (neg, l) ← parseSigned s
  if l.type = ty then
    let r := l.toBits f .nearestEven
    pure (if neg then Spec.neg f r.1 else r.1, r.2)
  else throw (.wrongType ty l.type)

theorem _root_.X86Float.F64.ofSignedLiteral?_eq (s : String) :
    F64.ofSignedLiteral? s = signedLiteral F64.fmt .double s := rfl

theorem _root_.X86Float.F32.ofSignedLiteral?_eq (s : String) :
    F32.ofSignedLiteral? s = signedLiteral F32.fmt .float s := rfl

theorem toBits_eq (f : Format) (rm : RoundingMode) (l : X86Float.Literal) :
    l.toBits f rm = roundBits f rm l.value := by
  unfold X86Float.Literal.toBits X86Float.Literal.value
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

theorem round_sign_of_nonneg (f : Format) {q : Rat} (hq : 0 ≤ q) :
    (round f .nearestEven q).1.sign = false := by
  by_cases h0 : q = 0
  · subst h0; simp [round, Value.zero, Value.sign]
  have h2 : decide (q < 0) = false := by simp; exact Rat.not_lt.mpr hq
  unfold round
  simp only [h0, ite_false, h2, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals first
    | rfl
    | (unfold overflowValue; rfl)

theorem sign_decode {f : Format} (b : Bits f) : (decode b).sign = b.sign := by
  unfold decode; repeat' split
  all_goals rfl

/-- A signed reading carries the sign it was given (also for zeros). -/
theorem readSigned_sign {f : Format} (hf : f.WF) (neg : Bool) {q : Rat} (hq : 0 ≤ q) :
    (readSigned f neg q).sign = neg := by
  have hr : (roundBits f .nearestEven q).1.sign = false := by
    rw [roundBits_fst, ← sign_decode, decode_encode (round_ne_valid hf q)]
    exact round_sign_of_nonneg f hq
  unfold readSigned
  cases neg
  · exact hr
  · simp only [ite_true, sign_neg, hr]; rfl

/-! ## Grammar derivations of the printed strings -/

/-- The C type the `f` suffix flag selects. -/
def sfxType (sfx : Bool) : CType := if sfx then .float else .double

theorem suffixOpt_sfx (sfx : Bool) : SuffixOpt (if sfx then ['f'] else []) (sfxType sfx).toSuffix := by
  cases sfx <;> simp [SuffixOpt, sfxType, CType.toSuffix]

theorem signOpt_ite (neg : Bool) (c : Char) (hc : c = '-') :
    SignOpt (if neg then [c] else []) neg := by
  subst hc; cases neg <;> simp [SignOpt]

theorem expPart_decExpChars (E : Int) : ExpPart ['e', 'E'] ('e' :: decExpChars E) E := by
  refine ⟨'e', if decide (E < 0) then ['-'] else [], natChars 10 E.natAbs, decide (E < 0), ?_, by simp,
    signOpt_ite _ _ rfl, natChars_digitSeq _, ?_⟩
  · simp [decExpChars]
  · rw [numeral_natChars]; by_cases h : E < 0 <;> simp [h] <;> omega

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
    have h16 : ∀ x ∈ d0 :: rest, x < 16 := fun x hx => by have := hds x hx; omega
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

theorem expPart_expChars (e : Int) : ExpPart ['p', 'P'] ('p' :: expChars e) e := by
  refine ⟨'p', [if e < 0 then '-' else '+'], natChars 10 e.natAbs, decide (e < 0), ?_, by simp, ?_,
    natChars_digitSeq _, ?_⟩
  · simp [expChars]
  · by_cases h : e < 0 <;> simp [h, SignOpt]
  · rw [numeral_natChars]; by_cases h : e < 0 <;> simp [h] <;> omega

theorem two_zpow_sub_four_mul (e : Int) (n : Nat) :
    (2 : Rat) ^ (e - 4 * (n : Int)) = (2 : Rat) ^ e / ((16 ^ n : Nat) : Rat) := by
  rw [zpow_sub' (by decide), show 4 * (n : Int) = ((4 * n : Nat) : Int) by omega,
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
        intro h0; have := Rat.natCast_inj.mp (h0.trans (by rfl : (0 : Rat) = ((0 : Nat) : Rat))); omega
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
  unfold Bits.isFinite decode
  by_cases h : b.bexp = f.maxBExp
  · simp only [h, ite_true, ne_eq, not_true_eq_false, iff_false]; split <;> simp [Value.isFinite]
  · simp [h, Value.isFinite]

/-- The constant `parseSigned` reads from the shortest decimal string: the
sign, and exactly the printed significand and exponent. -/
theorem parseSigned_toShortestDecimal {f : Format} (b : Bits f) (sfx : Bool) :
    parseSigned (toShortestDecimal f b sfx) =
      .ok ((toShortestDec b).neg, ⟨.decimal, (toShortestDec b).m, (toShortestDec b).e, sfxType sfx⟩) := by
  obtain ⟨r, hr, hc⟩ := render_floatingConstant (toShortestDec b) sfx
  refine (parseSigned_ok_iff _ _ _).2 ⟨_, r, ?_, signOpt_ite _ _ rfl, hc⟩
  unfold toShortestDecimal; rw [String.toList_ofList, hr]

/-- **Round trip of the shortest decimal through the public parser**, for any
format: every finite `b`, including both zeros and subnormals. -/
theorem signedLiteral_toShortestDecimal {f : Format} (hf : f.WF) (b : Bits f)
    (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) :
    signedLiteral f (sfxType sfx) (toShortestDecimal f b sfx) =
      .ok (b, (roundBits f .nearestEven (decimalValue (toShortestDec b).m (toShortestDec b).e)).2) :=
  (signedLiteral_ok_iff _ _ _ _ _).2 ⟨_, _, parseSigned_toShortestDecimal b sfx, rfl,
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

end Literal

namespace F64

/-- **Shortest decimal, public round trip.** `F64.ofSignedLiteral?` accepts
the shortest decimal string of every finite binary64 `b` (both zeros
included) and returns exactly `b`. -/
theorem ofSignedLiteral?_toShortestDecimal (b : BitVec 64) (hfin : F64.isFinite b = true) :
    ∃ fl, F64.ofSignedLiteral? (Literal.toShortestDecimal fmt b) = .ok (b, fl) :=
  ⟨_, Literal.signedLiteral_toShortestDecimal Format.binary64_wf (f := fmt) b
    ((Literal.isFinite_iff (f := fmt) b).1 hfin) false⟩

/-- **Hex, public round trip.** `F64.ofSignedLiteral?` accepts the hex
string of every finite binary64 `b` (both zeros included) and returns
exactly `b`. -/
theorem ofSignedLiteral?_toHexString (b : BitVec 64) (hfin : F64.isFinite b = true) :
    ∃ fl, F64.ofSignedLiteral? (Literal.toHexString fmt b) = .ok (b, fl) :=
  ⟨_, Literal.signedLiteral_toHexString Format.binary64_wf (f := fmt) b
    ((Literal.isFinite_iff (f := fmt) b).1 hfin) false⟩

end F64

namespace F32

/-- **Shortest decimal, public round trip.** `F32.ofSignedLiteral?` accepts
the `f`-suffixed shortest decimal string of every finite binary32 `b` (both
zeros included) and returns exactly `b`. -/
theorem ofSignedLiteral?_toShortestDecimal (b : BitVec 32) (hfin : F32.isFinite b = true) :
    ∃ fl, F32.ofSignedLiteral? (Literal.toShortestDecimal fmt b (suffix := true)) = .ok (b, fl) :=
  ⟨_, Literal.signedLiteral_toShortestDecimal Format.binary32_wf (f := fmt) b
    ((Literal.isFinite_iff (f := fmt) b).1 hfin) true⟩

/-- **Hex, public round trip.** `F32.ofSignedLiteral?` accepts the
`f`-suffixed hex string of every finite binary32 `b` (both zeros included)
and returns exactly `b`. -/
theorem ofSignedLiteral?_toHexString (b : BitVec 32) (hfin : F32.isFinite b = true) :
    ∃ fl, F32.ofSignedLiteral? (Literal.toHexString fmt b (suffix := true)) = .ok (b, fl) :=
  ⟨_, Literal.signedLiteral_toHexString Format.binary32_wf (f := fmt) b
    ((Literal.isFinite_iff (f := fmt) b).1 hfin) true⟩

end F32

namespace Literal

/-! ## Significant digits of strings -/

/-- The number of significant digits of a significand `m`: its decimal
digits without leading or trailing zeros.  `0` counts as one digit. -/
def sigDigitsNat (m : Nat) : Nat := numDigits 10 (strip10 m m 0).1

/-- The optionally signed *decimal* floating constant that `s` spells, as
`parseSigned` reads it (sign and literal); `none` if `parseSigned` rejects
`s` or `s` is hexadecimal.  The suffix may be none or `f`/`F`. -/
def decimalLiteral? (s : String) : Option (Bool × X86Float.Literal) :=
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

theorem strip10_fst (fuel c : Nat) (n n' : Int) : (strip10 fuel c n).1 = (strip10 fuel c n').1 := by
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
  · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    conv => lhs; rw [hk]
    unfold strip10
    simp only [show ¬(k + 1 ≠ 0 ∧ (k + 1) % 10 = 0) by omega, ↓reduceIte]
    rw [← hk]

/-- A decimal constant has a significand without trailing zeros of
`sigDigits` digits denoting the same value. -/
theorem decimalLiteral?_strip {s : String} {neg : Bool} {l : X86Float.Literal}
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
        unfold X86Float.Literal.value; rw [hk]; rfl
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

theorem decimalLiteral?_toShortestDecimal {f : Format} (b : Bits f) (sfx : Bool) :
    decimalLiteral? (toShortestDecimal f b sfx) =
      some ((toShortestDec b).neg, ⟨.decimal, (toShortestDec b).m, (toShortestDec b).e, sfxType sfx⟩) := by
  unfold decimalLiteral?; rw [parseSigned_toShortestDecimal]; rfl

/-- The shortest decimal string has `numDigits 10 (toShortestDec b).m`
significant digits (its significand has no trailing zeros). -/
theorem sigDigits_toShortestDecimal {f : Format} (hf : f.WF) (b : Bits f) (sfx : Bool) :
    sigDigits (toShortestDecimal f b sfx) = numDigits 10 (toShortestDec b).m := by
  unfold sigDigits; rw [decimalLiteral?_toShortestDecimal]
  simp only
  apply sigDigitsNat_of_mod
  by_cases h : (toShortestDec b).m = 0
  · exact .inl h
  · exact .inr ((toShortestDec_m hf b).2 h)

theorem decimalMagnitude_toShortestDecimal {f : Format} (b : Bits f) (sfx : Bool) :
    decimalMagnitude (toShortestDecimal f b sfx) = (toShortestDec b).magnitude := by
  unfold decimalMagnitude; rw [decimalLiteral?_toShortestDecimal]; rfl

/-- **Minimality, on strings accepted by the public parser.**  Every
optionally signed decimal string that the public signed parser (any format
`f`, either C type) reads as the finite `b` has at least as many
significant digits as the shortest decimal string of `b`. -/
theorem sigDigits_toShortestDecimal_le {f : Format} (hf : f.WF) (b : Bits f)
    (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) {ty : CType} {s : String} {fl : Flags}
    (hs : signedLiteral f ty s = .ok (b, fl)) (hd : (decimalLiteral? s).isSome) :
    sigDigits (toShortestDecimal f b sfx) ≤ sigDigits s := by
  obtain ⟨m, e, h1, -, h3⟩ := signedLiteral_decimal hf hs hd
  rw [sigDigits_toShortestDecimal hf, h1]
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
  rw [sigDigits_toShortestDecimal hf, h1] at hk
  rw [sigDigits_toShortestDecimal hf, decimalMagnitude_toShortestDecimal, h2]
  exact toShortestDec_closest hf b hfin m e hk h3

end Literal

namespace F64

/-- **Minimality, public parser.**  Every optionally signed decimal string
`s` that `F64.ofSignedLiteral?` reads as the finite `b` has at least as many
significant digits (`Literal.sigDigits`) as `b`'s shortest decimal string. -/
theorem sigDigits_toShortestDecimal_le (b : BitVec 64) (hfin : F64.isFinite b = true) {s : String}
    {fl : Flags} (hs : F64.ofSignedLiteral? s = .ok (b, fl)) (hd : (Literal.decimalLiteral? s).isSome) :
    Literal.sigDigits (Literal.toShortestDecimal fmt b) ≤ Literal.sigDigits s :=
  Literal.sigDigits_toShortestDecimal_le Format.binary64_wf (f := fmt) b
    ((Literal.isFinite_iff (f := fmt) b).1 hfin) _ hs hd

/-- **Closeness, public parser, with the tie rule.**  Among optionally
signed decimal strings `s` that `F64.ofSignedLiteral?` reads as the finite
`b` and that have at most as many significant digits, `b`'s shortest
decimal string has the exact magnitude closest to `|b|`; an equally close
`s` of a different value is only possible when the output is an even
multiple of `10^(decExp |b| - k + 1)`, `k` its number of significant
digits. -/
theorem toShortestDecimal_closest (b : BitVec 64) (hfin : F64.isFinite b = true) {s : String}
    {fl : Flags} (hs : F64.ofSignedLiteral? s = .ok (b, fl)) (hd : (Literal.decimalLiteral? s).isSome)
    (hk : Literal.sigDigits s ≤ Literal.sigDigits (Literal.toShortestDecimal fmt b)) :
    Literal.absDiff (Literal.decimalMagnitude (Literal.toShortestDecimal fmt b))
        (Literal.magnitude (f := fmt) b) ≤
      Literal.absDiff (Literal.decimalMagnitude s) (Literal.magnitude (f := fmt) b) ∧
    (Literal.absDiff (Literal.decimalMagnitude s) (Literal.magnitude (f := fmt) b) =
        Literal.absDiff (Literal.decimalMagnitude (Literal.toShortestDecimal fmt b))
          (Literal.magnitude (f := fmt) b) →
      Literal.decimalMagnitude s ≠ Literal.decimalMagnitude (Literal.toShortestDecimal fmt b) →
      ∃ c : Nat, c % 2 = 0 ∧ Literal.decimalMagnitude (Literal.toShortestDecimal fmt b) =
        (c : Rat) * 10 ^ (Literal.decExp (Literal.magnitude (f := fmt) b) -
          Literal.sigDigits (Literal.toShortestDecimal fmt b) + 1)) :=
  Literal.toShortestDecimal_closest Format.binary64_wf (f := fmt) b
    ((Literal.isFinite_iff (f := fmt) b).1 hfin) _ hs hd hk

end F64

namespace F32

/-- **Minimality, public parser.**  Every optionally signed decimal string
`s` that `F32.ofSignedLiteral?` reads as the finite `b` has at least as many
significant digits (`Literal.sigDigits`) as `b`'s shortest decimal string. -/
theorem sigDigits_toShortestDecimal_le (b : BitVec 32) (hfin : F32.isFinite b = true) {s : String}
    {fl : Flags} (hs : F32.ofSignedLiteral? s = .ok (b, fl)) (hd : (Literal.decimalLiteral? s).isSome) :
    Literal.sigDigits (Literal.toShortestDecimal fmt b (suffix := true)) ≤ Literal.sigDigits s :=
  Literal.sigDigits_toShortestDecimal_le Format.binary32_wf (f := fmt) b
    ((Literal.isFinite_iff (f := fmt) b).1 hfin) _ hs hd

/-- **Closeness, public parser, with the tie rule.**  Among optionally
signed decimal strings `s` that `F32.ofSignedLiteral?` reads as the finite
`b` and that have at most as many significant digits, `b`'s shortest
decimal string has the exact magnitude closest to `|b|`; an equally close
`s` of a different value is only possible when the output is an even
multiple of `10^(decExp |b| - k + 1)`, `k` its number of significant
digits. -/
theorem toShortestDecimal_closest (b : BitVec 32) (hfin : F32.isFinite b = true) {s : String}
    {fl : Flags} (hs : F32.ofSignedLiteral? s = .ok (b, fl)) (hd : (Literal.decimalLiteral? s).isSome)
    (hk : Literal.sigDigits s ≤ Literal.sigDigits (Literal.toShortestDecimal fmt b (suffix := true))) :
    Literal.absDiff (Literal.decimalMagnitude (Literal.toShortestDecimal fmt b (suffix := true)))
        (Literal.magnitude (f := fmt) b) ≤
      Literal.absDiff (Literal.decimalMagnitude s) (Literal.magnitude (f := fmt) b) ∧
    (Literal.absDiff (Literal.decimalMagnitude s) (Literal.magnitude (f := fmt) b) =
        Literal.absDiff (Literal.decimalMagnitude (Literal.toShortestDecimal fmt b (suffix := true)))
          (Literal.magnitude (f := fmt) b) →
      Literal.decimalMagnitude s ≠ Literal.decimalMagnitude (Literal.toShortestDecimal fmt b (suffix := true)) →
      ∃ c : Nat, c % 2 = 0 ∧ Literal.decimalMagnitude (Literal.toShortestDecimal fmt b (suffix := true)) =
        (c : Rat) * 10 ^ (Literal.decExp (Literal.magnitude (f := fmt) b) -
          Literal.sigDigits (Literal.toShortestDecimal fmt b (suffix := true)) + 1)) :=
  Literal.toShortestDecimal_closest Format.binary32_wf (f := fmt) b
    ((Literal.isFinite_iff (f := fmt) b).1 hfin) _ hs hd hk

end F32

end X86Float

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Literal
export X86Float.Literal (decimalLiteral? decimalLiteral?_strip decimalLiteral?_toShortestDecimal decimalMagnitude decimalMagnitude_toShortestDecimal digitChar_facts digitSeqOpt_map digitSeq_single)
export X86Float.Literal (digitsW_lt' expPart_decExpChars expPart_expChars hexRender_floatingConstant isFinite_iff natChars_digitSeq numeral_map_digitChar numeral_natChars)
export X86Float.Literal (parseSigned_toHexString parseSigned_toShortestDecimal readSigned_sign render_floatingConstant round_sign_of_nonneg sfxType sigDigits sigDigitsNat)
export X86Float.Literal (sigDigitsNat_of_mod sigDigits_toShortestDecimal sigDigits_toShortestDecimal_le signOpt_ite sign_decode signedLiteral signedLiteral_decimal signedLiteral_ok_iff)
export X86Float.Literal (signedLiteral_toHexString signedLiteral_toShortestDecimal strip10_fst suffixOpt_sfx toBits_eq toShortestDecimal_closest two_zpow_sub_four_mul)
end IEEEFloat.Literal
-- END GENERATED METHOD ALIASES
