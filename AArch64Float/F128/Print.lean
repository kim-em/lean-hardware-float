/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Literal
public import IEEEFloat.Literal.Bridge
public import IEEEFloat.Literal.ShortestFast

open IEEEFloat

@[expose] public section

/-!
# binary128 `long double` printing

Hex and shortest decimal printing of binary128 encodings, as instances of
the generic printers at `Format.binary128` (`IEEEFloat/Literal/HexPrint.lean`,
`IEEEFloat/Literal/Shortest.lean`).

* `toHexString x` is the generic `toHexString Format.binary128 x`:
  `[-]0x1.HHHp±D` (28 fraction digits at most), `[-]0x0.HHHp-16382`,
  `[-]0x0p+0`, `[-]inf`, `[-]qnan:0xP`, `[-]snan:0xP`.
* `toShortestDecimal x` is the generic shortest decimal of a finite `x`.
  An infinity or NaN prints as in `toHexString` (`inf`, `qnan:0xP`,
  `snan:0xP`, with the sign), which preserves the bits.
* `suffix := true` appends C's `L` to finite outputs, so that the string is
  a `long double` constant.  Infinities and NaNs are never suffixed.

Theorems:

* `parseHexOutput_toHexString`: the generic hex output parser recovers
  every encoding exactly, NaNs with their payloads included; the same for
  the shortest decimal printer on infinities and NaNs
  (`parseHexOutput_toShortestDecimal_of_not_finite`).
* Through the public parser `F128.ofSignedLiteral?`, on the `L`-suffixed
  strings: every finite encoding, both zeros included, is read back exactly
  (`ofSignedLiteral?_toShortestDecimal`, `ofSignedLiteral?_toHexString`).
  Without the suffix the strings are the generic printers' outputs
  (`toShortestDecimal_false`, `toHexString_false`), so the generic theorems
  apply to them.
* Minimality and closeness among decimal strings accepted by
  `F128.ofSignedLiteral?` (`sigDigits_toShortestDecimal_le`,
  `toShortestDecimal_closest`), counted by `Literal.Bridge.sigDigits`.

The compiled shortest printer runs the search on natural numbers
(`shortestCoreFast`, `toShortestDecimal_eq_impl`).
-/

namespace AArch64Float
namespace F128
open IEEEFloat.Literal Grammar RoundInterval

/-! The printers and theorems are stated on `Bits Format.binary128`, which
is `T` (`BitVec 128`) by definition; arguments of type `T` are accepted
as they are. -/

/-! ## The printers -/

/-- The `L` suffix of a finite output, when `suffix` is set. -/
def lSuffixChars (b : Bits fmt) (suffix : Bool) : List Char :=
  if suffix ∧ Bits.bexp (f := fmt) b ≠ fmt.maxBExp then ['L'] else []

/-- The hex printer, as characters. -/
def toHexChars (x : Bits fmt) (suffix : Bool) : List Char :=
  Literal.toHexChars (f := fmt) x ++ lSuffixChars x suffix

/-- **Exact hex printing of a binary128 encoding**: the generic
`toHexString Format.binary128`, `[-]0x1.HHHp±D` (28 fraction digits at
most), `[-]0x0.HHHp-16382`, `[-]0x0p+0`, `[-]inf`, `[-]qnan:0xP`,
`[-]snan:0xP`.  `suffix` appends `L` to finite outputs. -/
def toHexString (x : Bits fmt) (suffix : Bool := false) : String :=
  String.ofList (toHexChars x suffix)

/-- The shortest decimal printer, as characters: the generic shortest
decimal of a finite `x`, then `L` when `suffix` is set; the hex printer's
form of an infinity or NaN. -/
def toDecChars (x : Bits fmt) (suffix : Bool) : List Char :=
  if Bits.bexp (f := fmt) x = fmt.maxBExp then Literal.toHexChars (f := fmt) x
  else (toShortestDec (f := fmt) x).render false ++ if suffix then ['L'] else []

/-- **Shortest decimal printing of a binary128 encoding**: the generic
`toShortestDecimal Format.binary128` of a finite `x`, followed by `L` when
`suffix` is set.  An infinity or NaN prints as in `toHexString`
(`[-]inf`, `[-]qnan:0xP`, `[-]snan:0xP`), never suffixed. -/
def toShortestDecimal (x : Bits fmt) (suffix : Bool := false) : String :=
  String.ofList (toDecChars x suffix)

/-- `toDecChars` with the search on natural numbers. -/
def toDecCharsFast (x : Bits fmt) (suffix : Bool) : List Char :=
  if Bits.bexp (f := fmt) x = fmt.maxBExp then Literal.toHexChars (f := fmt) x
  else
    let r := shortestCoreFast (f := fmt) x
    (⟨Bits.sign (f := fmt) x, r.1, r.2⟩ : Decimal).render false ++ if suffix then ['L'] else []

/-- `toShortestDecimal` with the search on natural numbers. -/
def toShortestDecimalImpl (x : Bits fmt) (suffix : Bool := false) : String :=
  String.ofList (toDecCharsFast x suffix)

theorem toDecCharsFast_eq (x : Bits fmt) (suffix : Bool) : toDecCharsFast x suffix = toDecChars x suffix := by
  unfold toDecCharsFast toDecChars toShortestDec
  rw [shortestCoreFast_eq]

/-- Compiled callers of the character printer run the search on natural
numbers too. -/
@[csimp] theorem toDecChars_eq_fast : @toDecChars = @toDecCharsFast := by
  funext x suffix; exact (toDecCharsFast_eq x suffix).symm

@[csimp] theorem toShortestDecimal_eq_impl : @toShortestDecimal = @toShortestDecimalImpl := by
  funext x suffix
  unfold toShortestDecimal toShortestDecimalImpl
  rw [toDecCharsFast_eq]

/-! ## The generic printers -/

/-- Without the suffix, the hex printer is the generic one. -/
theorem toHexString_false (x : Bits fmt) : toHexString x = Literal.toHexString fmt x := by
  unfold toHexString Literal.toHexString toHexChars
  rw [hexSuffixChars_false]
  simp [lSuffixChars]

/-- Without the suffix, the shortest decimal printer of a finite encoding
is the generic one. -/
theorem toShortestDecimal_false {x : Bits fmt} (hfin : Bits.bexp (f := fmt) x ≠ fmt.maxBExp) :
    toShortestDecimal x = Literal.toShortestDecimal fmt x := by
  unfold toShortestDecimal Literal.toShortestDecimal toDecChars
  simp [hfin]

/-- An infinity or NaN: the shortest decimal printer prints the hex form,
whatever `suffix` is. -/
theorem toShortestDecimal_of_not_finite {x : Bits fmt} (h : Bits.bexp (f := fmt) x = fmt.maxBExp)
    (suffix : Bool) : toShortestDecimal x suffix = toHexString x := by
  unfold toShortestDecimal toHexString toDecChars toHexChars lSuffixChars
  simp [h]

/-! ## Hex round trip through the output parser -/

/-- Read back the output of `toHexString` (without the suffix): the generic
`parseHexOutput Format.binary128`. -/
def parseHexOutput (s : String) : Option (Bits fmt) := Literal.parseHexOutput fmt s

/-- **Hex round trip**: the exact bits of every encoding (finite, infinite,
or NaN with any payload). -/
theorem parseHexOutput_toHexString (x : Bits fmt) : parseHexOutput (toHexString x) = some x := by
  rw [toHexString_false]; exact Literal.parseHexOutput_toHexString Format.binary128_wf x

/-- **Round trip of the shortest decimal printer, infinities and NaNs**:
the output parser reads the exact bits back. -/
theorem parseHexOutput_toShortestDecimal_of_not_finite {x : Bits fmt}
    (h : Bits.bexp (f := fmt) x = fmt.maxBExp) (suffix : Bool) :
    parseHexOutput (toShortestDecimal x suffix) = some x := by
  rw [toShortestDecimal_of_not_finite h]; exact parseHexOutput_toHexString x

/-! ## Round trips through the public parser -/

/-- `F128.ofSignedLiteral?` returns the bits of the generic signed parser
`signedLiteral` (it differs only in the underflow flag, detected before
rounding). -/
theorem ofSignedLiteral?_ok_iff (s : String) (b : Bits fmt) :
    (∃ fl, ofSignedLiteral? s = .ok (b, fl)) ↔
      ∃ fl, IEEEFloat.Literal.Bridge.signedLiteral fmt .longDouble s = .ok (b, fl) := by
  unfold ofSignedLiteral? IEEEFloat.Literal.Bridge.signedLiteral
  cases parseSigned s with
  | error e => simp [bind, Except.bind]
  | ok p =>
    obtain ⟨neg, l⟩ := p
    by_cases ht : l.type = .longDouble
    · simp only [bind, Except.bind, ht, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        roundBitsWith_eq, IEEEFloat.Literal.Bridge.toBits_eq]
      constructor
      · rintro ⟨_, h⟩; exact ⟨_, (Prod.mk.inj h).1, rfl⟩
      · rintro ⟨_, h, _⟩; subst h; exact ⟨_, rfl⟩
    · simp [bind, Except.bind, ht, throw, throwThe, MonadExceptOf.throw]

theorem parseSigned_render (b : Bits fmt) :
    parseSigned (String.ofList ((toShortestDec (f := fmt) b).render false ++ ['L'])) =
      .ok ((toShortestDec (f := fmt) b).neg,
        ⟨.decimal, (toShortestDec (f := fmt) b).m, (toShortestDec (f := fmt) b).e, .longDouble⟩) := by
  obtain ⟨r, hr, hc⟩ := IEEEFloat.Literal.Bridge.render_floatingConstant (toShortestDec (f := fmt) b) false
  refine (parseSigned_ok_iff _ _ _).2 ⟨_, r ++ ['L'], ?_, IEEEFloat.Literal.Bridge.signOpt_ite _ _ rfl,
    IEEEFloat.Literal.Bridge.floatingConstant_retype hc IEEEFloat.Literal.Bridge.suffixOpt_L⟩
  rw [String.toList_ofList, hr]; simp

theorem toShortestDecimal_true {x : Bits fmt} (hfin : Bits.bexp (f := fmt) x ≠ fmt.maxBExp) :
    toShortestDecimal x true = String.ofList ((toShortestDec (f := fmt) x).render false ++ ['L']) := by
  unfold toShortestDecimal toDecChars; simp [hfin]

/-- **Shortest decimal, public round trip.**  `F128.ofSignedLiteral?` reads
the `L`-suffixed shortest decimal string of every finite encoding (both
zeros included) as exactly that encoding. -/
theorem ofSignedLiteral?_toShortestDecimal {x : Bits fmt} (hfin : Bits.bexp (f := fmt) x ≠ fmt.maxBExp) :
    ∃ fl, ofSignedLiteral? (toShortestDecimal x true) = .ok (x, fl) := by
  rw [toShortestDecimal_true hfin, ofSignedLiteral?_ok_iff]
  exact ⟨_, (IEEEFloat.Literal.Bridge.signedLiteral_ok_iff _ _ _ _ _).2
    ⟨_, _, parseSigned_render x, rfl, (readSigned_toShortestDec Format.binary128_wf x hfin).symm, rfl⟩⟩

/-- **Hex, public round trip.**  `F128.ofSignedLiteral?` reads the
`L`-suffixed hex string of every finite encoding (both zeros included) as
exactly that encoding. -/
theorem ofSignedLiteral?_toHexString {x : Bits fmt} (hfin : Bits.bexp (f := fmt) x ≠ fmt.maxBExp) :
    ∃ fl, ofSignedLiteral? (toHexString x true) = .ok (x, fl) := by
  obtain ⟨r, m, e, hr, hc, hv⟩ :=
    IEEEFloat.Literal.Bridge.hexRender_floatingConstant (toHexNum (f := fmt) x) (toHexNum_lead_lt x)
      (toHexNum_frac_lt x) false
  have hp : parseSigned (toHexString x true) =
      .ok (Bits.sign (f := fmt) x, ⟨.hex, m, e, .longDouble⟩) := by
    refine (parseSigned_ok_iff _ _ _).2 ⟨_, r ++ ['L'], ?_, IEEEFloat.Literal.Bridge.signOpt_ite _ _ rfl,
      IEEEFloat.Literal.Bridge.floatingConstant_retype hc IEEEFloat.Literal.Bridge.suffixOpt_L⟩
    unfold toHexString toHexChars
    rw [String.toList_ofList]
    unfold Literal.toHexChars lSuffixChars
    simp only [hfin, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
    have hn : (toHexNum (f := fmt) x).neg = Bits.sign (f := fmt) x := rfl
    have hr' : (toHexNum (f := fmt) x).render = (if Bits.sign (f := fmt) x then ['-'] else []) ++ r := by
      rw [← hn]; simpa using hr
    rw [hr', List.append_assoc]
  rw [ofSignedLiteral?_ok_iff]
  refine ⟨_, (IEEEFloat.Literal.Bridge.signedLiteral_ok_iff _ _ _ _ _).2 ⟨_, _, hp, rfl, ?_, rfl⟩⟩
  rw [show (⟨.hex, m, e, .longDouble⟩ : IEEEFloat.CLiteral).value = (toHexNum (f := fmt) x).magnitude
    from hv]
  exact (readSigned_toHexNum Format.binary128_wf x hfin).symm

/-! ## Minimality and closeness -/

theorem decimalLiteral?_toShortestDecimal {x : Bits fmt} (hfin : Bits.bexp (f := fmt) x ≠ fmt.maxBExp) :
    IEEEFloat.Literal.Bridge.decimalLiteral? (toShortestDecimal x true) =
      some ((toShortestDec (f := fmt) x).neg,
        ⟨.decimal, (toShortestDec (f := fmt) x).m, (toShortestDec (f := fmt) x).e, .longDouble⟩) := by
  unfold IEEEFloat.Literal.Bridge.decimalLiteral?
  rw [toShortestDecimal_true hfin, parseSigned_render]; rfl

/-- The shortest decimal string has the significant digits of its
significand. -/
theorem sigDigits_toShortestDecimal {x : Bits fmt} (hfin : Bits.bexp (f := fmt) x ≠ fmt.maxBExp) :
    IEEEFloat.Literal.Bridge.sigDigits (toShortestDecimal x true) =
      numDigits 10 (toShortestDec (f := fmt) x).m := by
  unfold IEEEFloat.Literal.Bridge.sigDigits; rw [decimalLiteral?_toShortestDecimal hfin]
  simp only
  apply IEEEFloat.Literal.Bridge.sigDigitsNat_of_mod
  by_cases h : (toShortestDec (f := fmt) x).m = 0
  · exact .inl h
  · exact .inr ((toShortestDec_m Format.binary128_wf _).2 h)

theorem decimalMagnitude_toShortestDecimal {x : Bits fmt} (hfin : Bits.bexp (f := fmt) x ≠ fmt.maxBExp) :
    IEEEFloat.Literal.Bridge.decimalMagnitude (toShortestDecimal x true) =
      (toShortestDec (f := fmt) x).magnitude := by
  unfold IEEEFloat.Literal.Bridge.decimalMagnitude; rw [decimalLiteral?_toShortestDecimal hfin]; rfl

/-- **Minimality, public parser.**  For every finite encoding `x`, every
optionally signed decimal string that `F128.ofSignedLiteral?` reads as `x`
has at least as many significant digits (`Literal.Bridge.sigDigits`) as the
shortest decimal string. -/
theorem sigDigits_toShortestDecimal_le {x : Bits fmt} (hfin : Bits.bexp (f := fmt) x ≠ fmt.maxBExp)
    {s : String} {fl : Flags} (hs : ofSignedLiteral? s = .ok (x, fl))
    (hd : (IEEEFloat.Literal.Bridge.decimalLiteral? s).isSome) :
    IEEEFloat.Literal.Bridge.sigDigits (toShortestDecimal x true) ≤ IEEEFloat.Literal.Bridge.sigDigits s := by
  obtain ⟨fl', hs'⟩ := (ofSignedLiteral?_ok_iff s x).1 ⟨fl, hs⟩
  obtain ⟨m, e, h1, -, h3⟩ := IEEEFloat.Literal.Bridge.signedLiteral_decimal Format.binary128_wf hs' hd
  rw [sigDigits_toShortestDecimal hfin, h1]
  exact toShortestDec_minimal Format.binary128_wf x hfin m e h3

/-- **Closeness, public parser, with the tie rule.**  Among optionally
signed decimal strings that `F128.ofSignedLiteral?` reads as `x` and that
have at most as many significant digits, the shortest decimal string has
the exact magnitude closest to `|x|` (`magnitude x`); an equally close
string of a different value is only possible when the output is an even
multiple of `10^(decExp |x| - k + 1)`, `k` its number of significant
digits. -/
theorem toShortestDecimal_closest {x : Bits fmt} (hfin : Bits.bexp (f := fmt) x ≠ fmt.maxBExp)
    {s : String} {fl : Flags} (hs : ofSignedLiteral? s = .ok (x, fl))
    (hd : (IEEEFloat.Literal.Bridge.decimalLiteral? s).isSome)
    (hk : IEEEFloat.Literal.Bridge.sigDigits s ≤ IEEEFloat.Literal.Bridge.sigDigits (toShortestDecimal x true)) :
    absDiff (IEEEFloat.Literal.Bridge.decimalMagnitude (toShortestDecimal x true)) (magnitude (f := fmt) x) ≤
        absDiff (IEEEFloat.Literal.Bridge.decimalMagnitude s) (magnitude (f := fmt) x) ∧
      (absDiff (IEEEFloat.Literal.Bridge.decimalMagnitude s) (magnitude (f := fmt) x) =
          absDiff (IEEEFloat.Literal.Bridge.decimalMagnitude (toShortestDecimal x true)) (magnitude (f := fmt) x) →
        IEEEFloat.Literal.Bridge.decimalMagnitude s ≠ IEEEFloat.Literal.Bridge.decimalMagnitude (toShortestDecimal x true) →
        ∃ c : Nat, c % 2 = 0 ∧ IEEEFloat.Literal.Bridge.decimalMagnitude (toShortestDecimal x true) =
          (c : Rat) * 10 ^ (decExp (magnitude (f := fmt) x) -
            IEEEFloat.Literal.Bridge.sigDigits (toShortestDecimal x true) + 1)) := by
  obtain ⟨fl', hs'⟩ := (ofSignedLiteral?_ok_iff s x).1 ⟨fl, hs⟩
  obtain ⟨m, e, h1, h2, h3⟩ := IEEEFloat.Literal.Bridge.signedLiteral_decimal Format.binary128_wf hs' hd
  rw [sigDigits_toShortestDecimal hfin, h1] at hk
  rw [sigDigits_toShortestDecimal hfin, decimalMagnitude_toShortestDecimal hfin, h2]
  exact toShortestDec_closest Format.binary128_wf x hfin m e hk h3

end F128
end AArch64Float
