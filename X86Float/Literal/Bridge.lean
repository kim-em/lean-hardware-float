/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Literal.API
public import IEEEFloat.Literal.Bridge
public import IEEEFloat.Literal.ParseCorrect
public import IEEEFloat.Literal.Parse
public import IEEEFloat.Literal.Grammar
public import IEEEFloat.Literal.Shortest
public import IEEEFloat.Literal.HexPrint
public import IEEEFloat.Literal.Digits
public import IEEEFloat.Literal.Value
public import X86Float.Spec.Ops
public import IEEEFloat.Literal.Spec
public import IEEEFloat.Spec.Round
public import IEEEFloat.Theory.RoundInterval
public import IEEEFloat.Spec.Bijection

open IEEEFloat

@[expose] public section

/-!
# The printers through the public C parser

The printers' own round-trip theorems (`readDecimalString_toShortestDecimal`,
`parseHexOutput_toHexString`) and the minimality and closeness theorems
(`toShortestDec_minimal`, `toShortestDec_closest`) are stated with the
printers' output parsers and with `(mantissa, exponent)` pairs.  This file
connects them to the public C parser `F64/F32.ofSignedLiteral?`:

* **Round trips.**  For every finite `b`, both zeros included,
  `F64.ofSignedLiteral?` accepts `toShortestDecimal F64.fmt b.toBits` and
  `toHexString F64.fmt b.toBits` and returns `b`; `F32.ofSignedLiteral?` does the
  same for the `f`-suffixed strings (`suffix := true`).
* **Minimality and closeness over accepted strings.**  For every optionally
  signed decimal string `s` that the public parser reads as `b`,
  `sigDigits s` (the significand's digits without leading or trailing
  zeros) is at least that of the shortest decimal string, and among such
  strings with at most as many significant digits, the shortest decimal
  string is closest to `|b|` (with the tie rule of `toShortestDec_closest`).

The format-generic statements (`IEEEFloat/Literal/Bridge.lean`) are about
`Literal.Bridge.signedLiteral f ty`, which is the public parser for any
format (`F64.ofSignedLiteral?_eq`, `F32.ofSignedLiteral?_eq`).  Everything
goes through the parser's grammar theorem `parseSigned_ok_iff` and the
specification `ofDecimal`/`ofHex`.
-/

namespace X86Float

theorem F64.ofSignedLiteral?_eq (s : String) :
    F64.ofSignedLiteral? s = (Literal.Bridge.signedLiteral F64.fmt .double s).map F64.lift := by
  unfold F64.ofSignedLiteral? Literal.Bridge.signedLiteral
  cases parseSigned s with
  | error e => rfl
  | ok x =>
    obtain ⟨neg, l⟩ := x
    show (if l.type = .double then _ else _) = Except.map _ (if l.type = .double then _ else _)
    by_cases h : l.type = .double
    · simp only [h, ↓reduceIte]; cases neg <;> rfl
    · simp only [h, ↓reduceIte]; rfl

theorem F64.signedLiteral_of_ofSignedLiteral? {s : String} {b : F64} {fl : Flags}
    (hs : F64.ofSignedLiteral? s = .ok (b, fl)) :
    Literal.Bridge.signedLiteral F64.fmt .double s = .ok (b.toBits, fl) := by
  rw [F64.ofSignedLiteral?_eq] at hs
  revert hs
  cases Literal.Bridge.signedLiteral F64.fmt .double s with
  | error e => intro hs; cases hs
  | ok r => intro hs; cases hs; rfl

theorem F32.ofSignedLiteral?_eq (s : String) :
    F32.ofSignedLiteral? s = (Literal.Bridge.signedLiteral F32.fmt .float s).map F32.lift := by
  unfold F32.ofSignedLiteral? Literal.Bridge.signedLiteral
  cases parseSigned s with
  | error e => rfl
  | ok x =>
    obtain ⟨neg, l⟩ := x
    show (if l.type = .float then _ else _) = Except.map _ (if l.type = .float then _ else _)
    by_cases h : l.type = .float
    · simp only [h, ↓reduceIte]; cases neg <;> rfl
    · simp only [h, ↓reduceIte]; rfl

theorem F32.signedLiteral_of_ofSignedLiteral? {s : String} {b : F32} {fl : Flags}
    (hs : F32.ofSignedLiteral? s = .ok (b, fl)) :
    Literal.Bridge.signedLiteral F32.fmt .float s = .ok (b.toBits, fl) := by
  rw [F32.ofSignedLiteral?_eq] at hs
  revert hs
  cases Literal.Bridge.signedLiteral F32.fmt .float s with
  | error e => intro hs; cases hs
  | ok r => intro hs; cases hs; rfl

namespace F64

open IEEEFloat.F64 (lift)

/-- **Shortest decimal, public round trip.** `F64.ofSignedLiteral?` accepts
the shortest decimal string of every finite binary64 `b` (both zeros
included) and returns exactly `b`. -/
theorem ofSignedLiteral?_toShortestDecimal (b : F64) (hfin : b.isFinite = true) :
    ∃ fl, F64.ofSignedLiteral? (Literal.toShortestDecimal fmt b.toBits) = .ok (b, fl) :=
  have h := Literal.Bridge.signedLiteral_toShortestDecimal Format.binary64_wf (f := fmt) b.toBits
    ((Literal.Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) false
  ⟨_, (ofSignedLiteral?_eq _).trans ((congrArg (Except.map lift) h).trans rfl)⟩

/-- **Hex, public round trip.** `F64.ofSignedLiteral?` accepts the hex
string of every finite binary64 `b` (both zeros included) and returns
exactly `b`. -/
theorem ofSignedLiteral?_toHexString (b : F64) (hfin : b.isFinite = true) :
    ∃ fl, F64.ofSignedLiteral? (Literal.toHexString fmt b.toBits) = .ok (b, fl) :=
  have h := Literal.Bridge.signedLiteral_toHexString Format.binary64_wf (f := fmt) b.toBits
    ((Literal.Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) false
  ⟨_, (ofSignedLiteral?_eq _).trans ((congrArg (Except.map lift) h).trans rfl)⟩

end F64

namespace F32

open IEEEFloat.F32 (lift)

/-- **Shortest decimal, public round trip.** `F32.ofSignedLiteral?` accepts
the `f`-suffixed shortest decimal string of every finite binary32 `b` (both
zeros included) and returns exactly `b`. -/
theorem ofSignedLiteral?_toShortestDecimal (b : F32) (hfin : b.isFinite = true) :
    ∃ fl, F32.ofSignedLiteral? (Literal.toShortestDecimal fmt b.toBits (suffix := true)) = .ok (b, fl) :=
  have h := Literal.Bridge.signedLiteral_toShortestDecimal Format.binary32_wf (f := fmt) b.toBits
    ((Literal.Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) true
  ⟨_, (ofSignedLiteral?_eq _).trans ((congrArg (Except.map lift) h).trans rfl)⟩

/-- **Hex, public round trip.** `F32.ofSignedLiteral?` accepts the
`f`-suffixed hex string of every finite binary32 `b` (both zeros included)
and returns exactly `b`. -/
theorem ofSignedLiteral?_toHexString (b : F32) (hfin : b.isFinite = true) :
    ∃ fl, F32.ofSignedLiteral? (Literal.toHexString fmt b.toBits (suffix := true)) = .ok (b, fl) :=
  have h := Literal.Bridge.signedLiteral_toHexString Format.binary32_wf (f := fmt) b.toBits
    ((Literal.Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) true
  ⟨_, (ofSignedLiteral?_eq _).trans ((congrArg (Except.map lift) h).trans rfl)⟩

end F32

namespace F64

open IEEEFloat.F64 (lift)

/-- **Minimality, public parser.**  Every optionally signed decimal string
`s` that `F64.ofSignedLiteral?` reads as the finite `b` has at least as many
significant digits (`Literal.Bridge.sigDigits`) as `b`'s shortest decimal string. -/
theorem sigDigits_toShortestDecimal_le (b : F64) (hfin : b.isFinite = true) {s : String}
    {fl : Flags} (hs : F64.ofSignedLiteral? s = .ok (b, fl)) (hd : (Literal.Bridge.decimalLiteral? s).isSome) :
    Literal.Bridge.sigDigits (Literal.toShortestDecimal fmt b.toBits) ≤ Literal.Bridge.sigDigits s :=
  Literal.Bridge.sigDigits_toShortestDecimal_le Format.binary64_wf (f := fmt) b.toBits
    ((Literal.Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) _ (signedLiteral_of_ofSignedLiteral? hs) hd

/-- **Closeness, public parser, with the tie rule.**  Among optionally
signed decimal strings `s` that `F64.ofSignedLiteral?` reads as the finite
`b` and that have at most as many significant digits, `b`'s shortest
decimal string has the exact magnitude closest to `|b|`; an equally close
`s` of a different value is only possible when the output is an even
multiple of `10^(decExp |b| - k + 1)`, `k` its number of significant
digits. -/
theorem toShortestDecimal_closest (b : F64) (hfin : b.isFinite = true) {s : String}
    {fl : Flags} (hs : F64.ofSignedLiteral? s = .ok (b, fl)) (hd : (Literal.Bridge.decimalLiteral? s).isSome)
    (hk : Literal.Bridge.sigDigits s ≤ Literal.Bridge.sigDigits (Literal.toShortestDecimal fmt b.toBits)) :
    Literal.absDiff (Literal.Bridge.decimalMagnitude (Literal.toShortestDecimal fmt b.toBits))
        (Literal.magnitude (f := fmt) b.toBits) ≤
      Literal.absDiff (Literal.Bridge.decimalMagnitude s) (Literal.magnitude (f := fmt) b.toBits) ∧
    (Literal.absDiff (Literal.Bridge.decimalMagnitude s) (Literal.magnitude (f := fmt) b.toBits) =
        Literal.absDiff (Literal.Bridge.decimalMagnitude (Literal.toShortestDecimal fmt b.toBits))
          (Literal.magnitude (f := fmt) b.toBits) →
      Literal.Bridge.decimalMagnitude s ≠ Literal.Bridge.decimalMagnitude (Literal.toShortestDecimal fmt b.toBits) →
      ∃ c : Nat, c % 2 = 0 ∧ Literal.Bridge.decimalMagnitude (Literal.toShortestDecimal fmt b.toBits) =
        (c : Rat) * 10 ^ (Literal.decExp (Literal.magnitude (f := fmt) b.toBits) -
          Literal.Bridge.sigDigits (Literal.toShortestDecimal fmt b.toBits) + 1)) :=
  Literal.Bridge.toShortestDecimal_closest Format.binary64_wf (f := fmt) b.toBits
    ((Literal.Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) _ (signedLiteral_of_ofSignedLiteral? hs) hd hk

end F64

namespace F32

open IEEEFloat.F32 (lift)

/-- **Minimality, public parser.**  Every optionally signed decimal string
`s` that `F32.ofSignedLiteral?` reads as the finite `b` has at least as many
significant digits (`Literal.Bridge.sigDigits`) as `b`'s shortest decimal string. -/
theorem sigDigits_toShortestDecimal_le (b : F32) (hfin : b.isFinite = true) {s : String}
    {fl : Flags} (hs : F32.ofSignedLiteral? s = .ok (b, fl)) (hd : (Literal.Bridge.decimalLiteral? s).isSome) :
    Literal.Bridge.sigDigits (Literal.toShortestDecimal fmt b.toBits (suffix := true)) ≤ Literal.Bridge.sigDigits s :=
  Literal.Bridge.sigDigits_toShortestDecimal_le Format.binary32_wf (f := fmt) b.toBits
    ((Literal.Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) _ (signedLiteral_of_ofSignedLiteral? hs) hd

/-- **Closeness, public parser, with the tie rule.**  Among optionally
signed decimal strings `s` that `F32.ofSignedLiteral?` reads as the finite
`b` and that have at most as many significant digits, `b`'s shortest
decimal string has the exact magnitude closest to `|b|`; an equally close
`s` of a different value is only possible when the output is an even
multiple of `10^(decExp |b| - k + 1)`, `k` its number of significant
digits. -/
theorem toShortestDecimal_closest (b : F32) (hfin : b.isFinite = true) {s : String}
    {fl : Flags} (hs : F32.ofSignedLiteral? s = .ok (b, fl)) (hd : (Literal.Bridge.decimalLiteral? s).isSome)
    (hk : Literal.Bridge.sigDigits s ≤ Literal.Bridge.sigDigits (Literal.toShortestDecimal fmt b.toBits (suffix := true))) :
    Literal.absDiff (Literal.Bridge.decimalMagnitude (Literal.toShortestDecimal fmt b.toBits (suffix := true)))
        (Literal.magnitude (f := fmt) b.toBits) ≤
      Literal.absDiff (Literal.Bridge.decimalMagnitude s) (Literal.magnitude (f := fmt) b.toBits) ∧
    (Literal.absDiff (Literal.Bridge.decimalMagnitude s) (Literal.magnitude (f := fmt) b.toBits) =
        Literal.absDiff (Literal.Bridge.decimalMagnitude (Literal.toShortestDecimal fmt b.toBits (suffix := true)))
          (Literal.magnitude (f := fmt) b.toBits) →
      Literal.Bridge.decimalMagnitude s ≠ Literal.Bridge.decimalMagnitude (Literal.toShortestDecimal fmt b.toBits (suffix := true)) →
      ∃ c : Nat, c % 2 = 0 ∧ Literal.Bridge.decimalMagnitude (Literal.toShortestDecimal fmt b.toBits (suffix := true)) =
        (c : Rat) * 10 ^ (Literal.decExp (Literal.magnitude (f := fmt) b.toBits) -
          Literal.Bridge.sigDigits (Literal.toShortestDecimal fmt b.toBits (suffix := true)) + 1)) :=
  Literal.Bridge.toShortestDecimal_closest Format.binary32_wf (f := fmt) b.toBits
    ((Literal.Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) _ (signedLiteral_of_ofSignedLiteral? hs) hd hk

end F32

end X86Float

