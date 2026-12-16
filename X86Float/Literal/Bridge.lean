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
public import X86Float.Spec.Round
public import IEEEFloat.Theory.RoundInterval
public import IEEEFloat.Spec.Bijection
public import X86Float.Spec.Value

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

/-! The format-generic bridge (`IEEEFloat/Literal/Bridge.lean`), under its
names here. -/
export IEEEFloat.Literal.Bridge (digitChar_facts numeral_map_digitChar digitSeqOpt_map digitsW_lt' natChars_digitSeq numeral_natChars digitSeq_single signedLiteral toBits_eq signedLiteral_ok_iff round_sign_of_nonneg sign_decode readSigned_sign sfxType suffixOpt_sfx signOpt_ite expPart_decExpChars render_floatingConstant expPart_expChars two_zpow_sub_four_mul hexRender_floatingConstant isFinite_iff parseSigned_toShortestDecimal signedLiteral_toShortestDecimal parseSigned_toHexString signedLiteral_toHexString sigDigitsNat decimalLiteral? sigDigits decimalMagnitude strip10_fst sigDigitsNat_of_mod decimalLiteral?_strip signedLiteral_decimal decimalLiteral?_toShortestDecimal sigDigits_toShortestDecimal decimalMagnitude_toShortestDecimal sigDigits_toShortestDecimal_le toShortestDecimal_closest)

theorem _root_.X86Float.F64.ofSignedLiteral?_eq (s : String) :
    F64.ofSignedLiteral? s = signedLiteral F64.fmt .double s := rfl

theorem _root_.X86Float.F32.ofSignedLiteral?_eq (s : String) :
    F32.ofSignedLiteral? s = signedLiteral F32.fmt .float s := rfl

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

