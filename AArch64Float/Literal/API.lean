/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.API.Basic
public import IEEEFloat.Literal.Clinger
public import IEEEFloat.Literal.Bridge

open IEEEFloat

public section

/-!
# C floating constants on AArch64: `double` and `float`

* `F64.ofCLiteral? s` reads a C11 floating constant with no suffix (a
  `double`), `F32.ofCLiteral? s` one with an `f`/`F` suffix (a `float`),
  each rounded once from its exact value to its own format; a constant of
  another type gives `ParseError.wrongType`.  An `f`-suffixed constant is
  never rounded through binary64.
* The `With?` forms take the rounding mode; the default is round to nearest
  even (the C translation-time default).
* `F64.ofSignedLiteral?` / `F32.ofSignedLiteral?` also accept a leading
  sign, and negate the rounded result (C's unary minus).

The rounding is `roundBitsWith (aarch64Policy .default).tininess`: tininess
is detected before rounding, as by the A64 arithmetic.  The result is rounded
(an inexact constant such as `1.1f` raises the inexact flag), and its bits
and every flag but underflow are those of the x86 parser at the same width,
`X86Float.F64.ofCLiteral?` or `X86Float.F32.ofCLiteral?` (`roundBitsWith_eq`).
Underflow can differ only for an inexact result that rounds up to the
smallest normal magnitude from just below.  Translation-time conversion
reads no FPCR: there is no flushing and no default NaN.

Both widths share one parser and one bounded implementation, at the format
and the C type of the width.  Compiled code parses with `parseCFloatDs` (the
significand kept as digits) and converts with
`IEEEFloat.LitConv.DLit.toBitsBeforeFast` (`IEEEFloat/Literal/Clinger.lean`):
the Clinger fast path where it applies, the bounded exact conversion
otherwise, with the underflow flag recomputed before rounding (through the
`@[csimp]` lemmas below).

The round-trip, minimality and closeness theorems of the printers through
these parsers are those of `X86Float/Literal/Bridge.lean`, from the generic
ones of `IEEEFloat/Literal/Bridge.lean`.
-/

namespace AArch64Float

/-! ## The parsers at any format -/

/-- Parse a constant of C type `ty` and round it to `f` in mode `rm`, with
tininess before rounding. -/
private def litSpec (f : Format) (ty : CType) (rm : RoundingMode) (s : String) :
    Except ParseError (Bits f × Flags) := do
  let l ← parseCFloat s
  if l.type = ty then pure (roundBitsWith (aarch64Policy .default).tininess f rm l.value)
  else throw (.wrongType ty l.type)

/-- `litSpec` with bounded work and the Clinger fast path. -/
private def litImpl (f : Format) (ty : CType) (rm : RoundingMode) (s : String) :
    Except ParseError (Bits f × Flags) := do
  let l ← parseCFloatDs s
  if l.type = ty then pure (IEEEFloat.LitConv.DLit.toBitsBeforeFast f rm l)
  else throw (.wrongType ty l.type)

private theorem litSpec_eq_impl (f : Format) (ty : CType) (rm : RoundingMode) (s : String) :
    litSpec f ty rm s = litImpl f ty rm s := by
  unfold litSpec litImpl
  rw [parseCFloat_eq_ds]
  cases parseCFloatDs s with
  | error e => rfl
  | ok l =>
    simp only [IEEEFloat.LitConv.DLit.toBitsBeforeFast_eq, IEEEFloat.LitConv.DLit.toBitsBefore_eq]
    rfl

/-- An optionally signed constant of C type `ty`, rounded to `f` to nearest
even; a `-` negates the rounded result. -/
private def signedSpec (f : Format) (ty : CType) (s : String) : Except ParseError (Bits f × Flags) := do
  let (neg, l) ← parseSigned s
  if l.type = ty then
    let r := roundBitsWith (aarch64Policy .default).tininess f .nearestEven l.value
    pure (if neg then IEEEFloat.Spec.neg f r.1 else r.1, r.2)
  else throw (.wrongType ty l.type)

/-- `signedSpec` with bounded work and the Clinger fast path. -/
private def signedImpl (f : Format) (ty : CType) (s : String) : Except ParseError (Bits f × Flags) := do
  let (neg, l) ← parseSignedDs s
  if l.type = ty then
    let r := IEEEFloat.LitConv.DLit.toBitsBeforeFast f .nearestEven l
    pure (if neg then IEEEFloat.Spec.neg f r.1 else r.1, r.2)
  else throw (.wrongType ty l.type)

private theorem signedSpec_eq_impl (f : Format) (ty : CType) (s : String) :
    signedSpec f ty s = signedImpl f ty s := by
  unfold signedSpec signedImpl
  rw [parseSigned_eq_ds]
  cases parseSignedDs s with
  | error e => rfl
  | ok x =>
    obtain ⟨neg, l⟩ := x
    simp only [IEEEFloat.LitConv.DLit.toBitsBeforeFast_eq, IEEEFloat.LitConv.DLit.toBitsBefore_eq]
    rfl

namespace F64

open IEEEFloat.F64 (lift)

/-- Parse a `double` constant (no suffix) and round it in mode `rm`. -/
def ofCLiteralWith? (rm : RoundingMode) (s : String) : Except ParseError (F64 × Flags) :=
  (litSpec fmt .double rm s).map lift

/-- `ofCLiteralWith?` with bounded work and the Clinger fast path. -/
def ofCLiteralWithImpl? (rm : RoundingMode) (s : String) : Except ParseError (F64 × Flags) :=
  (litImpl fmt .double rm s).map lift

@[csimp] theorem ofCLiteralWith?_eq_impl : @ofCLiteralWith? = @ofCLiteralWithImpl? := by
  funext rm s; exact congrArg (Except.map lift) (litSpec_eq_impl fmt .double rm s)

@[inherit_doc ofCLiteralWith?]
def ofCLiteral? (s : String) : Except ParseError (F64 × Flags) := ofCLiteralWith? .nearestEven s

/-- An optionally signed `double` constant; a `-` negates the rounded result. -/
def ofSignedLiteral? (s : String) : Except ParseError (F64 × Flags) :=
  (signedSpec fmt .double s).map lift

/-- `ofSignedLiteral?` with bounded work and the Clinger fast path. -/
def ofSignedLiteralImpl? (s : String) : Except ParseError (F64 × Flags) :=
  (signedImpl fmt .double s).map lift

@[csimp] theorem ofSignedLiteral?_eq_impl : @ofSignedLiteral? = @ofSignedLiteralImpl? := by
  funext s; exact congrArg (Except.map lift) (signedSpec_eq_impl fmt .double s)

end F64

namespace F32

open IEEEFloat.F32 (lift)

/-- Parse a `float` constant (`f`/`F` suffix) and round its exact value
directly to binary32 in mode `rm`. -/
def ofCLiteralWith? (rm : RoundingMode) (s : String) : Except ParseError (F32 × Flags) :=
  (litSpec fmt .float rm s).map lift

/-- `ofCLiteralWith?` with bounded work and the Clinger fast path. -/
def ofCLiteralWithImpl? (rm : RoundingMode) (s : String) : Except ParseError (F32 × Flags) :=
  (litImpl fmt .float rm s).map lift

@[csimp] theorem ofCLiteralWith?_eq_impl : @ofCLiteralWith? = @ofCLiteralWithImpl? := by
  funext rm s; exact congrArg (Except.map lift) (litSpec_eq_impl fmt .float rm s)

@[inherit_doc ofCLiteralWith?]
def ofCLiteral? (s : String) : Except ParseError (F32 × Flags) := ofCLiteralWith? .nearestEven s

/-- An optionally signed `float` constant; a `-` negates the rounded result. -/
def ofSignedLiteral? (s : String) : Except ParseError (F32 × Flags) :=
  (signedSpec fmt .float s).map lift

/-- `ofSignedLiteral?` with bounded work and the Clinger fast path. -/
def ofSignedLiteralImpl? (s : String) : Except ParseError (F32 × Flags) :=
  (signedImpl fmt .float s).map lift

@[csimp] theorem ofSignedLiteral?_eq_impl : @ofSignedLiteral? = @ofSignedLiteralImpl? := by
  funext s; exact congrArg (Except.map lift) (signedSpec_eq_impl fmt .float s)

end F32

/-! ## The printers through the parsers -/

open IEEEFloat.Literal

/-- An A64 signed parser returns the bits of the generic signed parser
`signedLiteral` (it differs only in the underflow flag, detected before
rounding). -/
private theorem ok_iff_signedLiteral (f : Format) (ty : CType) (s : String) (b : Bits f) :
    (∃ fl, signedSpec f ty s = .ok (b, fl)) ↔ ∃ fl, Bridge.signedLiteral f ty s = .ok (b, fl) := by
  unfold signedSpec Bridge.signedLiteral
  cases parseSigned s with
  | error e => simp [bind, Except.bind]
  | ok p =>
    obtain ⟨neg, l⟩ := p
    by_cases ht : l.type = ty
    · simp only [bind, Except.bind, ht, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        roundBitsWith_eq, Bridge.toBits_eq]
      constructor
      · rintro ⟨_, h, _⟩; exact ⟨_, h, rfl⟩
      · rintro ⟨_, h, _⟩; exact ⟨_, h, rfl⟩
    · simp [bind, Except.bind, ht, throw, throwThe, MonadExceptOf.throw]

namespace F64

open IEEEFloat.F64 (lift)

theorem ofSignedLiteral?_ok_iff (s : String) (b : F64) :
    (∃ fl, ofSignedLiteral? s = .ok (b, fl)) ↔
      ∃ fl, Bridge.signedLiteral fmt .double s = .ok (b.toBits, fl) := by
  have h : ∀ fl, ofSignedLiteral? s = .ok (b, fl) ↔ signedSpec fmt .double s = .ok (b.toBits, fl) := by
    intro fl
    unfold ofSignedLiteral?
    cases signedSpec fmt .double s with
    | error e => simp [Except.map]
    | ok r =>
      obtain ⟨x, y⟩ := r
      simp only [Except.map, Except.ok.injEq, lift, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  simp only [h]
  exact ok_iff_signedLiteral fmt .double s b.toBits

/-- **Shortest decimal, public round trip.** `F64.ofSignedLiteral?` accepts
the shortest decimal string of every finite binary64 `b` (both zeros
included) and returns exactly `b`. -/
theorem ofSignedLiteral?_toShortestDecimal (b : F64) (hfin : b.isFinite = true) :
    ∃ fl, ofSignedLiteral? (toShortestDecimal fmt b.toBits) = .ok (b, fl) :=
  (ofSignedLiteral?_ok_iff _ b).2 ⟨_, Bridge.signedLiteral_toShortestDecimal Format.binary64_wf (f := fmt) b.toBits
    ((Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) false⟩

/-- **Hex, public round trip.** `F64.ofSignedLiteral?` accepts the hex
string of every finite binary64 `b` (both zeros included) and returns
exactly `b`. -/
theorem ofSignedLiteral?_toHexString (b : F64) (hfin : b.isFinite = true) :
    ∃ fl, ofSignedLiteral? (toHexString fmt b.toBits) = .ok (b, fl) :=
  (ofSignedLiteral?_ok_iff _ b).2 ⟨_, Bridge.signedLiteral_toHexString Format.binary64_wf (f := fmt) b.toBits
    ((Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) false⟩

/-- **Minimality, public parser.**  Every optionally signed decimal string
`s` that `F64.ofSignedLiteral?` reads as the finite `b` has at least as many
significant digits (`Literal.Bridge.sigDigits`) as `b`'s shortest decimal
string. -/
theorem sigDigits_toShortestDecimal_le (b : F64) (hfin : b.isFinite = true)
    {s : String} {fl : Flags} (hs : ofSignedLiteral? s = .ok (b, fl))
    (hd : (Bridge.decimalLiteral? s).isSome) :
    Bridge.sigDigits (toShortestDecimal fmt b.toBits) ≤ Bridge.sigDigits s :=
  have ⟨_, hs'⟩ := (ofSignedLiteral?_ok_iff s b).1 ⟨fl, hs⟩
  Bridge.sigDigits_toShortestDecimal_le Format.binary64_wf (f := fmt) b.toBits
    ((Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) _ hs' hd

/-- **Closeness, public parser, with the tie rule.**  Among optionally
signed decimal strings `s` that `F64.ofSignedLiteral?` reads as the finite
`b` and that have at most as many significant digits, `b`'s shortest
decimal string has the exact magnitude closest to `|b|`; an equally close
`s` of a different value is only possible when the output is an even
multiple of `10^(decExp |b| - k + 1)`, `k` its number of significant
digits. -/
theorem toShortestDecimal_closest (b : F64) (hfin : b.isFinite = true)
    {s : String} {fl : Flags} (hs : ofSignedLiteral? s = .ok (b, fl))
    (hd : (Bridge.decimalLiteral? s).isSome)
    (hk : Bridge.sigDigits s ≤ Bridge.sigDigits (toShortestDecimal fmt b.toBits)) :
    absDiff (Bridge.decimalMagnitude (toShortestDecimal fmt b.toBits)) (magnitude (f := fmt) b.toBits) ≤
      absDiff (Bridge.decimalMagnitude s) (magnitude (f := fmt) b.toBits) ∧
    (absDiff (Bridge.decimalMagnitude s) (magnitude (f := fmt) b.toBits) =
        absDiff (Bridge.decimalMagnitude (toShortestDecimal fmt b.toBits)) (magnitude (f := fmt) b.toBits) →
      Bridge.decimalMagnitude s ≠ Bridge.decimalMagnitude (toShortestDecimal fmt b.toBits) →
      ∃ c : Nat, c % 2 = 0 ∧ Bridge.decimalMagnitude (toShortestDecimal fmt b.toBits) =
        (c : Rat) * 10 ^ (decExp (magnitude (f := fmt) b.toBits) -
          Bridge.sigDigits (toShortestDecimal fmt b.toBits) + 1)) :=
  have ⟨_, hs'⟩ := (ofSignedLiteral?_ok_iff s b).1 ⟨fl, hs⟩
  Bridge.toShortestDecimal_closest Format.binary64_wf (f := fmt) b.toBits
    ((Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) _ hs' hd hk

end F64

namespace F32

open IEEEFloat.F32 (lift)

theorem ofSignedLiteral?_ok_iff (s : String) (b : F32) :
    (∃ fl, ofSignedLiteral? s = .ok (b, fl)) ↔
      ∃ fl, Bridge.signedLiteral fmt .float s = .ok (b.toBits, fl) := by
  have h : ∀ fl, ofSignedLiteral? s = .ok (b, fl) ↔ signedSpec fmt .float s = .ok (b.toBits, fl) := by
    intro fl
    unfold ofSignedLiteral?
    cases signedSpec fmt .float s with
    | error e => simp [Except.map]
    | ok r =>
      obtain ⟨x, y⟩ := r
      simp only [Except.map, Except.ok.injEq, lift, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  simp only [h]
  exact ok_iff_signedLiteral fmt .float s b.toBits

/-- **Shortest decimal, public round trip.** `F32.ofSignedLiteral?` accepts
the `f`-suffixed shortest decimal string of every finite binary32 `b` (both
zeros included) and returns exactly `b`. -/
theorem ofSignedLiteral?_toShortestDecimal (b : F32) (hfin : b.isFinite = true) :
    ∃ fl, ofSignedLiteral? (toShortestDecimal fmt b.toBits (suffix := true)) = .ok (b, fl) :=
  (ofSignedLiteral?_ok_iff _ b).2 ⟨_, Bridge.signedLiteral_toShortestDecimal Format.binary32_wf (f := fmt) b.toBits
    ((Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) true⟩

/-- **Hex, public round trip.** `F32.ofSignedLiteral?` accepts the
`f`-suffixed hex string of every finite binary32 `b` (both zeros included)
and returns exactly `b`. -/
theorem ofSignedLiteral?_toHexString (b : F32) (hfin : b.isFinite = true) :
    ∃ fl, ofSignedLiteral? (toHexString fmt b.toBits (suffix := true)) = .ok (b, fl) :=
  (ofSignedLiteral?_ok_iff _ b).2 ⟨_, Bridge.signedLiteral_toHexString Format.binary32_wf (f := fmt) b.toBits
    ((Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) true⟩

/-- **Minimality, public parser.**  Every optionally signed decimal string
`s` that `F32.ofSignedLiteral?` reads as the finite `b` has at least as many
significant digits (`Literal.Bridge.sigDigits`) as `b`'s shortest decimal
string. -/
theorem sigDigits_toShortestDecimal_le (b : F32) (hfin : b.isFinite = true)
    {s : String} {fl : Flags} (hs : ofSignedLiteral? s = .ok (b, fl))
    (hd : (Bridge.decimalLiteral? s).isSome) :
    Bridge.sigDigits (toShortestDecimal fmt b.toBits (suffix := true)) ≤ Bridge.sigDigits s :=
  have ⟨_, hs'⟩ := (ofSignedLiteral?_ok_iff s b).1 ⟨fl, hs⟩
  Bridge.sigDigits_toShortestDecimal_le Format.binary32_wf (f := fmt) b.toBits
    ((Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) _ hs' hd

/-- **Closeness, public parser, with the tie rule.**  As
`F64.toShortestDecimal_closest`, for `F32.ofSignedLiteral?` and the
`f`-suffixed shortest decimal string. -/
theorem toShortestDecimal_closest (b : F32) (hfin : b.isFinite = true)
    {s : String} {fl : Flags} (hs : ofSignedLiteral? s = .ok (b, fl))
    (hd : (Bridge.decimalLiteral? s).isSome)
    (hk : Bridge.sigDigits s ≤ Bridge.sigDigits (toShortestDecimal fmt b.toBits (suffix := true))) :
    absDiff (Bridge.decimalMagnitude (toShortestDecimal fmt b.toBits (suffix := true))) (magnitude (f := fmt) b.toBits) ≤
      absDiff (Bridge.decimalMagnitude s) (magnitude (f := fmt) b.toBits) ∧
    (absDiff (Bridge.decimalMagnitude s) (magnitude (f := fmt) b.toBits) =
        absDiff (Bridge.decimalMagnitude (toShortestDecimal fmt b.toBits (suffix := true))) (magnitude (f := fmt) b.toBits) →
      Bridge.decimalMagnitude s ≠ Bridge.decimalMagnitude (toShortestDecimal fmt b.toBits (suffix := true)) →
      ∃ c : Nat, c % 2 = 0 ∧ Bridge.decimalMagnitude (toShortestDecimal fmt b.toBits (suffix := true)) =
        (c : Rat) * 10 ^ (decExp (magnitude (f := fmt) b.toBits) -
          Bridge.sigDigits (toShortestDecimal fmt b.toBits (suffix := true)) + 1)) :=
  have ⟨_, hs'⟩ := (ofSignedLiteral?_ok_iff s b).1 ⟨fl, hs⟩
  Bridge.toShortestDecimal_closest Format.binary32_wf (f := fmt) b.toBits
    ((Bridge.isFinite_iff (f := fmt) b.toBits).1 hfin) _ hs' hd hk

end F32

end AArch64Float
