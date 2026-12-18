/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Basic
public import IEEEFloat.Literal.Tiny
public import IEEEFloat.Literal.Bridge

open IEEEFloat

public section

/-!
# binary128 `long double` literals

C floating constants with an `l`/`L` suffix, rounded directly from their
exact value to binary128 (`Format.binary128`), never through binary64.
These are `strtold`'s semantics on AArch64 for the text without its suffix.
A constant without the `l`/`L` suffix gets `ParseError.wrongType
.longDouble`.

The rounding is `roundBitsWith f128Policy.tininess Format.binary128 rm` of
the exact value: tininess is detected before rounding, as by the binary128
routines on AArch64 (`f128Policy`).  The value and the other flags are
those of `CLiteral.toBits` (`roundBitsWith_eq`); only the underflow flag of
a result rounded up to `2^-16382` from just below can differ.

The parsers return the shared value type `IEEEFloat.F128`; the rounding
is done on the bit pattern and read back into the two words.  Compiled code parses with `parseCFloatDs` (the significand kept as digits)
and converts with the bounded `IEEEFloat.LitConv.DLit.toBitsBefore` of
`IEEEFloat/Literal/Tiny.lean` (through the `@[csimp]` lemmas below): only
the digits that can affect the rounding are read into an integer, and
extreme written exponents give the overflow or tiny result without building
`10^e`.  No `Rat` is built.
-/

namespace AArch64Float
namespace F128

open IEEEFloat.F128 (lift)

/-- The bit pattern of a `long double` constant (`l`/`L` suffix), its exact
value rounded directly to binary128 in mode `rm`. -/
private def litBits (rm : RoundingMode) (s : String) : Except ParseError (Bits fmt × Flags) := do
  let l ← parseCFloat s
  if l.type = .longDouble then pure (roundBitsWith f128Policy.tininess fmt rm l.value)
  else throw (.wrongType .longDouble l.type)

/-- `litBits` with bounded work. -/
private def litBitsImpl (rm : RoundingMode) (s : String) : Except ParseError (Bits fmt × Flags) := do
  let l ← parseCFloatDs s
  if l.type = .longDouble then pure (IEEEFloat.LitConv.DLit.toBitsBefore fmt rm l)
  else throw (.wrongType .longDouble l.type)

private theorem litBits_eq_impl (rm : RoundingMode) (s : String) : litBits rm s = litBitsImpl rm s := by
  unfold litBits litBitsImpl
  rw [parseCFloat_eq_ds]
  cases parseCFloatDs s with
  | error e => rfl
  | ok l =>
    simp only [IEEEFloat.LitConv.DLit.toBitsBefore_eq]
    rfl

/-- The bit pattern of an optionally signed `long double` constant; a `-`
negates the rounded result (C's unary minus). -/
private def signedBits (s : String) : Except ParseError (Bits fmt × Flags) := do
  let (neg, l) ← parseSigned s
  if l.type = .longDouble then
    let r := roundBitsWith f128Policy.tininess fmt .nearestEven l.value
    pure (if neg then Spec.neg fmt r.1 else r.1, r.2)
  else throw (.wrongType .longDouble l.type)

/-- `signedBits` with bounded work. -/
private def signedBitsImpl (s : String) : Except ParseError (Bits fmt × Flags) := do
  let (neg, l) ← parseSignedDs s
  if l.type = .longDouble then
    let r := IEEEFloat.LitConv.DLit.toBitsBefore fmt .nearestEven l
    pure (if neg then Spec.neg fmt r.1 else r.1, r.2)
  else throw (.wrongType .longDouble l.type)

private theorem signedBits_eq_impl (s : String) : signedBits s = signedBitsImpl s := by
  unfold signedBits signedBitsImpl
  rw [parseSigned_eq_ds]
  cases parseSignedDs s with
  | error e => rfl
  | ok x =>
    obtain ⟨neg, l⟩ := x
    simp only [IEEEFloat.LitConv.DLit.toBitsBefore_eq]
    rfl

/-- Parse a `long double` constant (`l`/`L` suffix) and round its exact
value directly to binary128 in mode `rm`. -/
def ofCLiteralWith? (rm : RoundingMode) (s : String) : Except ParseError (F128 × Flags) :=
  (litBits rm s).map lift

/-- `ofCLiteralWith?` with bounded work. -/
def ofCLiteralWithImpl? (rm : RoundingMode) (s : String) : Except ParseError (F128 × Flags) :=
  (litBitsImpl rm s).map lift

@[csimp] theorem ofCLiteralWith?_eq_impl : @ofCLiteralWith? = @ofCLiteralWithImpl? := by
  funext rm s; exact congrArg (Except.map lift) (litBits_eq_impl rm s)

@[inherit_doc ofCLiteralWith?]
def ofCLiteral? (s : String) : Except ParseError (F128 × Flags) := ofCLiteralWith? .nearestEven s

/-- An optionally signed `long double` constant; a `-` negates the rounded
result (C's unary minus). -/
def ofSignedLiteral? (s : String) : Except ParseError (F128 × Flags) := (signedBits s).map lift

/-- `ofSignedLiteral?` with bounded work. -/
def ofSignedLiteralImpl? (s : String) : Except ParseError (F128 × Flags) := (signedBitsImpl s).map lift

@[csimp] theorem ofSignedLiteral?_eq_impl : @ofSignedLiteral? = @ofSignedLiteralImpl? := by
  funext s; exact congrArg (Except.map lift) (signedBits_eq_impl s)

/-! ## The signed parser and the generic one -/

private theorem signedBits_ok_iff (s : String) (b : Bits fmt) :
    (∃ fl, signedBits s = .ok (b, fl)) ↔
      ∃ fl, IEEEFloat.Literal.Bridge.signedLiteral fmt .longDouble s = .ok (b, fl) := by
  unfold signedBits IEEEFloat.Literal.Bridge.signedLiteral
  cases parseSigned s with
  | error e => simp [bind, Except.bind]
  | ok p =>
    obtain ⟨neg, l⟩ := p
    by_cases ht : l.type = .longDouble
    · simp only [bind, Except.bind, ht, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        roundBitsWith_eq, IEEEFloat.Literal.Bridge.toBits_eq]
      constructor
      · rintro ⟨_, h, _⟩; exact ⟨_, h, rfl⟩
      · rintro ⟨_, h, _⟩; exact ⟨_, h, rfl⟩
    · simp [bind, Except.bind, ht, throw, throwThe, MonadExceptOf.throw]

private theorem ofSignedLiteral?_of_signedBits {s : String} {x : F128} {fl : Flags}
    (h : signedBits s = .ok (x.toBits, fl)) : ofSignedLiteral? s = .ok (x, fl) := by
  unfold ofSignedLiteral?; rw [h]
  exact congrArg (fun y => Except.ok (y, fl)) (IEEEFloat.F128.ofBits_toBits x)

private theorem signedBits_of_ofSignedLiteral? {s : String} {x : F128} {fl : Flags}
    (h : ofSignedLiteral? s = .ok (x, fl)) : signedBits s = .ok (x.toBits, fl) := by
  unfold ofSignedLiteral? at h
  cases hs : signedBits s with
  | error e => rw [hs] at h; cases h
  | ok r =>
    rw [hs] at h
    simp only [Except.map, Except.ok.injEq, IEEEFloat.F128.lift, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨r1, r2⟩ := r
    subst h1 h2
    exact congrArg (fun y => Except.ok (y, r2)) (IEEEFloat.F128.toBits_ofBits r1).symm

/-- `F128.ofSignedLiteral?` returns the bits of the generic signed parser
`signedLiteral` (it differs only in the underflow flag, detected before
rounding). -/
theorem ofSignedLiteral?_ok_iff (s : String) (b : F128) :
    (∃ fl, ofSignedLiteral? s = .ok (b, fl)) ↔
      ∃ fl, IEEEFloat.Literal.Bridge.signedLiteral fmt .longDouble s = .ok (b.toBits, fl) := by
  have h : ∀ fl, ofSignedLiteral? s = .ok (b, fl) ↔ signedBits s = .ok (b.toBits, fl) :=
    fun _ => ⟨signedBits_of_ofSignedLiteral?, ofSignedLiteral?_of_signedBits⟩
  simp only [h]
  exact signedBits_ok_iff s b.toBits

end F128
end AArch64Float
