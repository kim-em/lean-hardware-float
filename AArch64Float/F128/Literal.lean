/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Basic
public import IEEEFloat.Literal.Tiny

open IEEEFloat

@[expose] public section

/-!
# binary128 `long double` literals (milestone 21)

C floating constants with an `l`/`L` suffix, rounded directly from their
exact value to binary128 (`Format.binary128`), never through binary64.
These are `strtold`'s semantics on AArch64 for the text without its suffix.
A constant without the `l`/`L` suffix gets `ParseError.wrongType
.longDouble`.

The rounding is `roundBitsWith f128Policy.tininess Format.binary128 rm` of
the exact value: tininess is detected before rounding, as by the binary128
routines on AArch64 (`f128Policy`).  The value and the other flags are
those of `Literal.toBits` (`roundBitsWith_eq`); only the underflow flag of
a result rounded up to `2^-16382` from just below can differ.

Compiled code parses with `parseCFloatDsL` (the significand kept as digits)
and converts with the bounded `IEEEFloat.LitConv.DLit.toBitsBefore` of
`IEEEFloat/Literal/Tiny.lean` (through the `@[csimp]` lemmas below): only
the digits that can affect the rounding are read into an integer, and
extreme written exponents give the overflow or tiny result without building
`10^e`.  No `Rat` is built.
-/

namespace AArch64Float
namespace F128

/-- Parse a `long double` constant (`l`/`L` suffix) and round its exact
value directly to binary128 in mode `rm`. -/
def ofCLiteralWith? (rm : RoundingMode) (s : String) : Except ParseError (T × Flags) := do
  let l ← parseCFloatL s
  if l.type = .longDouble then pure (roundBitsWith f128Policy.tininess fmt rm l.value)
  else throw (.wrongType .longDouble l.type)

/-- `ofCLiteralWith?` with bounded work. -/
def ofCLiteralWithImpl? (rm : RoundingMode) (s : String) : Except ParseError (T × Flags) := do
  let l ← parseCFloatDsL s
  if l.type = .longDouble then pure (IEEEFloat.LitConv.DLit.toBitsBefore fmt rm l)
  else throw (.wrongType .longDouble l.type)

@[csimp] theorem ofCLiteralWith?_eq_impl : @ofCLiteralWith? = @ofCLiteralWithImpl? := by
  funext rm s
  unfold ofCLiteralWith? ofCLiteralWithImpl?
  rw [parseCFloatL_eq_ds]
  cases parseCFloatDsL s with
  | error e => rfl
  | ok l =>
    simp only [IEEEFloat.LitConv.DLit.toBitsBefore_eq]
    rfl

@[inherit_doc ofCLiteralWith?]
def ofCLiteral? (s : String) : Except ParseError (T × Flags) := ofCLiteralWith? .nearestEven s

/-- An optionally signed `long double` constant; a `-` negates the rounded
result (C's unary minus). -/
def ofSignedLiteral? (s : String) : Except ParseError (T × Flags) := do
  let (neg, l) ← parseSignedL s
  if l.type = .longDouble then
    let r := roundBitsWith f128Policy.tininess fmt .nearestEven l.value
    pure (if neg then Spec.neg fmt r.1 else r.1, r.2)
  else throw (.wrongType .longDouble l.type)

/-- `ofSignedLiteral?` with bounded work. -/
def ofSignedLiteralImpl? (s : String) : Except ParseError (T × Flags) := do
  let (neg, l) ← parseSignedDsL s
  if l.type = .longDouble then
    let r := IEEEFloat.LitConv.DLit.toBitsBefore fmt .nearestEven l
    pure (if neg then Spec.neg fmt r.1 else r.1, r.2)
  else throw (.wrongType .longDouble l.type)

@[csimp] theorem ofSignedLiteral?_eq_impl : @ofSignedLiteral? = @ofSignedLiteralImpl? := by
  funext s
  unfold ofSignedLiteral? ofSignedLiteralImpl?
  rw [parseSignedL_eq_ds]
  cases parseSignedDsL s with
  | error e => rfl
  | ok x =>
    obtain ⟨neg, l⟩ := x
    simp only [IEEEFloat.LitConv.DLit.toBitsBefore_eq]
    rfl

end F128
end AArch64Float
