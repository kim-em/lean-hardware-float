/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Spec
public import X86Float.Literal.API

open IEEEFloat

@[expose] public section

/-!
# x87 `long double` literals (milestone 20b)

C floating constants with an `l`/`L` suffix, rounded directly from their
exact value to the x87 format (`Format.x87`), never through binary64, and
returned as the canonical 80-bit encoding (`ofCanon`).  These are
`strtold`'s semantics for the text without its suffix.  A constant without
the `l`/`L` suffix gets `ParseError.wrongType .longDouble`.

The rounding is `Literal.toBits Format.x87 rm`.  Compiled code parses with
`parseCFloatDsL` (the significand kept as digits) and converts with the
bounded `IEEEFloat.LitConv.DLit.toBits` of `IEEEFloat/Literal/Bounded.lean` (through
the `@[csimp]` lemmas below): only the digits that can affect the rounding
are read into an integer, and extreme written exponents give the overflow
or tiny result without building `10^e`.  There is no Clinger fast path at
the x87 format.
-/

namespace X86Float
namespace X87

/-- Parse a `long double` constant (`l`/`L` suffix) and round its exact
value directly to the x87 format in mode `rm`. -/
def ofCLiteralWith? (rm : RoundingMode) (s : String) : Except ParseError (F80 × Flags) := do
  let l ← parseCFloatL s
  if l.type = .longDouble then
    let r := l.toBits fmt rm
    pure (ofCanon r.1, r.2)
  else throw (.wrongType .longDouble l.type)

/-- `ofCLiteralWith?` with bounded work. -/
def ofCLiteralWithImpl? (rm : RoundingMode) (s : String) : Except ParseError (F80 × Flags) := do
  let l ← parseCFloatDsL s
  if l.type = .longDouble then
    let r := IEEEFloat.LitConv.DLit.toBits fmt rm l
    pure (ofCanon r.1, r.2)
  else throw (.wrongType .longDouble l.type)

@[csimp] theorem ofCLiteralWith?_eq_impl : @ofCLiteralWith? = @ofCLiteralWithImpl? := by
  funext rm s
  unfold ofCLiteralWith? ofCLiteralWithImpl?
  rw [parseCFloatL_eq_ds]
  cases parseCFloatDsL s with
  | error e => rfl
  | ok l =>
    simp only [IEEEFloat.DLit.toBits_eq]
    rfl

@[inherit_doc ofCLiteralWith?]
def ofCLiteral? (s : String) : Except ParseError (F80 × Flags) := ofCLiteralWith? .nearestEven s

/-- An optionally signed `long double` constant; a `-` negates the rounded
result (C's unary minus). -/
def ofSignedLiteral? (s : String) : Except ParseError (F80 × Flags) := do
  let (neg, l) ← parseSignedL s
  if l.type = .longDouble then
    let r := l.toBits fmt .nearestEven
    pure (ofCanon (if neg then Spec.neg fmt r.1 else r.1), r.2)
  else throw (.wrongType .longDouble l.type)

/-- `ofSignedLiteral?` with bounded work. -/
def ofSignedLiteralImpl? (s : String) : Except ParseError (F80 × Flags) := do
  let (neg, l) ← parseSignedDsL s
  if l.type = .longDouble then
    let r := IEEEFloat.LitConv.DLit.toBits fmt .nearestEven l
    pure (ofCanon (if neg then Spec.neg fmt r.1 else r.1), r.2)
  else throw (.wrongType .longDouble l.type)

@[csimp] theorem ofSignedLiteral?_eq_impl : @ofSignedLiteral? = @ofSignedLiteralImpl? := by
  funext s
  unfold ofSignedLiteral? ofSignedLiteralImpl?
  rw [parseSignedL_eq_ds]
  cases parseSignedDsL s with
  | error e => rfl
  | ok x =>
    obtain ⟨neg, l⟩ := x
    simp only [IEEEFloat.DLit.toBits_eq]
    rfl

end X87
end X86Float
