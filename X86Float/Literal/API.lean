/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Parse
public import IEEEFloat.Literal.Grammar
public import IEEEFloat.Literal.ConvertCorrect
public import IEEEFloat.Literal.Convert
public import IEEEFloat.Literal.Spec
public import IEEEFloat.Spec.Round
public import IEEEFloat.Literal.RoundNat
public import IEEEFloat.Theory.RoundBasic
public import X86Float.Ref.Correct
public import IEEEFloat.Literal.RoundNatCorrect
public import IEEEFloat.Literal.Clinger
public import X86Float.API.Basic

open IEEEFloat

@[expose] public section

/-!
# Public API: C floating constants

* `ofCLiteral s` parses a C11 floating constant and rounds it to the type
  its suffix selects: `double` (no suffix) or `float` (`f`/`F`).  An
  `f`-suffixed constant is rounded *directly* from its exact value to
  binary32, never via binary64.
* `F64.ofCLiteral? s` / `F32.ofCLiteral? s` accept only constants of their
  own type (anything else is `ParseError.wrongType`).
* The `With` variants take the rounding mode; the default is round to
  nearest even (the C translation-time default).
* `F64.ofSignedLiteral?` / `F32.ofSignedLiteral?` accept an optional leading
  sign and negate the rounded result (C's unary minus).

All are defined from the parser and the specification `ofDecimal` /
`ofHex`.  Compiled code runs a bounded scan-and-convert implementation of
each (`…Impl`, through the `@[csimp]` lemmas below): the parser keeps the
significand as digits (`parseCFloatDs`), and only the digits that can affect
the rounding, plus a sticky digit, are ever read into a big integer
(`LitConv.decDigits`, `LitConv.hexDigits`; see
`IEEEFloat/Literal/Bounded.lean`).  The final rounding is the Clinger fast
path where it applies, otherwise the exact quotient
(`IEEEFloat/Literal/Clinger.lean`).
-/

namespace X86Float

/-- A converted C constant, with the type its suffix selected. -/
inductive CValue where
  | double (value : F64) (flags : Flags)
  | float (value : F32) (flags : Flags)
deriving DecidableEq, Repr

/-- Parse a C floating constant and round it, in mode `rm`, to the type its
suffix selects. -/
def ofCLiteralWith (rm : RoundingMode) (s : String) : Except ParseError CValue := do
  let l ← parseCFloat s
  match l.type with
  | .double => let r := l.toBits Format.binary64 rm; pure (.double (F64.ofBits r.1) r.2)
  | .float => let r := l.toBits Format.binary32 rm; pure (.float (F32.ofBits r.1) r.2)
  | .longDouble => throw .longDouble

/-- `ofCLiteralWith` with bounded work. -/
def ofCLiteralWithImpl (rm : RoundingMode) (s : String) : Except ParseError CValue := do
  let l ← parseCFloatDs s
  match l.type with
  | .double => let r := LitConv.DLit.toBitsFast Format.binary64 rm l; pure (.double (F64.ofBits r.1) r.2)
  | .float => let r := LitConv.DLit.toBitsFast Format.binary32 rm l; pure (.float (F32.ofBits r.1) r.2)
  | .longDouble => throw .longDouble

@[csimp] theorem ofCLiteralWith_eq_impl : @ofCLiteralWith = @ofCLiteralWithImpl := by
  funext rm s
  unfold ofCLiteralWith ofCLiteralWithImpl
  rw [parseCFloat_eq_ds]
  cases parseCFloatDs s with
  | error e => rfl
  | ok l =>
    simp only [LitConv.DLit.toBitsFast_eq, DLit.toBits_eq]
    rfl

@[inherit_doc ofCLiteralWith]
def ofCLiteral (s : String) : Except ParseError CValue := ofCLiteralWith .nearestEven s

namespace F64

open IEEEFloat.F64 (lift)

/-- Parse a `double` constant (no suffix) and round it in mode `rm`. -/
def ofCLiteralWith? (rm : RoundingMode) (s : String) : Except ParseError (F64 × Flags) := do
  let l ← parseCFloat s
  if l.type = .double then pure (lift (l.toBits fmt rm)) else throw (.wrongType .double l.type)

/-- `ofCLiteralWith?` with bounded work. -/
def ofCLiteralWithImpl? (rm : RoundingMode) (s : String) : Except ParseError (F64 × Flags) := do
  let l ← parseCFloatDs s
  if l.type = .double then pure (lift (LitConv.DLit.toBitsFast fmt rm l)) else throw (.wrongType .double l.type)

@[csimp] theorem ofCLiteralWith?_eq_impl : @ofCLiteralWith? = @ofCLiteralWithImpl? := by
  funext rm s
  unfold ofCLiteralWith? ofCLiteralWithImpl?
  rw [parseCFloat_eq_ds]
  cases parseCFloatDs s with
  | error e => rfl
  | ok l =>
    simp only [LitConv.DLit.toBitsFast_eq, DLit.toBits_eq]
    rfl

@[inherit_doc ofCLiteralWith?]
def ofCLiteral? (s : String) : Except ParseError (F64 × Flags) := ofCLiteralWith? .nearestEven s

/-- An optionally signed `double` constant; a `-` negates the rounded result. -/
def ofSignedLiteral? (s : String) : Except ParseError (F64 × Flags) := do
  let (neg, l) ← parseSigned s
  if l.type = .double then
    let r := lift (l.toBits fmt .nearestEven)
    pure (if neg then r.1.neg else r.1, r.2)
  else throw (.wrongType .double l.type)

/-- `ofSignedLiteral?` with bounded work. -/
def ofSignedLiteralImpl? (s : String) : Except ParseError (F64 × Flags) := do
  let (neg, l) ← parseSignedDs s
  if l.type = .double then
    let r := lift (LitConv.DLit.toBitsFast fmt .nearestEven l)
    pure (if neg then r.1.neg else r.1, r.2)
  else throw (.wrongType .double l.type)

@[csimp] theorem ofSignedLiteral?_eq_impl : @ofSignedLiteral? = @ofSignedLiteralImpl? := by
  funext s
  unfold ofSignedLiteral? ofSignedLiteralImpl?
  rw [parseSigned_eq_ds]
  cases parseSignedDs s with
  | error e => rfl
  | ok x =>
    obtain ⟨neg, l⟩ := x
    simp only [LitConv.DLit.toBitsFast_eq, DLit.toBits_eq]
    rfl

end F64

namespace F32

open IEEEFloat.F32 (lift)

/-- Parse a `float` constant (`f`/`F` suffix) and round its exact value
directly to binary32 in mode `rm`. -/
def ofCLiteralWith? (rm : RoundingMode) (s : String) : Except ParseError (F32 × Flags) := do
  let l ← parseCFloat s
  if l.type = .float then pure (lift (l.toBits fmt rm)) else throw (.wrongType .float l.type)

/-- `ofCLiteralWith?` with bounded work. -/
def ofCLiteralWithImpl? (rm : RoundingMode) (s : String) : Except ParseError (F32 × Flags) := do
  let l ← parseCFloatDs s
  if l.type = .float then pure (lift (LitConv.DLit.toBitsFast fmt rm l)) else throw (.wrongType .float l.type)

@[csimp] theorem ofCLiteralWith?_eq_impl : @ofCLiteralWith? = @ofCLiteralWithImpl? := by
  funext rm s
  unfold ofCLiteralWith? ofCLiteralWithImpl?
  rw [parseCFloat_eq_ds]
  cases parseCFloatDs s with
  | error e => rfl
  | ok l =>
    simp only [LitConv.DLit.toBitsFast_eq, DLit.toBits_eq]
    rfl

@[inherit_doc ofCLiteralWith?]
def ofCLiteral? (s : String) : Except ParseError (F32 × Flags) := ofCLiteralWith? .nearestEven s

/-- An optionally signed `float` constant; a `-` negates the rounded result. -/
def ofSignedLiteral? (s : String) : Except ParseError (F32 × Flags) := do
  let (neg, l) ← parseSigned s
  if l.type = .float then
    let r := lift (l.toBits fmt .nearestEven)
    pure (if neg then r.1.neg else r.1, r.2)
  else throw (.wrongType .float l.type)

/-- `ofSignedLiteral?` with bounded work. -/
def ofSignedLiteralImpl? (s : String) : Except ParseError (F32 × Flags) := do
  let (neg, l) ← parseSignedDs s
  if l.type = .float then
    let r := lift (LitConv.DLit.toBitsFast fmt .nearestEven l)
    pure (if neg then r.1.neg else r.1, r.2)
  else throw (.wrongType .float l.type)

@[csimp] theorem ofSignedLiteral?_eq_impl : @ofSignedLiteral? = @ofSignedLiteralImpl? := by
  funext s
  unfold ofSignedLiteral? ofSignedLiteralImpl?
  rw [parseSigned_eq_ds]
  cases parseSignedDs s with
  | error e => rfl
  | ok x =>
    obtain ⟨neg, l⟩ := x
    simp only [LitConv.DLit.toBitsFast_eq, DLit.toBits_eq]
    rfl

end F32

end X86Float

