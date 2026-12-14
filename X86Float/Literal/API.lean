/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Literal.Parse
public import X86Float.Literal.ConvertCorrect
public import X86Float.Literal.Bounded
public import X86Float.API

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Literal.toBits.eq_1
  trivial
namespace X86Float.DLit
export IEEEFloat.DLit (toBits_eq)
end X86Float.DLit
namespace X86Float.Literal
export IEEEFloat.Literal (toBits toBits.eq_1)
end X86Float.Literal
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.Literal.toBits.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : IEEEFloat.Literal),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.Literal.toBits b_0 b_1 b_2)     (IEEEFloat.Literal.toBits b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Literal.toBits); exact @h) := by intros; rfl
-- END GENERATED ALIASES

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
(`X86Float/Literal/Clinger.lean`).
-/

namespace X86Float

/-- A converted C constant, with the type its suffix selected. -/
inductive CValue where
  | double (bits : BitVec 64) (flags : Flags)
  | float (bits : BitVec 32) (flags : Flags)
deriving DecidableEq, Repr

/-- Parse a C floating constant and round it, in mode `rm`, to the type its
suffix selects. -/
def ofCLiteralWith (rm : RoundingMode) (s : String) : Except ParseError CValue := do
  let l ← parseCFloat s
  match l.type with
  | .double => let r := l.toBits Format.binary64 rm; pure (.double r.1 r.2)
  | .float => let r := l.toBits Format.binary32 rm; pure (.float r.1 r.2)

/-- `ofCLiteralWith` with bounded work. -/
def ofCLiteralWithImpl (rm : RoundingMode) (s : String) : Except ParseError CValue := do
  let l ← parseCFloatDs s
  match l.type with
  | .double => let r := LitConv.DLit.toBitsFast Format.binary64 rm l; pure (.double r.1 r.2)
  | .float => let r := LitConv.DLit.toBitsFast Format.binary32 rm l; pure (.float r.1 r.2)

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

/-- Parse a `double` constant (no suffix) and round it in mode `rm`. -/
def ofCLiteralWith? (rm : RoundingMode) (s : String) : Except ParseError (BitVec 64 × Flags) := do
  let l ← parseCFloat s
  if l.type = .double then pure (l.toBits fmt rm) else throw (.wrongType .double l.type)

/-- `ofCLiteralWith?` with bounded work. -/
def ofCLiteralWithImpl? (rm : RoundingMode) (s : String) : Except ParseError (BitVec 64 × Flags) := do
  let l ← parseCFloatDs s
  if l.type = .double then pure (LitConv.DLit.toBitsFast fmt rm l) else throw (.wrongType .double l.type)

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
def ofCLiteral? (s : String) : Except ParseError (BitVec 64 × Flags) := ofCLiteralWith? .nearestEven s

/-- An optionally signed `double` constant; a `-` negates the rounded result. -/
def ofSignedLiteral? (s : String) : Except ParseError (BitVec 64 × Flags) := do
  let (neg, l) ← parseSigned s
  if l.type = .double then
    let r := l.toBits fmt .nearestEven
    pure (if neg then F64.neg r.1 else r.1, r.2)
  else throw (.wrongType .double l.type)

/-- `ofSignedLiteral?` with bounded work. -/
def ofSignedLiteralImpl? (s : String) : Except ParseError (BitVec 64 × Flags) := do
  let (neg, l) ← parseSignedDs s
  if l.type = .double then
    let r := LitConv.DLit.toBitsFast fmt .nearestEven l
    pure (if neg then F64.neg r.1 else r.1, r.2)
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

/-- Parse a `float` constant (`f`/`F` suffix) and round its exact value
directly to binary32 in mode `rm`. -/
def ofCLiteralWith? (rm : RoundingMode) (s : String) : Except ParseError (BitVec 32 × Flags) := do
  let l ← parseCFloat s
  if l.type = .float then pure (l.toBits fmt rm) else throw (.wrongType .float l.type)

/-- `ofCLiteralWith?` with bounded work. -/
def ofCLiteralWithImpl? (rm : RoundingMode) (s : String) : Except ParseError (BitVec 32 × Flags) := do
  let l ← parseCFloatDs s
  if l.type = .float then pure (LitConv.DLit.toBitsFast fmt rm l) else throw (.wrongType .float l.type)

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
def ofCLiteral? (s : String) : Except ParseError (BitVec 32 × Flags) := ofCLiteralWith? .nearestEven s

/-- An optionally signed `float` constant; a `-` negates the rounded result. -/
def ofSignedLiteral? (s : String) : Except ParseError (BitVec 32 × Flags) := do
  let (neg, l) ← parseSigned s
  if l.type = .float then
    let r := l.toBits fmt .nearestEven
    pure (if neg then F32.neg r.1 else r.1, r.2)
  else throw (.wrongType .float l.type)

/-- `ofSignedLiteral?` with bounded work. -/
def ofSignedLiteralImpl? (s : String) : Except ParseError (BitVec 32 × Flags) := do
  let (neg, l) ← parseSignedDs s
  if l.type = .float then
    let r := LitConv.DLit.toBitsFast fmt .nearestEven l
    pure (if neg then F32.neg r.1 else r.1, r.2)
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

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
-- END GENERATED METHOD ALIASES
