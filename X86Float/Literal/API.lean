/-
Copyright (c) 2026 the lean-x86-float contributors. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float.Literal.Parse
import X86Float.Literal.ConvertCorrect
import X86Float.API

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

All are defined from the specification `ofDecimal` / `ofHex`; compiled code
uses the proved implementations `ofDecimalImpl` / `ofHexImpl`.
-/

namespace X86Float

/-- Round a literal's exact value to format `f`. -/
def Literal.toBits (f : Format) (rm : RoundingMode) (l : Literal) : Bits f × Flags :=
  match l.kind with
  | .decimal => ofDecimal f rm l.mant l.exp
  | .hex => ofHex f rm l.mant l.exp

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

@[inherit_doc ofCLiteralWith]
def ofCLiteral (s : String) : Except ParseError CValue := ofCLiteralWith .nearestEven s

namespace F64

/-- Parse a `double` constant (no suffix) and round it in mode `rm`. -/
def ofCLiteralWith? (rm : RoundingMode) (s : String) : Except ParseError (BitVec 64 × Flags) := do
  let l ← parseCFloat s
  if l.type = .double then pure (l.toBits fmt rm) else throw (.wrongType .double l.type)

@[inherit_doc ofCLiteralWith?]
def ofCLiteral? (s : String) : Except ParseError (BitVec 64 × Flags) := ofCLiteralWith? .nearestEven s

/-- An optionally signed `double` constant; a `-` negates the rounded result. -/
def ofSignedLiteral? (s : String) : Except ParseError (BitVec 64 × Flags) := do
  let (neg, l) ← parseSigned s
  if l.type = .double then
    let r := l.toBits fmt .nearestEven
    pure (if neg then F64.neg r.1 else r.1, r.2)
  else throw (.wrongType .double l.type)

end F64

namespace F32

/-- Parse a `float` constant (`f`/`F` suffix) and round its exact value
directly to binary32 in mode `rm`. -/
def ofCLiteralWith? (rm : RoundingMode) (s : String) : Except ParseError (BitVec 32 × Flags) := do
  let l ← parseCFloat s
  if l.type = .float then pure (l.toBits fmt rm) else throw (.wrongType .float l.type)

@[inherit_doc ofCLiteralWith?]
def ofCLiteral? (s : String) : Except ParseError (BitVec 32 × Flags) := ofCLiteralWith? .nearestEven s

/-- An optionally signed `float` constant; a `-` negates the rounded result. -/
def ofSignedLiteral? (s : String) : Except ParseError (BitVec 32 × Flags) := do
  let (neg, l) ← parseSigned s
  if l.type = .float then
    let r := l.toBits fmt .nearestEven
    pure (if neg then F32.neg r.1 else r.1, r.2)
  else throw (.wrongType .float l.type)

end F32

end X86Float
