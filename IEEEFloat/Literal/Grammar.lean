/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

@[expose] public section

/-!
# The C11 floating-constant grammar (6.4.4.2), as a specification

This module states the grammar of C11 floating constants declaratively, as
an attribute grammar over `List Char`: each production says how a string
splits into pieces (with `++`), and which value attributes it carries.  It
is written from the standard's productions and is independent of the
parser (`IEEEFloat/Literal/Parse.lean`), which is proved to accept exactly
these strings (`IEEEFloat.parseCFloat_ok_iff`).

```
floating-constant:        decimal-floating-constant | hexadecimal-floating-constant
decimal-floating-constant:
    fractional-constant exponent-part_opt floating-suffix_opt
    digit-sequence exponent-part floating-suffix_opt
hexadecimal-floating-constant:
    hexadecimal-prefix hexadecimal-fractional-constant binary-exponent-part floating-suffix_opt
    hexadecimal-prefix hexadecimal-digit-sequence binary-exponent-part floating-suffix_opt
fractional-constant:      digit-sequence_opt . digit-sequence | digit-sequence .
exponent-part:            e sign_opt digit-sequence | E sign_opt digit-sequence
sign:                     + | -
digit-sequence:           digit | digit-sequence digit
hexadecimal-prefix:       0x | 0X
hexadecimal-fractional-constant:
    hexadecimal-digit-sequence_opt . hexadecimal-digit-sequence
    hexadecimal-digit-sequence .
binary-exponent-part:     p sign_opt digit-sequence | P sign_opt digit-sequence
hexadecimal-digit-sequence: hexadecimal-digit | hexadecimal-digit-sequence hexadecimal-digit
floating-suffix:          one of f l F L
```

The attributes: the significand digits (integer part followed by fraction
part) read as one numeral `m` in the constant's base, and the exponent `e`
such that the constant's value is `m · 10^e` (decimal) or `m · 2^e` (hex):
the written exponent minus the number of fraction digits (times 4 for hex,
since each hex digit is four bits).
-/

namespace IEEEFloat
namespace Grammar

/-- A decimal digit `0`–`9`. -/
def isDecDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- A hexadecimal digit `0`–`9`, `a`–`f`, `A`–`F`. -/
def isHexDigit (c : Char) : Bool :=
  isDecDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- The digits of base `b` (10 or 16). -/
def isDigit (b : Nat) (c : Char) : Bool := if b = 16 then isHexDigit c else isDecDigit c

/-- The value of a (decimal or hexadecimal) digit character. -/
def digitValue (c : Char) : Nat :=
  if isDecDigit c then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

/-- The numeral `ds` in base `b`, most significant digit first. -/
def numeral (b : Nat) (ds : List Char) : Nat := ds.foldl (fun acc c => acc * b + digitValue c) 0

/-- *digit-sequence* / *hexadecimal-digit-sequence*: one or more digits. -/
def DigitSeq (b : Nat) (ds : List Char) : Prop := ds ≠ [] ∧ ∀ c ∈ ds, isDigit b c = true

/-- An optional digit sequence. -/
def DigitSeqOpt (b : Nat) (ds : List Char) : Prop := ∀ c ∈ ds, isDigit b c = true

/-- *fractional-constant* / *hexadecimal-fractional-constant*: `s` is
`ip . fp`, the integer part `ip` and fraction part `fp` being optional
digit sequences that are not both empty. -/
def FracConst (b : Nat) (s ip fp : List Char) : Prop :=
  s = ip ++ '.' :: fp ∧ DigitSeqOpt b ip ∧ DigitSeqOpt b fp ∧ (ip ≠ [] ∨ fp ≠ [])

/-- *sign_opt* and the sign it gives to the exponent. -/
def SignOpt (s : List Char) (neg : Bool) : Prop :=
  (s = [] ∧ neg = false) ∨ (s = ['+'] ∧ neg = false) ∨ (s = ['-'] ∧ neg = true)

/-- *exponent-part* (letters `e E`) / *binary-exponent-part* (letters `p P`):
the letter, an optional sign, and a *decimal* digit sequence, with the
signed value `x` it denotes. -/
def ExpPart (letters : List Char) (s : List Char) (x : Int) : Prop :=
  ∃ c sg ds neg, s = c :: (sg ++ ds) ∧ c ∈ letters ∧ SignOpt sg neg ∧ DigitSeq 10 ds ∧
    x = (if neg then -(numeral 10 ds : Int) else (numeral 10 ds : Int))

/-- An optional exponent part; absent means exponent `0`. -/
def ExpPartOpt (letters : List Char) (s : List Char) (x : Int) : Prop :=
  (s = [] ∧ x = 0) ∨ ExpPart letters s x

/-- *floating-suffix_opt*. -/
inductive Suffix where
  /-- No suffix: type `double`. -/
  | none
  /-- `f` or `F`: type `float`. -/
  | float
  /-- `l` or `L`: type `long double` (out of scope; rejected by the parser). -/
  | long
deriving DecidableEq, Repr, Inhabited

/-- The suffix string `s` denotes suffix `sfx`. -/
def SuffixOpt : List Char → Suffix → Prop
  | [], .none => True
  | [c], .float => c = 'f' ∨ c = 'F'
  | [c], .long => c = 'l' ∨ c = 'L'
  | _, _ => False

/-- Decimal or hexadecimal constant. -/
inductive Kind where
  | decimal
  | hex
deriving DecidableEq, Repr, Inhabited

/-- The base of a constant's kind. -/
def Kind.base : Kind → Nat
  | .decimal => 10
  | .hex => 16

/-- `FloatingConstant s k m e sfx`: `s` is a C11 floating constant of kind
`k` whose value is `m · 10^e` (decimal) or `m · 2^e` (hex), with suffix
`sfx`. -/
inductive FloatingConstant : List Char → Kind → Nat → Int → Suffix → Prop
  /-- fractional-constant exponent-part_opt floating-suffix_opt -/
  | decFrac {fc ip fp ex sf : List Char} {x : Int} {sfx : Suffix} :
      FracConst 10 fc ip fp → ExpPartOpt ['e', 'E'] ex x → SuffixOpt sf sfx →
      FloatingConstant (fc ++ ex ++ sf) .decimal (numeral 10 (ip ++ fp)) (x - fp.length) sfx
  /-- digit-sequence exponent-part floating-suffix_opt -/
  | decInt {ds ex sf : List Char} {x : Int} {sfx : Suffix} :
      DigitSeq 10 ds → ExpPart ['e', 'E'] ex x → SuffixOpt sf sfx →
      FloatingConstant (ds ++ ex ++ sf) .decimal (numeral 10 ds) x sfx
  /-- hexadecimal-prefix hexadecimal-fractional-constant binary-exponent-part floating-suffix_opt -/
  | hexFrac {pre fc ip fp ex sf : List Char} {x : Int} {sfx : Suffix} :
      (pre = ['0', 'x'] ∨ pre = ['0', 'X']) → FracConst 16 fc ip fp →
      ExpPart ['p', 'P'] ex x → SuffixOpt sf sfx →
      FloatingConstant (pre ++ fc ++ ex ++ sf) .hex (numeral 16 (ip ++ fp)) (x - 4 * fp.length) sfx
  /-- hexadecimal-prefix hexadecimal-digit-sequence binary-exponent-part floating-suffix_opt -/
  | hexInt {pre ds ex sf : List Char} {x : Int} {sfx : Suffix} :
      (pre = ['0', 'x'] ∨ pre = ['0', 'X']) → DigitSeq 16 ds →
      ExpPart ['p', 'P'] ex x → SuffixOpt sf sfx →
      FloatingConstant (pre ++ ds ++ ex ++ sf) .hex (numeral 16 ds) x sfx

/-! ## Numerals -/

theorem foldl_numeral (b a : Nat) (ys : List Char) :
    ys.foldl (fun acc c => acc * b + digitValue c) a
      = a * b ^ ys.length + ys.foldl (fun acc c => acc * b + digitValue c) 0 := by
  induction ys generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * b + digitValue y), Nat.pow_succ]
    simp [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm b]

/-- The significand attribute `numeral b (ip ++ fp)` of a fractional
constant is `numeral b ip · b^|fp| + numeral b fp`: integer part shifted by
the fraction digits, plus the fraction part. -/
theorem numeral_append (b : Nat) (xs ys : List Char) :
    numeral b (xs ++ ys) = numeral b xs * b ^ ys.length + numeral b ys := by
  simp only [numeral, List.foldl_append]
  exact foldl_numeral b _ ys

end Grammar
end IEEEFloat
