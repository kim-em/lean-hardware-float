/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Grammar

@[expose] public section

/-!
# Parser for C11 floating constants

`parseCFloat s` accepts exactly the C11 floating constants
(`IEEEFloat.Grammar.FloatingConstant`), with any suffix (none, `f`/`F` or
`l`/`L`), and returns the exact significand digits, the exponent and the C
type the suffix selects.  It never rounds.  There is no leading sign (C
applies unary minus separately; see `parseSigned`), the whole input must be
consumed, and only ASCII characters are recognised (no locale).  The typed
entry points (`X86Float.F64.ofCLiteral?`, `X86Float.X87.ofCLiteral?`,
`AArch64Float.F128.ofCLiteral?` and their siblings) check the type and
report any other with `ParseError.wrongType`.
-/

namespace IEEEFloat

open Grammar

/-- The C type a floating constant's suffix selects. -/
inductive CType where
  /-- No suffix. -/
  | double
  /-- `f`/`F` suffix. -/
  | float
  /-- `l`/`L` suffix. -/
  | longDouble
deriving DecidableEq, Repr, Inhabited

/-- The grammar suffix of a C type. -/
def CType.toSuffix : CType → Suffix
  | .double => .none
  | .float => .float
  | .longDouble => .long

/-- A parsed floating constant: the value is `mant · 10^exp` (decimal) or
`mant · 2^exp` (hex), exactly. -/
structure CLiteral where
  kind : Kind
  mant : Nat
  exp : Int
  type : CType
deriving DecidableEq, Repr, Inhabited

/-- The exact value of a literal. -/
def CLiteral.value (l : CLiteral) : Rat :=
  match l.kind with
  | .decimal => (l.mant : Rat) * (10 : Rat) ^ l.exp
  | .hex => (l.mant : Rat) * (2 : Rat) ^ l.exp

/-- Why a string is not accepted. -/
inductive ParseError where
  /-- Not a C11 floating constant. -/
  | syntax (msg : String)
  /-- A valid `long double` constant (`l`/`L` suffix) given to
  `X86Float.ofCLiteral`, whose result `CValue` is a `double` or a `float`. -/
  | longDouble
  /-- A typed entry point (`F64.ofCLiteral?`, `X87.ofCLiteral?`, …) was given
  a constant of another type. -/
  | wrongType (expected got : CType)
deriving DecidableEq, Repr, Inhabited

namespace Parse

/-- Scan the longest prefix of base-`b` digits, accumulating their value
onto `acc` and counting them onto `n`.  Returns the rest. -/
def scanDigits (b : Nat) : List Char → Nat → Nat → Nat × Nat × List Char
  | c :: cs, acc, n =>
    if isDigit b c then scanDigits b cs (acc * b + digitValue c) (n + 1) else (acc, n, c :: cs)
  | [], acc, n => (acc, n, [])

/-- `acc · b^|ds| + numeral b ds`, fifteen digits at a time: each chunk is
read with machine-word (`Nat` scalar) arithmetic, `15·log₂ 16 = 60` bits,
and only the chunks are combined in big-integer arithmetic. -/
def numeralChunks (b : Nat) (acc : Nat) (ds : List Char) : Nat :=
  match ds with
  | [] => acc
  | c :: cs =>
    let ck := (c :: cs).take 15
    numeralChunks b (acc * b ^ ck.length + numeral b ck) ((c :: cs).drop 15)
termination_by ds.length
decreasing_by simp only [List.length_drop, List.length_cons]; lia

theorem numeralChunks_eq (b acc : Nat) (ds : List Char) :
    numeralChunks b acc ds = acc * b ^ ds.length + numeral b ds := by
  fun_induction numeralChunks b acc ds with
  | case1 acc => simp [numeral]
  | case2 acc c cs ck ih =>
    rw [ih]
    have h1 := numeral_append b ((c :: cs).take 15) ((c :: cs).drop 15)
    rw [List.take_append_drop] at h1
    have h2 : (c :: cs).length = ((c :: cs).take 15).length + ((c :: cs).drop 15).length := by
      simp only [List.length_take, List.length_drop, List.length_cons]; lia
    show (acc * b ^ ((c :: cs).take 15).length + numeral b ((c :: cs).take 15)) * _ + _ = _
    rw [h1, h2, Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- `(acc · b^cnt + w) · b^|ds| + numeral b ds`, one pass: the digits are
gathered into the word `w`, and every `n` of them (`bn = b^n`) are moved
into `acc` with one big-integer product. -/
def numeralWords (b n bn : Nat) : Nat → Nat → Nat → List Char → Nat
  | acc, w, cnt, [] => acc * b ^ cnt + w
  | acc, w, cnt, c :: cs =>
    if cnt = n then numeralWords b n bn (acc * bn + w) (digitValue c) 1 cs
    else numeralWords b n bn acc (w * b + digitValue c) (cnt + 1) cs

theorem numeralWords_eq (b n : Nat) (ds : List Char) (acc w cnt : Nat) :
    numeralWords b n (b ^ n) acc w cnt ds = (acc * b ^ cnt + w) * b ^ ds.length + numeral b ds := by
  induction ds generalizing acc w cnt with
  | nil => simp [numeralWords, numeral]
  | cons c cs ih =>
    have hc : numeral b (c :: cs) = digitValue c * b ^ cs.length + numeral b cs := by
      rw [show c :: cs = [c] ++ cs from rfl, numeral_append]; simp [numeral]
    unfold numeralWords
    rw [hc, List.length_cons, Nat.pow_succ]
    split
    · rename_i h; subst h; rw [ih]; simp only [Nat.pow_one]; grind
    · rw [ih, Nat.pow_succ]; grind

/-- `numeral b ds`, by halving: `O(M(n) log n)` instead of the quadratic
digit-by-digit accumulation, for very long digit strings; the leaves (at
most 1024 digits) are read by `numeralWords`, eighteen decimal (fifteen
hexadecimal) digits per word. -/
def numeralFast (b : Nat) (ds : List Char) : Nat :=
  if ds.length ≤ 1024 then
    let n := if b ≤ 10 then 18 else 15
    numeralWords b n (b ^ n) 0 0 0 ds
  else
    let k := ds.length / 2
    numeralFast b (ds.take k) * b ^ (ds.length - k) + numeralFast b (ds.drop k)
termination_by ds.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; lia

theorem numeralFast_eq (b : Nat) (ds : List Char) : numeralFast b ds = numeral b ds := by
  fun_induction numeralFast b ds with
  | case1 ds h n => simp only [numeralWords_eq, Nat.zero_mul, Nat.zero_add]
  | case2 ds h k ih1 ih2 =>
    rw [ih1, ih2, ← List.length_drop, ← numeral_append, List.take_append_drop]

/-- `scanDigits`, splitting off the digit run first and reading it with
`numeralFast`.  Compiled code uses this (`scanDigits_eq_fast`). -/
def scanDigitsFast (b : Nat) (cs : List Char) (acc n : Nat) : Nat × Nat × List Char :=
  let ds := cs.takeWhile (isDigit b)
  (acc * b ^ ds.length + numeralFast b ds, n + ds.length, cs.dropWhile (isDigit b))

theorem scanDigits_eq_scanDigitsFast (b : Nat) (cs : List Char) (acc n : Nat) :
    scanDigits b cs acc n = scanDigitsFast b cs acc n := by
  induction cs generalizing acc n with
  | nil => simp [scanDigits, scanDigitsFast, numeralFast_eq, numeral]
  | cons c cs ih =>
    unfold scanDigits
    by_cases hc : isDigit b c = true
    · simp only [hc, ↓reduceIte]
      rw [ih]
      simp only [scanDigitsFast, List.takeWhile_cons, List.dropWhile_cons, hc, ite_true, List.length_cons,
        numeralFast_eq]
      rw [show c :: List.takeWhile (isDigit b) cs = [c] ++ List.takeWhile (isDigit b) cs from rfl,
        numeral_append]
      simp only [numeral, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.pow_succ]
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b, Nat.add_assoc, Nat.add_comm (n + 1), Nat.add_left_comm]
    · simp only [hc, scanDigitsFast, List.takeWhile_cons, List.dropWhile_cons, Bool.false_eq_true, ite_false]
      simp [numeralFast_eq, numeral]

@[csimp] theorem scanDigits_eq_fast : @scanDigits = @scanDigitsFast := by
  funext b cs acc n; exact scanDigits_eq_scanDigitsFast b cs acc n

/-- Significand: digits, optionally `.` and more digits.  Returns the value
of all digits, the number of integer and fraction digits, whether a `.`
was seen, and the rest. -/
def scanBody (b : Nat) (cs : List Char) : Nat × Nat × Nat × Bool × List Char :=
  match scanDigits b cs 0 0 with
  | (v, ni, '.' :: r') =>
    match scanDigits b r' v 0 with
    | (v', nf, r'') => (v', ni, nf, true, r'')
  | (v, ni, r) => (v, ni, 0, false, r)

/-- An optional sign: whether it is `-`, and the rest. -/
def scanSign : List Char → Bool × List Char
  | c :: cs => if c = '+' then (false, cs) else if c = '-' then (true, cs) else (false, c :: cs)
  | [] => (false, [])

/-- An exponent part starting with one of `letters`: the letter, an optional
sign and at least one decimal digit. -/
def scanExp (letters : List Char) : List Char → Option (Int × List Char)
  | c :: cs =>
    if c ∈ letters then
      match scanSign cs with
      | (neg, cs) =>
        match scanDigits 10 cs 0 0 with
        | (v, n, rest) => if n = 0 then none else some (if neg then -(v : Int) else (v : Int), rest)
    else none
  | [] => none

/-- The suffix, which must be the whole rest of the input: none, `f`/`F` or
`l`/`L`. -/
def scanSuffix : List Char → Except ParseError CType
  | [] => .ok .double
  | [c] =>
    if c = 'f' ∨ c = 'F' then .ok .float
    else if c = 'l' ∨ c = 'L' then .ok .longDouble
    else .error (.syntax "unexpected characters after the constant")
  | _ :: _ :: _ => .error (.syntax "unexpected characters after the constant")

/-- A decimal floating constant without its suffix: kind, significand,
exponent, and the rest (the suffix). -/
def decimal (cs : List Char) : Except String (Kind × Nat × Int × List Char) :=
  match scanBody 10 cs with
  | (m, ni, nf, dot, r) =>
    if ni + nf = 0 then .error "expected a digit" else
    match scanExp ['e', 'E'] r with
    | some (x, r') => .ok (.decimal, m, x - nf, r')
    | none =>
      if dot then .ok (.decimal, m, -(nf : Int), r)
      else .error "a decimal floating constant needs a '.' or an exponent"

/-- A hexadecimal floating constant without its suffix, after the
`0x`/`0X` prefix. -/
def hex (cs : List Char) : Except String (Kind × Nat × Int × List Char) :=
  match scanBody 16 cs with
  | (m, ni, nf, _, r) =>
    if ni + nf = 0 then .error "expected a hexadecimal digit" else
    match scanExp ['p', 'P'] r with
    | some (x, r') => .ok (.hex, m, x - 4 * (nf : Int), r')
    | none => .error "a hexadecimal floating constant needs a 'p' exponent"

/-- Does the input start with `0x` or `0X`? -/
def isHexPrefix : List Char → Bool
  | c :: x :: _ => c = '0' && (x = 'x' || x = 'X')
  | _ => false

/-- A floating constant without its suffix. -/
def core (cs : List Char) : Except String (Kind × Nat × Int × List Char) :=
  if isHexPrefix cs then hex (cs.drop 2) else decimal cs

/-- A floating constant, as a list of characters. -/
def chars (cs : List Char) : Except ParseError CLiteral :=
  match core cs with
  | .error msg => .error (.syntax msg)
  | .ok (k, m, e, r) => (scanSuffix r).map fun ty => ⟨k, m, e, ty⟩

end Parse

/-- Parse a C11 floating constant (no sign; whole input). -/
def parseCFloat (s : String) : Except ParseError CLiteral := Parse.chars s.toList

/-- Parse an optionally signed floating constant: an optional `+` or `-`
followed by a C11 floating constant.  Returns whether it was negated. -/
def parseSigned (s : String) : Except ParseError (Bool × CLiteral) :=
  match Parse.scanSign s.toList with
  | (neg, r) => (Parse.chars r).map (neg, ·)

end IEEEFloat
