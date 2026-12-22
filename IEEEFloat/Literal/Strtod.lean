/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Tiny
public import IEEEFloat.Literal.Clinger

@[expose] public section

/-!
# `strtod`, `strtof` and `strtold` (C11 7.22.1.3)

`Strtod.toBits t f rm s` is what `strtod` does with the string `s` when its
result format is `f`, the current rounding direction is `rm` and tininess
is detected by the rule `t`: the value, the floating-point exceptions it
raises, how many characters it consumes (`endptr - nptr`) and whether it
stores `ERANGE` in `errno`.  The typed entry points are
`X86Float.C.strtod`, `strtof` and `strtold` (`X86Float/C/Strtod.lean`) and
their AArch64 counterparts (`AArch64Float/C/Strtod.lean`).  This grammar is
not the C floating-constant grammar of `parseCFloat`: it allows leading
white space, a sign, no suffix, a hexadecimal significand without a binary
exponent, infinities and NaNs, and stops at the end of the longest prefix
of the expected form instead of rejecting the rest.

**The subject sequence** (7.22.1.3p2–3).  Leading white space is skipped
(`isSpace`, the "C" locale's standard white-space characters, 7.4.1.10).
The subject sequence is then the longest initial subsequence of the rest
of the expected form (`SignedExpected`): an optional `+` or `-`, then one of

* a nonempty sequence of decimal digits optionally containing a `.`, then
  an optional exponent part (6.4.4.2);
* `0x` or `0X`, then a nonempty sequence of hexadecimal digits optionally
  containing a `.`, then an optional binary exponent part;
* `INF` or `INFINITY`, ignoring case;
* `NAN` or `NAN(n-char-sequence_opt)`, ignoring case in the `NAN` part, an
  n-char being a digit, a Latin letter or `_`.

So `1e+` gives the subject `1`, `0x.p1` gives `0`, `infinit` gives `inf`,
and `nan(1` gives `nan`.  `Scan.scan` finds the subject sequence; when there
is none, nothing is consumed and the result is `+0`.

**The value** (7.22.1.3p5, Annex F.5).  A number is rounded once, from its
exact value, to `f` in the mode `rm`; a minus sign negates the value before
rounding, so `-0.1` rounded upward is the negation of `0.1` rounded
downward, and `-0` gives `-0`.  The flags are those of that rounding
(IEEE 754-2019 §7: overflow, underflow with tininess rule `t`, inexact).
An infinity gives `±∞` and raises nothing.

**Implementation-defined choices.**

* **`NAN(n-char-sequence)`** (7.22.1.3p4: "the meaning of the n-char
  sequence is implementation-defined").  The result is a quiet NaN with
  the subject's sign.  When the sequence is a whole subject sequence of
  `strtoull` with base 0 (7.22.1.4: a decimal, an octal after a leading
  `0`, or a hexadecimal after `0x`/`0X`; no sign and no white space can
  occur in an n-char-sequence), the integer `strtoull` returns (`2^64 − 1`
  when it is out of range) is reduced modulo `2^(p−1)` and becomes the
  trailing significand field, and the quiet bit is set (`payloadOf`,
  `nanBits`).  Any other sequence, and `NAN` alone, give the trailing
  significand field with only the quiet bit set.  This is what glibc 2.34
  does on x86-64, observed as a black box (tests/ORACLES.md).
* **`ERANGE`** (7.22.1.3p10).  It is stored exactly when the rounding
  raises overflow or underflow.  C requires it for an overflow; for an
  underflow it is implementation-defined, and this choice is glibc's on
  x86-64, observed as a black box: an exact subnormal result such as
  `0x1p-1074` raises no underflow and leaves `errno` alone.
* **The end pointer** is the number of characters consumed.  Every
  character of white space and of a subject sequence is ASCII, so on a
  UTF-8 string this is also the number of bytes.
-/

namespace IEEEFloat
namespace Strtod

open Grammar

/-! ## The expected form -/

/-- White space in the "C" locale: space, horizontal tab, new-line,
vertical tab, form feed and carriage return (C11 7.4.1.10). -/
def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\x0b' || c == '\x0c' || c == '\r'

/-- An n-char of `NAN(n-char-sequence)`: a digit or a nondigit (`_`, a
Latin letter; C11 6.4.2.1). -/
def isNChar (c : Char) : Bool :=
  isDecDigit c || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

/-- What a subject sequence denotes, apart from its sign. -/
inductive Subject where
  /-- A number: the significand digits `digits` (integer part, then
  fraction part) read in the base of `kind`, times `10^exp` (decimal) or
  `2^exp` (hexadecimal). -/
  | num (kind : Kind) (digits : List Char) (exp : Int)
  /-- `INF` or `INFINITY`. -/
  | inf
  /-- `NAN` (`none`) or `NAN(seq)`. -/
  | nan (seq : Option (List Char))
deriving DecidableEq, Repr, Inhabited

/-- A nonempty sequence of base-`b` digits optionally containing a `.`:
`s` is `ip . fp`, or `ip` with no `.` and `fp = []`. -/
def Mantissa (b : Nat) (s ip fp : List Char) : Prop :=
  (s = ip ++ '.' :: fp ∨ (s = ip ∧ fp = [])) ∧ DigitSeqOpt b ip ∧ DigitSeqOpt b fp ∧
    (ip ≠ [] ∨ fp ≠ [])

/-- The expected forms of C11 7.22.1.3p3 after the optional sign, with what
they denote.  The exponent attribute is the written exponent minus the
number of fraction digits (times 4 for hexadecimal digits). -/
inductive Expected : List Char → Subject → Prop
  /-- Decimal digits with an optional `.`, then an optional exponent part. -/
  | dec {ms ip fp ex : List Char} {x : Int} :
      Mantissa 10 ms ip fp → ExpPartOpt ['e', 'E'] ex x →
      Expected (ms ++ ex) (.num .decimal (ip ++ fp) (x - fp.length))
  /-- `0x` or `0X`, hexadecimal digits with an optional `.`, then an
  optional binary exponent part. -/
  | hex {pre ms ip fp ex : List Char} {x : Int} :
      (pre = ['0', 'x'] ∨ pre = ['0', 'X']) → Mantissa 16 ms ip fp →
      ExpPartOpt ['p', 'P'] ex x →
      Expected (pre ++ ms ++ ex) (.num .hex (ip ++ fp) (x - 4 * fp.length))
  /-- `INF` or `INFINITY`, ignoring case. -/
  | inf {s : List Char} :
      (s.map Char.toLower = ['i', 'n', 'f'] ∨
        s.map Char.toLower = ['i', 'n', 'f', 'i', 'n', 'i', 't', 'y']) →
      Expected s .inf
  /-- `NAN`, ignoring case. -/
  | nan {s : List Char} : s.map Char.toLower = ['n', 'a', 'n'] → Expected s (.nan none)
  /-- `NAN(n-char-sequence_opt)`, ignoring case in `NAN`. -/
  | nanSeq {n q : List Char} : n.map Char.toLower = ['n', 'a', 'n'] → (∀ c ∈ q, isNChar c = true) →
      Expected (n ++ '(' :: (q ++ [')'])) (.nan (some q))

/-- The expected form with its optional sign: `neg` is whether the sign is
`-`. -/
def SignedExpected (s : List Char) (neg : Bool) (subj : Subject) : Prop :=
  ∃ sg body, s = sg ++ body ∧ SignOpt sg neg ∧ Expected body subj

/-! ## Finding the subject sequence -/

namespace Scan

/-- The longest prefix of base-`b` digits, and the rest. -/
def span (b : Nat) (cs : List Char) : List Char × List Char :=
  (cs.takeWhile (isDigit b), cs.dropWhile (isDigit b))

/-- An optional sign: whether it is `-`, its length, and the rest. -/
def sign : List Char → Bool × Nat × List Char
  | '+' :: r => (false, 1, r)
  | '-' :: r => (true, 1, r)
  | r => (false, 0, r)

/-- The longest nonempty sequence of base-`b` digits optionally containing
a `.`: all its digits, the number of fraction digits, its length and the
rest. -/
def mantissa (b : Nat) (cs : List Char) : Option (List Char × Nat × Nat × List Char) :=
  match span b cs with
  | (ip, '.' :: r) =>
    match span b r with
    | (fp, r') =>
      if ip = [] ∧ fp = [] then none else some (ip ++ fp, fp.length, ip.length + 1 + fp.length, r')
  | (ip, r) => if ip = [] then none else some (ip, 0, ip.length, r)

/-- The longest exponent part with one of `letters` at the start of `cs`:
its value and length, `(0, 0)` when there is none (a letter that an
optional sign and a digit do not follow is not part of the subject). -/
def expOpt (letters : List Char) : List Char → Int × Nat
  | c :: r =>
    if c ∈ letters then
      match sign r with
      | (neg, k, r') =>
        match span 10 r' with
        | (ds, _) =>
          if ds = [] then (0, 0)
          else (if neg then -(numeral 10 ds : Int) else (numeral 10 ds : Int), 1 + k + ds.length)
    else (0, 0)
  | [] => (0, 0)

/-- `expOpt` reading the exponent digits with `Parse.numeralFast`
(`O(M(n) log n)` in the number `n` of digits, instead of the quadratic
digit-by-digit accumulation).  Compiled code uses this (`expOpt_eq_fast`). -/
def expOptFast (letters : List Char) : List Char → Int × Nat
  | c :: r =>
    if c ∈ letters then
      match sign r with
      | (neg, k, r') =>
        match span 10 r' with
        | (ds, _) =>
          if ds = [] then (0, 0)
          else (if neg then -(Parse.numeralFast 10 ds : Int) else (Parse.numeralFast 10 ds : Int),
            1 + k + ds.length)
    else (0, 0)
  | [] => (0, 0)

@[csimp] theorem expOpt_eq_fast : @expOpt = @expOptFast := by
  funext letters cs
  cases cs with
  | nil => rfl
  | cons c r => simp only [expOpt, expOptFast, Parse.numeralFast_eq]

/-- A hexadecimal number after `0x`/`0X`. -/
def hexNum (cs : List Char) : Option (Subject × Nat) :=
  (mantissa 16 cs).map fun (ds, nf, k, r) =>
    match expOpt ['p', 'P'] r with
    | (x, k') => (.num .hex ds (x - 4 * (nf : Int)), 2 + k + k')

/-- A decimal number. -/
def decNum (cs : List Char) : Option (Subject × Nat) :=
  (mantissa 10 cs).map fun (ds, nf, k, r) =>
    match expOpt ['e', 'E'] r with
    | (x, k') => (.num .decimal ds (x - (nf : Int)), k + k')

/-- The longest number at the start of `cs`: hexadecimal when `0x` or `0X`
is followed by a mantissa, otherwise decimal. -/
def number (cs : List Char) : Option (Subject × Nat) :=
  match cs with
  | '0' :: x :: r =>
    if x = 'x' ∨ x = 'X' then
      match hexNum r with
      | some h => some h
      | none => decNum cs
    else decNum cs
  | _ => decNum cs

/-- Do the first characters of `cs`, in lower case, spell `w`? -/
def startsLower (cs w : List Char) : Bool := (cs.take w.length).map Char.toLower == w

/-- `INF`, `INFINITY`, `NAN` or `NAN(n-char-sequence_opt)`, the longest at
the start of `cs`. -/
def special (cs : List Char) : Option (Subject × Nat) :=
  if startsLower cs ['i', 'n', 'f', 'i', 'n', 'i', 't', 'y'] then some (.inf, 8)
  else if startsLower cs ['i', 'n', 'f'] then some (.inf, 3)
  else if startsLower cs ['n', 'a', 'n'] then
    match cs.drop 3 with
    | '(' :: r =>
      match r.dropWhile isNChar with
      | ')' :: _ => some (.nan (some (r.takeWhile isNChar)), 5 + (r.takeWhile isNChar).length)
      | _ => some (.nan none, 3)
    | _ => some (.nan none, 3)
  else none

/-- The subject sequence at the start of `cs` (no white space skipped):
whether its sign is `-`, what it denotes, and its length. -/
def subject (cs : List Char) : Option (Bool × Subject × Nat) :=
  match sign cs with
  | (neg, k, r) =>
    match number r with
    | some (s, n) => some (neg, s, k + n)
    | none => (special r).map fun (s, n) => (neg, s, k + n)

/-- Skip leading white space and find the subject sequence; the length
returned counts the white space too (`endptr - nptr`). -/
def scan (cs : List Char) : Option (Bool × Subject × Nat) :=
  (subject (cs.dropWhile isSpace)).map fun (neg, s, n) => (neg, s, (cs.takeWhile isSpace).length + n)

end Scan

/-! ## The result -/

/-- The outcome of a `strtod`-family call: the returned value, the
floating-point exceptions raised, the characters consumed (`endptr - nptr`;
`0` when there is no subject sequence) and whether the call stores `ERANGE`
in `errno`.  When `erange` is `false` the call does not store to `errno`,
which keeps the value it had before the call. -/
structure Result (α : Type) where
  value : α
  flags : Flags
  consumed : Nat
  erange : Bool
deriving DecidableEq, Repr, Inhabited

/-- Apply `g` to the value. -/
def Result.map {α β : Type} (g : α → β) (r : Result α) : Result β :=
  ⟨g r.value, r.flags, r.consumed, r.erange⟩

/-- An octal digit. -/
def isOctDigit (c : Char) : Bool := '0' ≤ c && c ≤ '7'

/-- The value `strtoull(q, &end, 0)` returns when it reads the whole of the
n-char-sequence `q` (C11 7.22.1.4; `ULLONG_MAX = 2^64 - 1` when the value
is out of range), and `0` when it does not. -/
def payloadOf (q : List Char) : Nat :=
  let v : Option Nat :=
    match q with
    | '0' :: x :: r =>
      if x = 'x' ∨ x = 'X' then
        if r ≠ [] ∧ r.all isHexDigit then some (numeral 16 r) else none
      else if (x :: r).all isOctDigit then some (numeral 8 (x :: r)) else none
    | [] => none
    | q => if q.all isDecDigit then some (numeral 10 q) else none
  match v with
  | some n => min n (2 ^ 64 - 1)
  | none => 0

/-- `min (numeral b ds) c`, saturating at `c` after every digit, so that the
accumulator never exceeds `c · b + b`. -/
def numeralSat (b c : Nat) (ds : List Char) : Nat :=
  ds.foldl (fun acc ch => min (acc * b + digitValue ch) c) 0

private theorem foldl_sat (b c : Nat) (hb : 1 ≤ b) (ds : List Char) (acc : Nat) :
    ds.foldl (fun acc ch => min (acc * b + digitValue ch) c) (min acc c) =
      min (ds.foldl (fun acc ch => acc * b + digitValue ch) acc) c := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have h : min (min acc c * b + digitValue d) c = min (acc * b + digitValue d) c := by
      by_cases hac : acc ≤ c
      · rw [Nat.min_eq_left hac]
      · have h1 : c ≤ c * b := Nat.le_mul_of_pos_right c hb
        have h2 : c * b ≤ acc * b := Nat.mul_le_mul_right b (by lia)
        rw [Nat.min_eq_right (by lia : c ≤ acc), Nat.min_eq_right (by lia), Nat.min_eq_right (by lia)]
    rw [h, ih]

theorem numeralSat_eq (b c : Nat) (hb : 1 ≤ b) (ds : List Char) :
    numeralSat b c ds = min (numeral b ds) c := by
  have := foldl_sat b c hb ds 0
  rw [Nat.zero_min] at this
  exact this

/-- `payloadOf` with the integer saturated at `2^64 − 1` as it is read
(`numeralSat`), so a long payload costs linear work.  Every character is
still checked, so a trailing invalid one still gives `0`.  Compiled code
uses this (`payloadOf_eq_impl`). -/
def payloadOfImpl (q : List Char) : Nat :=
  match q with
  | '0' :: x :: r =>
    if x = 'x' ∨ x = 'X' then
      if r ≠ [] ∧ r.all isHexDigit then numeralSat 16 (2 ^ 64 - 1) r else 0
    else if (x :: r).all isOctDigit then numeralSat 8 (2 ^ 64 - 1) (x :: r) else 0
  | [] => 0
  | q => if q.all isDecDigit then numeralSat 10 (2 ^ 64 - 1) q else 0

@[csimp] theorem payloadOf_eq_impl : @payloadOf = @payloadOfImpl := by
  funext q
  unfold payloadOf payloadOfImpl
  split <;> (try split) <;> (try split) <;> simp_all [numeralSat_eq]

/-- The quiet NaN of `NAN` or `NAN(seq)` with sign `neg`: the payload of
`seq` (`payloadOf`) modulo `2^(p−1)` as the trailing significand field,
with the quiet bit set. -/
def nanBits (f : Format) (neg : Bool) (seq : Option (List Char)) : Bits f :=
  encode (Value.nan (f := f) neg (Value.quietBit f + (seq.map payloadOf).getD 0 % Value.quietBit f))

/-- The exact value of a number subject. -/
def numValue (k : Kind) (ds : List Char) (e : Int) : Rat :=
  (⟨k, numeral k.base ds, e, .double⟩ : CLiteral).value

/-- The value of a subject with sign `neg`, in format `f`, mode `rm`,
tininess rule `t`: a number is negated before it is rounded, and a zero
keeps its sign. -/
def convert (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) : Subject → Bits f × Flags
  | .num k ds e =>
    let q := numValue k ds e
    if q = 0 then (encode (Value.zero (f := f) neg), {})
    else roundBitsWith t f rm (if neg then -q else q)
  | .inf => (encode (Value.inf (f := f) neg), {})
  | .nan seq => (nanBits f neg seq, {})

/-- **`strtod` at format `f`**, in rounding mode `rm` with tininess rule
`t` (see the module documentation). -/
def toBits (t : Tininess) (f : Format) (rm : RoundingMode) (s : String) : Result (Bits f) :=
  match Scan.scan s.toList with
  | none => ⟨encode (Value.zero (f := f) false), {}, 0, false⟩
  | some (neg, subj, n) =>
    match convert t f rm neg subj with
    | (b, fl) => ⟨b, fl, n, fl.overflow || fl.underflow⟩

/-! ## The bounded implementation -/

/-- `convert` with bounded work: the magnitude is rounded by the digit
converter (`LitConv.DLit.toBits`, with tininess before rounding
`LitConv.DLit.toBitsBeforeFast`; both finish a decimal with the Clinger
fast path where it applies) in the mode with the directions exchanged
for a negative subject, then negated. -/
def convertImpl (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) : Subject → Bits f × Flags
  | .num k ds e =>
    let l : DLit := ⟨k, ds, e, .double⟩
    let rm' := if neg then rm.swapDir else rm
    let r := match t with
      | .afterRounding => LitConv.DLit.toBits f rm' l
      | .beforeRounding => LitConv.DLit.toBitsBeforeFast f rm' l
    (if neg then Spec.neg f r.1 else r.1, r.2)
  | .inf => (encode (Value.inf (f := f) neg), {})
  | .nan seq => (nanBits f neg seq, {})

/-- `toBits` with bounded work. -/
def toBitsImpl (t : Tininess) (f : Format) (rm : RoundingMode) (s : String) : Result (Bits f) :=
  match Scan.scan s.toList with
  | none => ⟨encode (Value.zero (f := f) false), {}, 0, false⟩
  | some (neg, subj, n) =>
    match convertImpl t f rm neg subj with
    | (b, fl) => ⟨b, fl, n, fl.overflow || fl.underflow⟩

/-! ### Rounding a negated value -/

section Neg

variable {f : Format}

private theorem roundToInt_not' (rm : RoundingMode) (n : Bool) (x : Rat) :
    roundToInt rm (!n) x = roundToInt rm.swapDir n x := by
  cases rm <;> cases n <;> simp [roundToInt, RoundingMode.swapDir]

private theorem overflowValue_not' (rm : RoundingMode) (n : Bool) :
    overflowValue f rm (!n) = (overflowValue f rm.swapDir n).flipSign := by
  cases rm <;> cases n <;> rfl

private theorem decide_neg_lt' {q : Rat} (hq : q ≠ 0) : decide (-q < 0) = !decide (q < 0) := by
  by_cases h : q < 0
  · have : ¬ (-q < 0) := by grind
    simp [h, this]
  · have : -q < 0 := by grind
    simp [h, this]

private theorem abs_neg'' (q : Rat) (hq : q ≠ 0) :
    (if decide (-q < 0) = true then - -q else -q) = (if decide (q < 0) = true then -q else q) := by
  rw [decide_neg_lt' hq, Rat.neg_neg]
  cases decide (q < 0) <;> rfl

private theorem isTinyWith_neg (t : Tininess) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) :
    isTinyWith t f rm (-q) = isTinyWith t f rm.swapDir q := by
  cases t
  · simp only [isTinyWith, isTinyBefore]
    by_cases h : q < 0
    · have h' : ¬ (-q < 0) := by grind
      simp only [h, h', ite_true, ite_false]
    · have h' : -q < 0 := by grind
      simp only [h, h', ite_true, ite_false, Rat.neg_neg]
  · simp only [isTinyWith, isTiny]
    rw [abs_neg'' q hq, decide_neg_lt' hq, roundToInt_not']

/-- Rounding commutes with negation, exchanging the directed modes, for
either tininess rule. -/
theorem roundWith_neg (t : Tininess) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) :
    roundWith t f rm (-q) = ((roundWith t f rm.swapDir q).1.flipSign, (roundWith t f rm.swapDir q).2) := by
  have hq' : -q ≠ 0 := by grind
  unfold IEEEFloat.roundWith
  rw [isTinyWith_neg t rm hq]
  simp only [hq, hq', ite_false]
  rw [abs_neg'' q hq, decide_neg_lt' hq, roundToInt_not', overflowValue_not']
  generalize decide (q < 0) = n
  generalize (if n = true then -q else q) = a
  generalize roundToInt rm.swapDir n (a / 2 ^ f.quantumExp (floorLog2 a)) = m
  split <;> (split <;> (try split) <;> rfl)

private theorem ofNat_two_pow_add' {w k : Nat} (hk : k + 1 = w) (T : Nat) :
    BitVec.ofNat w (2 ^ k + T) = BitVec.ofNat w T ^^^ BitVec.ofNat w (2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i = k
  · subst h; rw [Nat.testBit_two_pow_add_eq]; simp
  · rw [Nat.testBit_two_pow_add_gt (by lia)]; simp [Ne.symm h]

private theorem neg_ofFields (s : Bool) (be m : Nat) :
    Spec.neg f (Bits.ofFields s be m) = Bits.ofFields (!s) be m := by
  have hk : f.e + f.fracBits + 1 = f.width := by unfold Format.width; lia
  unfold Spec.neg Bits.ofFields Bits.signMask
  cases s
  · simp only [Bool.false_eq_true, ite_false, Nat.zero_add, Bool.not_false, ite_true]
    rw [Nat.add_assoc, ofNat_two_pow_add' hk]
  · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, Nat.zero_add]
    rw [Nat.add_assoc, ofNat_two_pow_add' hk, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Negating an encoding flips the sign of the value it encodes. -/
theorem neg_encode (v : Value f) : Spec.neg f (encode v) = encode v.flipSign := by
  cases v <;> (simp only [IEEEFloat.encode_eq_encodeFields, IEEEFloat.encodeFields, Value.flipSign]; exact neg_ofFields _ _ _)

/-- `roundBitsWith` of a negated nonzero value. -/
theorem roundBitsWith_neg (t : Tininess) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) :
    roundBitsWith t f rm (-q) =
      (Spec.neg f (roundBitsWith t f rm.swapDir q).1, (roundBitsWith t f rm.swapDir q).2) := by
  unfold roundBitsWith
  rw [roundWith_neg t rm hq, neg_encode]

end Neg

/-- The digit converters round the exact value. -/
private theorem dlit_round (t : Tininess) (f : Format) (rm : RoundingMode) (k : Kind) (ds : List Char)
    (e : Int) :
    (match t with
      | .afterRounding => LitConv.DLit.toBits f rm ⟨k, ds, e, .double⟩
      | .beforeRounding => LitConv.DLit.toBitsBeforeFast f rm ⟨k, ds, e, .double⟩) =
      roundBitsWith t f rm (numValue k ds e) := by
  cases t
  · rw [LitConv.DLit.toBitsBeforeFast_eq, LitConv.DLit.toBitsBefore_eq]; rfl
  · rw [IEEEFloat.DLit.toBits_eq]
    unfold CLiteral.toBits numValue CLiteral.value ofDecimal ofHex roundBits DLit.toCLiteral
    cases k <;> rfl

private theorem numValue_nonneg (k : Kind) (ds : List Char) (e : Int) : 0 ≤ numValue k ds e := by
  unfold numValue CLiteral.value
  cases k
  · exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (Rat.zpow_pos (by decide)))
  · exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (Rat.zpow_pos (by decide)))

theorem convert_eq_impl (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (s : Subject) :
    convert t f rm neg s = convertImpl t f rm neg s := by
  cases s with
  | inf => rfl
  | nan seq => rfl
  | num k ds e =>
    simp only [convert, convertImpl]
    rw [dlit_round]
    by_cases h0 : numValue k ds e = 0
    · simp only [h0, ite_true]
      have hz : roundBitsWith t f (if neg = true then rm.swapDir else rm) 0 =
          (encode (Value.zero (f := f) false), {}) := by
        unfold roundBitsWith roundWith; simp
      rw [hz]
      cases neg
      · rfl
      · simp only [ite_true]; rw [neg_encode]; rfl
    · simp only [h0, ite_false]
      cases neg
      · rfl
      · simp only [ite_true]; rw [roundBitsWith_neg t rm h0]

/-- Compiled code runs the bounded digit converters. -/
@[csimp] theorem toBits_eq_impl : @toBits = @toBitsImpl := by
  funext t f rm s
  unfold toBits toBitsImpl
  cases Scan.scan s.toList with
  | none => rfl
  | some x =>
    obtain ⟨neg, subj, n⟩ := x
    simp only [convert_eq_impl]

/-! ## The value -/

/-- **A negative number is negated before rounding** (C11 7.22.1.3p5): for a
nonzero value, the result is the rounding of the negative value, so
`-x` rounded upward is the negation of `x` rounded downward. -/
theorem convert_num (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (k : Kind)
    (ds : List Char) (e : Int) (h : numValue k ds e ≠ 0) :
    convert t f rm neg (.num k ds e) =
      roundBitsWith t f rm (if neg then -numValue k ds e else numValue k ds e) := by
  simp [convert, h]

/-- A zero keeps the sign of the subject sequence: `-0` gives `-0`. -/
theorem convert_zero (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (k : Kind)
    (ds : List Char) (e : Int) (h : numValue k ds e = 0) :
    convert t f rm neg (.num k ds e) = (encode (Value.zero (f := f) neg), {}) := by
  simp [convert, h]

/-- With no subject sequence, nothing is consumed and the result is `+0`. -/
theorem toBits_of_scan_none {t : Tininess} {f : Format} {rm : RoundingMode} {s : String}
    (h : Scan.scan s.toList = none) :
    toBits t f rm s = ⟨encode (Value.zero (f := f) false), {}, 0, false⟩ := by
  simp [toBits, h]

/-- `ERANGE` is stored exactly when overflow or underflow is raised. -/
theorem toBits_erange (t : Tininess) (f : Format) (rm : RoundingMode) (s : String) :
    (toBits t f rm s).erange = ((toBits t f rm s).flags.overflow || (toBits t f rm s).flags.underflow) := by
  unfold toBits
  cases Scan.scan s.toList with
  | none => rfl
  | some x => obtain ⟨neg, subj, n⟩ := x; rfl

end Strtod
end IEEEFloat
