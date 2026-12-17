/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Parse
public import IEEEFloat.Literal.ConvertCorrect
public import IEEEFloat.Theory.RoundBasic

@[expose] public section

/-!
# Bounded scan-and-convert

The parser (`parseCFloat`) returns the significand as one exact numeral,
which for a long constant is a big integer that grows with the number of
digits, although digits far below the rounding position only matter through
a sticky bit.  The string-to-bits converters (`Literal.parseToBits` at the
end of this module, and the x86 ones in `X86Float/Literal/API.lean`) are
*defined* from the parser and `ofDecimal` / `ofHex`, but compiled code runs
the bounded path below (through `@[csimp]` lemmas):

* `Parse.charsDs` is the parser with the significand left as its list of
  digit characters (`Parse.chars_eq_ds`: reading the digits as a numeral
  gives `Parse.chars`);
* `LitConv.decDigits` / `LitConv.hexDigits` convert a digit list and an
  exponent, building a big integer only from the digits that can affect the
  rounding, plus one sticky digit (`decDigits_eq`, `hexDigits_eq`).

## The bound

Let the digit list, without leading zeros, have `n` digits.

**Hexadecimal.**  The value is `m · 2^e` with `16^(n-1) ≤ m`, so its binade
`E` satisfies `E ≥ e + 4(n-1)`.  Every rounding decision in that binade (in
any mode, and the tininess test) lies on the grid `2^(E-p)·ℤ`
(`round_eq_of_cell`), and `2^(E-p)` is a multiple of `2^(e + 4r)` whenever
`4r ≤ 4(n-1) - p`.  So keeping the first `k = ⌊p/4⌋ + 2` digits (`4k ≥ p+5`)
and replacing the other `r = n - k` digits by one sticky bit (`2·hi + 1` at
exponent `e + 4r - 1`, or `hi` at `e + 4r` when they are all zero) does not
change the result.  This is independent of the exponent: at most 15 hex
digits (plus a sticky bit) for binary64 and 8 for binary32.

**Decimal.**  With `D = e + n` the value lies in `[10^(D-1), 10^D)`.

* If `D ≥ 1` and `3(D-1) ≥ emax + 1` it overflows (`10^(D-1) ≥ 8^(D-1)`); if
  `D ≤ 0` and `10^(-D) ≥ 2^(p - emin)` (first tested cheaply with
  `8^(-D)`) it is below half the smallest subnormal.  Neither builds a power
  that grows with the written exponent.
* Otherwise `D` is confined to `(-(p-emin)·log₁₀2, (emax+1)/3 + 1]`, and the
  lower bound `2^L ≤ 10^(D-1)` (`L = ⌊log₂ 10^(D-1)⌋`, or
  `-(⌊log₂ 10^(1-D)⌋ + 1)` for `D ≤ 0`) is computed exactly from a bounded
  power of ten.  As for `ofDecimal_fold`, every rounding boundary is then a
  multiple of `10^s` for `s = min 0 (L - p)`, so only the first
  `K = D - s` digits are kept and the rest become a sticky digit.

`K` is largest at the bottom of the range.  For binary64 that is
`D = -323` (`10^323 < 2^1075 ≤ 10^324`), where `L = -1077`, `s = -1130` and
`K = 807`: the kept significand has at most 807 digits plus the sticky digit,
and the exponent handed on is at least `-1131`.  For binary32 the worst case
is `D = -45`, `K = 132`.  Short significands (at most 19 digits) skip all of
this.  The final rounding is `ofDecimal` / `ofHex` of the reduced
significand, which compiled code runs as `ofDecimalFast` (Clinger, then the
exact quotient) and `ofHexImpl`.

The exponent is still read exactly (it is part of the input, and the short
cuts above make a huge one cheap).
-/

namespace IEEEFloat

open RatPow

open Grammar

/-- A parsed floating constant with its significand still a list of digit
characters (all the digits, integer and fraction part). -/
structure DLit where
  kind : Kind
  digits : List Char
  exp : Int
  type : CType
deriving Repr, Inhabited

/-- Read the digits as one numeral. -/
def DLit.toLiteral (l : DLit) : Literal := ⟨l.kind, numeral l.kind.base l.digits, l.exp, l.type⟩

namespace Parse

/-- `scanBody`, returning the digits instead of their value. -/
def scanBodyDs (b : Nat) (cs : List Char) : List Char × Nat × Nat × Bool × List Char :=
  let ip := cs.takeWhile (isDigit b)
  match cs.dropWhile (isDigit b) with
  | '.' :: r' =>
    let fp := r'.takeWhile (isDigit b)
    (ip ++ fp, ip.length, fp.length, true, r'.dropWhile (isDigit b))
  | r => (ip, ip.length, 0, false, r)

theorem scanBody_eq_ds (b : Nat) (cs : List Char) :
    scanBody b cs = (numeral b (scanBodyDs b cs).1, (scanBodyDs b cs).2) := by
  unfold scanBody scanBodyDs
  simp only [scanDigits_eq_scanDigitsFast, scanDigitsFast, numeralFast_eq, Nat.zero_mul, Nat.zero_add]
  generalize cs.dropWhile (isDigit b) = R
  rcases R with _ | ⟨c, r'⟩
  · rfl
  · by_cases hc : c = '.'
    · subst hc
      simp [numeral_append]
    · simp [hc]

/-- `decimal`, returning the digits. -/
def decimalDs (cs : List Char) : Except String (Kind × List Char × Int × List Char) :=
  match scanBodyDs 10 cs with
  | (ds, ni, nf, dot, r) =>
    if ni + nf = 0 then .error "expected a digit" else
    match scanExp ['e', 'E'] r with
    | some (x, r') => .ok (.decimal, ds, x - nf, r')
    | none =>
      if dot then .ok (.decimal, ds, -(nf : Int), r)
      else .error "a decimal floating constant needs a '.' or an exponent"

/-- `hex`, returning the digits. -/
def hexDs (cs : List Char) : Except String (Kind × List Char × Int × List Char) :=
  match scanBodyDs 16 cs with
  | (ds, ni, nf, _, r) =>
    if ni + nf = 0 then .error "expected a hexadecimal digit" else
    match scanExp ['p', 'P'] r with
    | some (x, r') => .ok (.hex, ds, x - 4 * (nf : Int), r')
    | none => .error "a hexadecimal floating constant needs a 'p' exponent"

/-- `core`, returning the digits. -/
def coreDs (cs : List Char) : Except String (Kind × List Char × Int × List Char) :=
  if isHexPrefix cs then hexDs (cs.drop 2) else decimalDs cs

/-- Read the digits of a `coreDs` result. -/
def readCore (x : Kind × List Char × Int × List Char) : Kind × Nat × Int × List Char :=
  (x.1, numeral x.1.base x.2.1, x.2.2)

theorem decimal_eq_ds (cs : List Char) : decimal cs = (decimalDs cs).map readCore := by
  unfold decimal decimalDs
  rw [scanBody_eq_ds]
  generalize scanBodyDs 10 cs = S
  obtain ⟨ds, ni, nf, dot, r⟩ := S
  simp only
  split
  · rfl
  · cases scanExp ['e', 'E'] r with
    | none => cases dot <;> rfl
    | some x => rfl

theorem hex_eq_ds (cs : List Char) : hex cs = (hexDs cs).map readCore := by
  unfold hex hexDs
  rw [scanBody_eq_ds]
  generalize scanBodyDs 16 cs = S
  obtain ⟨ds, ni, nf, dot, r⟩ := S
  simp only
  split
  · rfl
  · cases scanExp ['p', 'P'] r with
    | none => rfl
    | some x => rfl

theorem core_eq_ds (cs : List Char) : core cs = (coreDs cs).map readCore := by
  unfold core coreDs
  split
  · exact hex_eq_ds _
  · exact decimal_eq_ds _

/-- `chars`, returning the digits. -/
def charsDs (cs : List Char) : Except ParseError DLit :=
  match coreDs cs with
  | .error msg => .error (.syntax msg)
  | .ok (k, ds, e, r) => (scanSuffix r).map fun ty => ⟨k, ds, e, ty⟩

theorem chars_eq_ds (cs : List Char) : chars cs = (charsDs cs).map DLit.toLiteral := by
  unfold chars charsDs
  rw [core_eq_ds]
  cases coreDs cs with
  | error msg => rfl
  | ok x =>
    obtain ⟨k, ds, e, r⟩ := x
    simp only [Except.map, readCore]
    cases scanSuffix r <;> rfl

/-- `charsL`, returning the digits. -/
def charsDsL (cs : List Char) : Except ParseError DLit :=
  match coreDs cs with
  | .error msg => .error (.syntax msg)
  | .ok (k, ds, e, r) => (scanSuffixL r).map fun ty => ⟨k, ds, e, ty⟩

theorem charsL_eq_ds (cs : List Char) : charsL cs = (charsDsL cs).map DLit.toLiteral := by
  unfold charsL charsDsL
  rw [core_eq_ds]
  cases coreDs cs with
  | error msg => rfl
  | ok x =>
    obtain ⟨k, ds, e, r⟩ := x
    simp only [Except.map, readCore]
    cases scanSuffixL r <;> rfl

end Parse

/-- `parseCFloatL`, with the significand as digits. -/
def parseCFloatDsL (s : String) : Except ParseError DLit := Parse.charsDsL s.toList

/-- `parseSignedL`, with the significand as digits. -/
def parseSignedDsL (s : String) : Except ParseError (Bool × DLit) :=
  match Parse.scanSign s.toList with
  | (neg, r) => (Parse.charsDsL r).map (neg, ·)

theorem parseCFloatL_eq_ds (s : String) : parseCFloatL s = (parseCFloatDsL s).map DLit.toLiteral :=
  Parse.charsL_eq_ds _

theorem parseSignedL_eq_ds (s : String) :
    parseSignedL s = (parseSignedDsL s).map fun x => (x.1, x.2.toLiteral) := by
  unfold parseSignedL parseSignedDsL
  generalize Parse.scanSign s.toList = S
  obtain ⟨neg, r⟩ := S
  simp only
  rw [Parse.charsL_eq_ds]
  cases Parse.charsDsL r <;> rfl

/-- `parseCFloat`, with the significand as digits. -/
def parseCFloatDs (s : String) : Except ParseError DLit := Parse.charsDs s.toList

/-- `parseSigned`, with the significand as digits. -/
def parseSignedDs (s : String) : Except ParseError (Bool × DLit) :=
  match Parse.scanSign s.toList with
  | (neg, r) => (Parse.charsDs r).map (neg, ·)

theorem parseCFloat_eq_ds (s : String) : parseCFloat s = (parseCFloatDs s).map DLit.toLiteral :=
  Parse.chars_eq_ds _

theorem parseSigned_eq_ds (s : String) :
    parseSigned s = (parseSignedDs s).map fun x => (x.1, x.2.toLiteral) := by
  unfold parseSigned parseSignedDs
  generalize Parse.scanSign s.toList = S
  obtain ⟨neg, r⟩ := S
  simp only
  rw [Parse.chars_eq_ds]
  cases Parse.charsDs r <;> rfl

namespace LitConv

/-! ## Digit lists -/

/-- Drop leading zero digits. -/
def stripZeros (ds : List Char) : List Char := ds.dropWhile fun c => digitValue c == 0

theorem numeral_cons (b : Nat) (c : Char) (l : List Char) :
    numeral b (c :: l) = digitValue c * b ^ l.length + numeral b l := by
  rw [show c :: l = [c] ++ l from rfl, numeral_append]
  simp [numeral]

theorem numeral_stripZeros (b : Nat) (ds : List Char) : numeral b (stripZeros ds) = numeral b ds := by
  induction ds with
  | nil => rfl
  | cons c l ih =>
    unfold stripZeros at ih ⊢
    rw [List.dropWhile_cons]
    split
    · rename_i h
      rw [ih, numeral_cons, show digitValue c = 0 by simpa using h]; simp
    · rfl

theorem stripZeros_head (ds : List Char) :
    stripZeros ds = [] ∨ ∃ c l, stripZeros ds = c :: l ∧ digitValue c ≠ 0 := by
  induction ds with
  | nil => left; rfl
  | cons c l ih =>
    unfold stripZeros at ih ⊢
    rw [List.dropWhile_cons]
    split
    · exact ih
    · rename_i h
      right; exact ⟨c, l, rfl, by simpa using h⟩

theorem numeral_lt (b : Nat) (l : List Char) (h : ∀ c ∈ l, digitValue c < b) :
    numeral b l < b ^ l.length := by
  induction l with
  | nil => simp [numeral]
  | cons c l ih =>
    rw [numeral_cons, List.length_cons, Nat.pow_succ]
    have h1 := ih (fun x hx => h x (by simp [hx]))
    have h2 := h c (by simp)
    have : (digitValue c + 1) * b ^ l.length ≤ b ^ l.length * b := by
      rw [Nat.mul_comm (b ^ l.length)]; exact Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at this
    lia

theorem pow_le_numeral (b : Nat) {c : Char} {l : List Char} (hc : digitValue c ≠ 0) :
    b ^ l.length ≤ numeral b (c :: l) := by
  rw [numeral_cons]
  have : b ^ l.length ≤ digitValue c * b ^ l.length := Nat.le_mul_of_pos_left _ (by lia)
  lia

theorem numeral_eq_zero_iff (b : Nat) (hb : 0 < b) (l : List Char) :
    numeral b l = 0 ↔ ∀ c ∈ l, digitValue c = 0 := by
  induction l with
  | nil => simp [numeral]
  | cons c l ih =>
    rw [numeral_cons]
    have : 0 < b ^ l.length := Nat.pow_pos hb
    constructor
    · intro h x hx
      simp only [List.mem_cons] at hx
      have h1 : digitValue c * b ^ l.length = 0 := by lia
      rcases hx with rfl | hx
      · rcases Nat.mul_eq_zero.mp h1 with h | h
        · exact h
        · lia
      · exact ih.mp (by lia) x hx
    · intro h
      rw [h c (by simp), ih.mpr (fun x hx => h x (by simp [hx]))]; simp

/-- Splitting a digit list after `k` digits. -/
theorem numeral_take_drop (b : Nat) (l : List Char) (k : Nat) :
    numeral b l = numeral b (l.take k) * b ^ (l.length - k) + numeral b (l.drop k) := by
  conv => lhs; rw [← List.take_append_drop k l]
  rw [numeral_append, List.length_drop]

/-- The quotient and remainder of a digit split, given digit bounds. -/
theorem numeral_div_mod (b : Nat) (l : List Char) (k : Nat) (h : ∀ c ∈ l, digitValue c < b) :
    numeral b l / b ^ (l.length - k) = numeral b (l.take k) ∧
      numeral b l % b ^ (l.length - k) = numeral b (l.drop k) := by
  have hlt : numeral b (l.drop k) < b ^ (l.length - k) := by
    have := numeral_lt b (l.drop k) (fun c hc => h c (List.mem_of_mem_drop hc))
    rwa [List.length_drop] at this
  rw [numeral_take_drop b l k]
  have hpos : 0 < b ^ (l.length - k) := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-! ## Decimal -/

/-- A lower bound `2^L ≤ 10^(D-1)`, exact up to one binade. -/
def lowExp (D : Int) : Int :=
  if 0 < D then (Nat.log2 (10 ^ (D - 1).toNat) : Int) else -((Nat.log2 (10 ^ (1 - D).toNat) : Int) + 1)

theorem ten_pow_ne_zero (n : Nat) : 10 ^ n ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))

theorem two_zpow_lowExp_le (D : Int) : (2 : Rat) ^ lowExp D ≤ (10 : Rat) ^ (D - 1) := by
  unfold lowExp
  split
  · rw [show D - 1 = ((D - 1).toNat : Int) by lia, ten_zpow_natCast]
    exact (natCast_bounds_log2 (ten_pow_ne_zero _)).1
  · have hb := (natCast_bounds_log2 (ten_pow_ne_zero (1 - D).toNat)).2
    generalize Nat.log2 (10 ^ (1 - D).toNat) = a at hb
    have hP : (0 : Rat) < ((10 ^ (1 - D).toNat : Nat) : Rat) := by exact_mod_cast Nat.pow_pos (by decide)
    rw [show D - 1 = -(((1 - D).toNat : Nat) : Int) by lia, Rat.zpow_neg (10 : Rat), ten_zpow_natCast,
      show ((10 ^ (1 - D).toNat : Nat) : Rat)⁻¹ = 1 / ((10 ^ (1 - D).toNat : Nat) : Rat) by
        rw [Rat.div_def, Rat.one_mul], le_div_iff_mul_le hP]
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hb) (Rat.le_of_lt (two_zpow_pos (-((a : Int) + 1))))
    rw [← two_zpow_add, show -((a : Int) + 1) + ((a : Int) + 1) = 0 by lia] at this
    exact this

/-- Convert a decimal significand given as digits, folding the digits that
cannot affect the rounding into a sticky digit (see the module
documentation for the bound). -/
@[specialize] def decDigitsWith (conv : (f : Format) → RoundingMode → Nat → Int → Bits f × Flags)
    (f : Format) (rm : RoundingMode) (ds : List Char) (e : Int) : Bits f × Flags :=
  let ds := stripZeros ds
  let n := ds.length
  if n ≤ 19 ∨ ¬ f.WF ∨ ds.all (fun c => decide (digitValue c < 10)) = false then
    conv f rm (Parse.numeralFast 10 ds) e else
  let D : Int := e + n
  if 0 < D ∧ f.emax + 1 ≤ 3 * (D - 1) then overflowBits f rm else
  if D ≤ 0 ∧ (tinyShift f : Int) ≤ 3 * (-D) then tinyBits f rm else
  if D ≤ 0 ∧ 2 ^ tinyShift f ≤ 10 ^ (-D).toNat then tinyBits f rm else
  let K : Int := D - min 0 (lowExp D - f.p)
  if (n : Int) ≤ K then conv f rm (Parse.numeralFast 10 ds) e else
  let k := K.toNat
  let hi := Parse.numeralFast 10 (ds.take k)
  if (ds.drop k).all (fun c => digitValue c == 0) then conv f rm hi (e + (n - k : Nat))
  else conv f rm (10 * hi + 1) (e + (n - k : Nat) - 1)

/-- `decDigitsWith` with the specification `ofDecimal` as the final
conversion (compiled, through the core `@[csimp]`, as `ofDecimalImpl`). -/
def decDigits (f : Format) (rm : RoundingMode) (ds : List Char) (e : Int) : Bits f × Flags :=
  decDigitsWith ofDecimal f rm ds e

/-- Any final conversion equal to `ofDecimal` gives `decDigits`; an
architecture with a faster `ofDecimal` instantiates `decDigitsWith` with it
in code compiled after its `@[csimp]` lemma. -/
theorem decDigitsWith_eq {conv : (f : Format) → RoundingMode → Nat → Int → Bits f × Flags}
    (h : ∀ f rm m e, conv f rm m e = ofDecimal f rm m e) (f : Format) (rm : RoundingMode)
    (ds : List Char) (e : Int) : decDigitsWith conv f rm ds e = decDigits f rm ds e := by
  unfold decDigits decDigitsWith; simp only [h]

/-- The value of an `n`-digit significand is at least `10^(D-1)`. -/
theorem dec_lower {m n : Nat} (e : Int) (h : 10 ^ (n - 1) ≤ m) (hn : 1 ≤ n) :
    (10 : Rat) ^ (e + n - 1) ≤ (m : Rat) * (10 : Rat) ^ e := by
  rw [show e + (n : Int) - 1 = (((n - 1 : Nat) : Int)) + e by lia, ten_zpow_add, ten_zpow_natCast]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) (Rat.le_of_lt (ten_zpow_pos e))

/-- The tiny short cut: `m < 10^n`, `D = e + n ≤ 0` and `2^(p - emin) ≤ 10^(-D)`. -/
theorem dec_tiny (f : Format) (rm : RoundingMode) (hf : f.WF) {m n : Nat} {e : Int} (hm0 : m ≠ 0)
    (hup : m < 10 ^ n) (hD : e + n ≤ 0) (h : 2 ^ tinyShift f ≤ 10 ^ (-(e + n)).toNat) :
    ofDecimal f rm m e = tinyBits f rm := by
  have he : e = -((n + (-(e + n)).toNat : Nat) : Int) := by lia
  have hlt : m * 2 ^ tinyShift f < 10 ^ (n + (-(e + n)).toNat) := by
    rw [Nat.pow_add]
    calc m * 2 ^ tinyShift f < 10 ^ n * 2 ^ tinyShift f := Nat.mul_lt_mul_of_pos_right hup (Nat.two_pow_pos _)
      _ ≤ 10 ^ n * 10 ^ (-(e + n)).toNat := Nat.mul_le_mul_left _ h
  rw [he]
  exact ofDecimal_of_tiny f rm hf hm0 (tiny_of_nat hf hlt)

theorem decDigits_eq (f : Format) (rm : RoundingMode) (ds : List Char) (e : Int) :
    decDigits f rm ds e = ofDecimal f rm (numeral 10 ds) e := by
  rw [← numeral_stripZeros 10 ds]
  have hh := stripZeros_head ds
  unfold decDigits decDigitsWith
  simp only [Parse.numeralFast_eq]
  generalize stripZeros ds = l at hh
  split
  · rfl
  rename_i hsmall
  simp only [not_or, Classical.not_not, Bool.not_eq_false, Nat.not_le] at hsmall
  obtain ⟨hn19, hf, hall⟩ := hsmall
  have hdig : ∀ c ∈ l, digitValue c < 10 := fun c hc => by simpa using List.all_eq_true.mp hall c hc
  have hlead : 10 ^ (l.length - 1) ≤ numeral 10 l := by
    rcases hh with h | ⟨c, l', rfl, hc⟩
    · subst h; simp at hn19
    · simpa using pow_le_numeral 10 (l := l') hc
  have hup : numeral 10 l < 10 ^ l.length := numeral_lt 10 l hdig
  have hn1 : 1 ≤ l.length := by lia
  have hm0 : numeral 10 l ≠ 0 := by
    have := Nat.pow_pos (n := l.length - 1) (show 0 < 10 by decide); lia
  have hlow := dec_lower e hlead hn1
  split
  · -- overflow
    rename_i hov
    obtain ⟨hD, hov⟩ := hov
    refine (ofDecimal_of_huge f rm ?_).symm
    obtain ⟨j, hj⟩ : ∃ j : Nat, (j : Int) = e + l.length - 1 := ⟨(e + l.length - 1).toNat, by lia⟩
    apply Rat.le_trans (two_zpow_le_two_zpow (show f.emax + 1 ≤ ((3 * j : Nat) : Int) by lia))
    rw [two_zpow_natCast]
    rw [← hj, ten_zpow_natCast] at hlow
    exact Rat.le_trans (Rat.natCast_le_natCast.mpr (eight_pow_le_ten_pow j)) hlow
  split
  · -- tiny, cheap estimate
    rename_i hti
    obtain ⟨hD, hti⟩ := hti
    refine (dec_tiny f rm hf hm0 hup hD ?_).symm
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) (eight_pow_le_ten_pow _)
  split
  · -- tiny, exact test
    rename_i hti
    exact (dec_tiny f rm hf hm0 hup hti.1 hti.2).symm
  split
  · rfl
  rename_i hnK
  generalize hk : (e + (l.length : Int) - min 0 (lowExp (e + l.length) - f.p)).toNat = k
  have hs : e + ((l.length - k : Nat) : Int) ≤ min 0 (lowExp (e + l.length) - f.p) := by lia
  obtain ⟨t, ht⟩ : ∃ t : Nat, e = -(t : Int) := ⟨(-e).toNat, by lia⟩
  have hrt : l.length - k ≤ t := by lia
  have hdm := numeral_div_mod 10 l k hdig
  have hlow' : (2 : Rat) ^ (((l.length - k : Nat) : Int) - t + f.p) ≤ (numeral 10 l : Rat) * (10 : Rat) ^ (-(t : Int)) := by
    rw [← ht]
    refine Rat.le_trans (two_zpow_le_two_zpow (show _ ≤ lowExp (e + l.length) by lia)) ?_
    refine Rat.le_trans (two_zpow_lowExp_le _) hlow
  split
  · rename_i hz
    have hlo : numeral 10 l % 10 ^ (l.length - k) = 0 := by
      rw [hdm.2]
      exact (numeral_eq_zero_iff 10 (by decide) _).mpr (fun c hc => by simpa using List.all_eq_true.mp hz c hc)
    rw [ht, ofDecimal_drop_zeros f rm hlo, hdm.1]
    congr 1; lia
  · rename_i hz
    have hlo : numeral 10 l % 10 ^ (l.length - k) ≠ 0 := by
      rw [hdm.2]; intro h0; apply hz
      exact List.all_eq_true.mpr (fun c hc => by simpa using (numeral_eq_zero_iff 10 (by decide) _).mp h0 c hc)
    rw [ht, ofDecimal_fold f rm hf hrt hlow' hlo, hdm.1]
    congr 1; lia

/-! ## Hexadecimal -/

/-- Two positive values in the same cell `(hi·J, (hi+1)·J)·2^w`, where the
rounding grid `2^(E-p)` of the first one's binade is a whole number `G` of
cells, round the same way. -/
theorem round_eq_of_nat_cell (f : Format) (rm : RoundingMode) (hp : 1 ≤ f.p) {A₁ A₂ hi J G : Nat}
    {w E : Int} (hG : 0 < G)
    (hgrid : (2 : Rat) ^ (E - f.p) = ((G * J : Nat) : Rat) * (2 : Rat) ^ w)
    (hE1 : (2 : Rat) ^ E ≤ (A₁ : Rat) * (2 : Rat) ^ w) (hE2 : (A₁ : Rat) * (2 : Rat) ^ w < (2 : Rat) ^ (E + 1))
    (h1 : hi * J < A₁) (h1' : A₁ < (hi + 1) * J) (h2 : hi * J < A₂) (h2' : A₂ < (hi + 1) * J) :
    round f rm ((A₁ : Rat) * (2 : Rat) ^ w) = round f rm ((A₂ : Rat) * (2 : Rat) ^ w) := by
  have n1 : (hi / G) * G ≤ hi := Nat.div_mul_le_self hi G
  have n2 : hi + 1 ≤ (hi / G + 1) * G := by
    have := Nat.div_add_mod hi G; have := Nat.mod_lt hi hG
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; lia
  have hW := two_zpow_pos w
  have cast_lt : ∀ X Y : Nat, X < Y → (X : Rat) * (2 : Rat) ^ w < (Y : Rat) * (2 : Rat) ^ w :=
    fun X Y h => (Rat.mul_lt_mul_right hW).mpr (Rat.natCast_lt_natCast.mpr h)
  have cell : ∀ A : Nat, hi * J < A → A < (hi + 1) * J →
      ((hi / G : Nat) : Rat) * (2 : Rat) ^ (E - f.p) < (A : Rat) * (2 : Rat) ^ w ∧
        (A : Rat) * (2 : Rat) ^ w < (((hi / G : Nat) : Rat) + 1) * (2 : Rat) ^ (E - f.p) := by
    intro A hl hu
    rw [hgrid, ← Rat.mul_assoc, ← Rat.natCast_mul,
      show (((hi / G : Nat) : Rat) + 1) = ((hi / G + 1 : Nat) : Rat) by rw [Rat.natCast_add]; rfl,
      ← Rat.mul_assoc, ← Rat.natCast_mul]
    constructor
    · apply cast_lt
      have := Nat.mul_le_mul_right J n1
      rw [Nat.mul_assoc] at this; lia
    · apply cast_lt
      have := Nat.mul_le_mul_right J n2
      rw [Nat.mul_assoc] at this; lia
  obtain ⟨c1l, c1u⟩ := cell A₁ h1 h1'
  obtain ⟨c2l, c2u⟩ := cell A₂ h2 h2'
  rw [round_pos f rm, round_pos f rm ((A₂ : Rat) * _)]
  exact round_eq_of_cell f rm false hp hE1 hE2 c1l c1u c2l c2u

/-- Dropping trailing zero bits is exact. -/
theorem ofHex_drop_zeros (f : Format) (rm : RoundingMode) {m c : Nat} (e : Int) (h : m % 2 ^ c = 0) :
    ofHex f rm m e = ofHex f rm (m / 2 ^ c) (e + c) := by
  unfold ofHex
  have hm : m = m / 2 ^ c * 2 ^ c := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)).symm
  conv => lhs; rw [hm]
  rw [Rat.natCast_mul, ← two_zpow_natCast, Rat.mul_assoc, ← two_zpow_add, Int.add_comm (c : Int)]

/-- Replacing nonzero bits below `2^c` by one sticky bit one position lower
does not change the rounding when `m ≥ 2^(c+p)`. -/
theorem ofHex_fold (f : Format) (rm : RoundingMode) (hf : f.WF) {m c : Nat} (e : Int)
    (hm : 2 ^ (c + f.p) ≤ m) (h : m % 2 ^ c ≠ 0) :
    ofHex f rm m e = ofHex f rm (2 * (m / 2 ^ c) + 1) (e + c - 1) := by
  have hp := WF.one_le_p hf
  unfold ofHex; simp only [roundBits_def]
  have hm0 : m ≠ 0 := by have := Nat.two_pow_pos (c + f.p); lia
  -- both values in units of `2^(e-1)`
  have r1 : (m : Rat) * (2 : Rat) ^ e = ((2 * m : Nat) : Rat) * (2 : Rat) ^ (e - 1) := by
    have h2 := two_zpow_add 1 (e - 1)
    rw [show (1 : Int) + (e - 1) = e by lia, Rat.zpow_one] at h2
    rw [h2, Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl, ← Rat.mul_assoc, Rat.mul_comm (m : Rat) 2]
  have r2 : ((2 * (m / 2 ^ c) + 1 : Nat) : Rat) * (2 : Rat) ^ (e + c - 1) =
      (((2 * (m / 2 ^ c) + 1) * 2 ^ c : Nat) : Rat) * (2 : Rat) ^ (e - 1) := by
    rw [Rat.natCast_mul (2 * (m / 2 ^ c) + 1), ← two_zpow_natCast, Rat.mul_assoc, ← two_zpow_add,
      show (c : Int) + (e - 1) = e + c - 1 by lia]
  rw [r1, r2]
  have ha : 0 < ((2 * m : Nat) : Rat) * (2 : Rat) ^ (e - 1) := by
    rw [← r1]; exact Rat.mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm0) (two_zpow_pos e)
  obtain ⟨l1, l2⟩ := floorLog2_spec ha
  generalize floorLog2 (((2 * m : Nat) : Rat) * (2 : Rat) ^ (e - 1)) = E at l1 l2
  have hcE : (c : Int) + f.p + e ≤ E := by
    have : (2 : Rat) ^ ((c : Int) + f.p + e) ≤ ((2 * m : Nat) : Rat) * (2 : Rat) ^ (e - 1) := by
      rw [← r1, show (c : Int) + f.p + e = ((c + f.p : Nat) : Int) + e by lia, two_zpow_add,
        two_zpow_natCast]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hm) (Rat.le_of_lt (two_zpow_pos e))
    have := two_zpow_lt_two_zpow_iff.mp (Std.lt_of_le_of_lt this l2); lia
  have hgrid : (2 : Rat) ^ (E - f.p) =
      ((2 ^ (E - f.p - c - e).toNat * 2 ^ (c + 1) : Nat) : Rat) * (2 : Rat) ^ (e - 1) := by
    rw [Rat.natCast_mul, ← two_zpow_natCast, ← two_zpow_natCast, ← two_zpow_add, ← two_zpow_add]
    congr 1; lia
  have hq := Nat.div_add_mod m (2 ^ c)
  have hr := Nat.mod_lt m (Nat.two_pow_pos c)
  have hc2 : 2 ^ (c + 1) = 2 ^ c * 2 := by rw [Nat.pow_succ]
  have key := round_eq_of_nat_cell f rm hp (hi := m / 2 ^ c)
    (A₂ := (2 * (m / 2 ^ c) + 1) * 2 ^ c) (Nat.two_pow_pos _) hgrid l1 l2 ?_ ?_ ?_ ?_
  · rw [key]
  all_goals
    rw [hc2]
    have := Nat.two_pow_pos c
    generalize m / 2 ^ c = q at *
    generalize 2 ^ c = P at *
    grind

/-- Convert a hexadecimal significand given as digits, keeping
`⌊p/4⌋ + 2` digits and a sticky bit (see the module documentation). -/
def hexDigits (f : Format) (rm : RoundingMode) (ds : List Char) (e : Int) : Bits f × Flags :=
  let ds := stripZeros ds
  let n := ds.length
  let k := f.p / 4 + 2
  if n ≤ k ∨ ¬ f.WF ∨ ds.all (fun c => decide (digitValue c < 16)) = false then
    ofHex f rm (Parse.numeralFast 16 ds) e else
  let hi := Parse.numeralFast 16 (ds.take k)
  if (ds.drop k).all (fun c => digitValue c == 0) then ofHex f rm hi (e + 4 * ((n - k : Nat) : Int))
  else ofHex f rm (2 * hi + 1) (e + 4 * ((n - k : Nat) : Int) - 1)

theorem hexDigits_eq (f : Format) (rm : RoundingMode) (ds : List Char) (e : Int) :
    hexDigits f rm ds e = ofHex f rm (numeral 16 ds) e := by
  rw [← numeral_stripZeros 16 ds]
  have hh := stripZeros_head ds
  unfold hexDigits
  simp only [Parse.numeralFast_eq]
  generalize stripZeros ds = l at hh
  split
  · rfl
  rename_i hsmall
  simp only [not_or, Classical.not_not, Bool.not_eq_false, Nat.not_le] at hsmall
  obtain ⟨hnk, hf, hall⟩ := hsmall
  have hdig : ∀ c ∈ l, digitValue c < 16 := fun c hc => by simpa using List.all_eq_true.mp hall c hc
  have hlead : 16 ^ (l.length - 1) ≤ numeral 16 l := by
    rcases hh with h | ⟨c, l', rfl, hc⟩
    · subst h; simp at hnk
    · simpa using pow_le_numeral 16 (l := l') hc
  have hdm := numeral_div_mod 16 l (f.p / 4 + 2) hdig
  have h16 : ∀ j, 16 ^ j = 2 ^ (4 * j) := fun j => by rw [Nat.pow_mul]
  rw [h16] at hdm hlead
  have hm : 2 ^ (4 * (l.length - (f.p / 4 + 2)) + f.p) ≤ numeral 16 l :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hlead
  split
  · rename_i hz
    have hlo : numeral 16 l % 2 ^ (4 * (l.length - (f.p / 4 + 2))) = 0 := by
      rw [hdm.2]
      exact (numeral_eq_zero_iff 16 (by decide) _).mpr (fun c hc => by simpa using List.all_eq_true.mp hz c hc)
    rw [ofHex_drop_zeros f rm e hlo, hdm.1]
    congr 1; try lia
  · rename_i hz
    have hlo : numeral 16 l % 2 ^ (4 * (l.length - (f.p / 4 + 2))) ≠ 0 := by
      rw [hdm.2]; intro h0; apply hz
      exact List.all_eq_true.mpr (fun c hc => by simpa using (numeral_eq_zero_iff 16 (by decide) _).mp h0 c hc)
    rw [ofHex_fold f rm hf e hm hlo, hdm.1]
    congr 1; try lia

/-! ## Literals -/

/-- Round a digit-form literal: `Literal.toBits` with bounded work. -/
def DLit.toBits (f : Format) (rm : RoundingMode) (l : DLit) : Bits f × Flags :=
  match l.kind with
  | .decimal => decDigits f rm l.digits l.exp
  | .hex => hexDigits f rm l.digits l.exp

/-- `DLit.toBits` with `conv` as the final decimal conversion. -/
@[inline] def DLit.toBitsWith (conv : (f : Format) → RoundingMode → Nat → Int → Bits f × Flags)
    (f : Format) (rm : RoundingMode) (l : DLit) : Bits f × Flags :=
  match l.kind with
  | .decimal => decDigitsWith conv f rm l.digits l.exp
  | .hex => hexDigits f rm l.digits l.exp

theorem DLit.toBitsWith_eq {conv : (f : Format) → RoundingMode → Nat → Int → Bits f × Flags}
    (h : ∀ f rm m e, conv f rm m e = ofDecimal f rm m e) (f : Format) (rm : RoundingMode)
    (l : DLit) : DLit.toBitsWith conv f rm l = DLit.toBits f rm l := by
  unfold DLit.toBitsWith DLit.toBits; rw [decDigitsWith_eq h]

end LitConv

theorem DLit.toBits_eq (f : Format) (rm : RoundingMode) (l : DLit) :
    LitConv.DLit.toBits f rm l = l.toLiteral.toBits f rm := by
  obtain ⟨k, ds, e, ty⟩ := l
  cases k
  · exact LitConv.decDigits_eq f rm ds e
  · exact LitConv.hexDigits_eq f rm ds e

/-! ## String to bits -/

namespace Literal

/-- Parse a C11 floating constant and round it to the format `f` in mode
`rm` (the suffix is parsed but not checked: the caller chooses the format).
Defined from the exact parser and `Literal.toBits`; compiled code runs the
bounded scan-and-convert `parseToBitsImpl` (`parseToBits_eq_impl`), so a long
significand is never read into one big integer and a huge exponent is
cheap. -/
def parseToBits (f : Format) (rm : RoundingMode) (s : String) : Except ParseError (Bits f × Flags) := do
  let l ← parseCFloat s
  pure (l.toBits f rm)

/-- `parseToBits` with bounded work. -/
def parseToBitsImpl (f : Format) (rm : RoundingMode) (s : String) :
    Except ParseError (Bits f × Flags) := do
  let l ← parseCFloatDs s
  pure (LitConv.DLit.toBits f rm l)

@[csimp] theorem parseToBits_eq_impl : @parseToBits = @parseToBitsImpl := by
  funext f rm s
  unfold parseToBits parseToBitsImpl
  rw [parseCFloat_eq_ds]
  cases parseCFloatDs s with
  | error e => rfl
  | ok l =>
    simp only [DLit.toBits_eq]
    rfl

end Literal

end IEEEFloat
