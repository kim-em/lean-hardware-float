/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Digits
public import IEEEFloat.Ref.RoundCorrect

@[expose] public section

/-!
# `printf` floating-point conversions (C11 7.21.6.1)

`Printf.format h cs rm x` is the text the C conversion specification `cs`
(`%a`, `%A`, `%e`, `%E`, `%f`, `%F`, `%g`, `%G` with flags, field width and
precision) produces for the number `x` when the current rounding direction
is `rm`.  `h` is the layout of `%a`, which C leaves to the implementation.
The C views are `X86Float.C.formatDouble`, `formatFloat`,
`formatLongDouble` (`X86Float/C/Printf.lean`) and their AArch64
counterparts (`AArch64Float/C/Printf.lean`).

**Rounding** (7.21.6.1p8, p13, Annex F.5).  Every conversion is correctly
rounded in the mode `rm`: the digits are `roundQ rm neg N D`, the exact
quotient `N / D` rounded to an integer with `roundToInt` (`roundQ_def`),
where `N / D` is the magnitude scaled to the last digit printed and `neg`
the sign.  So a negative number rounds toward the opposite integer in the
directed modes, and in the nearest modes `%.0f` of `2.5` gives `2`.

**Conversions.**

* `%e`: `[-]d.ddde±dd`, one digit before the point and `P` after
  (default 6); the exponent has at least two digits.  Zero has exponent 0.
* `%f`: `[-]ddd.ddd`, `P` digits after the point (default 6).
* `%g`: with `P` the precision (default 6, `1` for `0`) and `X` the
  exponent `%e` would print at precision `P − 1`, `%f` at precision
  `P − 1 − X` if `P > X ≥ −4`, `%e` at precision `P − 1` otherwise; then,
  unless `#` is given, trailing zeros of the fraction are removed, and the
  point if no fraction is left.
* `%a`: `[-]0xh.hhhp±d`.  Without a precision the hexadecimal digits are
  exact, with trailing zeros removed.  With a precision `P` the number is
  rounded to `P` hexadecimal digits after the point, in the mode `rm`,
  from its exact value: a `Num` with more bits than the layout's digits
  hold gets more fraction digits, never fewer bits (`HexForm.parts`,
  `parts_exact`).
* The point is printed when a digit follows it, or always under `#`.
* Upper-case conversions print `0X`, `P`, `E` and the hexadecimal digits,
  `INF` and `NAN` in upper case.

**Flags and width** (7.21.6.1p6).  The sign is `-` when the sign bit is
set (negative zero and NaNs with the sign bit set included), otherwise `+`
under `+`, otherwise a space under ` `, otherwise nothing.  The result is
padded to the field width with spaces on the left, or on the right under
`-`; under `0` without `-`, a finite result is padded with zeros after the
sign and after `0x`.

**Implementation-defined choices.**

* **The leading digit of `%a`** (7.21.6.1p8: "the number of hexadecimal
  digits before the decimal-point character is nonzero for a normalized
  number and is otherwise unspecified").  `HexForm.ieee f`, for the formats
  with a hidden bit, prints a normal number of `f` as `0x1.…` with the
  trailing significand field in whole hexadecimal digits, a subnormal as
  `0x0.…p` with the smallest normal exponent, and zero as `0x0p+0`.  A
  binary32 argument of C's `printf` is a `double` (default argument
  promotion), so `float` uses `HexForm.ieee Format.binary64`.
  `HexForm.x87` prints the 64-bit significand of the x87 format as 16
  hexadecimal digits, the first holding the integer bit and three fraction
  bits (`1.0` is `0x8p-3`), a denormal with the exponent `-16385`.
  Rounding to a precision can carry into a new leading digit: `HexForm.ieee`
  keeps it (`%.0a` of `0x1.8p+0` is `0x2p+0`), `HexForm.x87` renormalises
  it (`%.0La` of `0xf.8p-3` is `0x1p+1`).
* **Infinities and NaNs** (7.21.6.1p8: "one of the styles `[-]inf` or
  `[-]infinity`" and "`[-]nan` or `[-]nan(n-char-sequence)`").  `inf` and
  `nan`, with no payload text.  The `0` flag does not apply to them: they
  are padded with spaces.
* `%a` of zero prints exponent `0`.  An exponent of `%a` has as many
  decimal digits as it needs.

These are the choices of glibc 2.34 on x86-64, observed as a black box
(tests/ORACLES.md).
-/

namespace IEEEFloat
namespace Printf

open Literal

/-! ## Conversion specifications -/

/-- The conversion specifier. -/
inductive Conv where
  | a | A | e | E | f | F | g | G
deriving DecidableEq, Repr, Inhabited

/-- Whether the specifier prints in upper case. -/
def Conv.upper : Conv → Bool
  | .A | .E | .F | .G => true
  | _ => false

/-- A conversion specification `%[flags][width][.precision]conv`. -/
structure ConvSpec where
  /-- `-`: left-justify within the field. -/
  minus : Bool := false
  /-- `+`: always print a sign. -/
  plus : Bool := false
  /-- ` `: print a space where there is no sign. -/
  space : Bool := false
  /-- `#`: the alternative form (always a point; `%g` keeps trailing zeros). -/
  alt : Bool := false
  /-- `0`: pad with leading zeros. -/
  zero : Bool := false
  /-- The minimum field width. -/
  width : Nat := 0
  /-- The precision; `none` when absent. -/
  prec : Option Nat := none
  /-- The conversion. -/
  conv : Conv := .g
deriving DecidableEq, Repr, Inhabited

/-- The specifier character. -/
def Conv.toChar : Conv → Char
  | .a => 'a' | .A => 'A' | .e => 'e' | .E => 'E' | .f => 'f' | .F => 'F' | .g => 'g' | .G => 'G'

/-- The specifier of a character. -/
def Conv.ofChar? : Char → Option Conv
  | 'a' => some .a | 'A' => some .A | 'e' => some .e | 'E' => some .E
  | 'f' => some .f | 'F' => some .F | 'g' => some .g | 'G' => some .G
  | _ => none

/-- The specification as text, `%`, the flags in the order `-+ #0`, the
width, the precision and the specifier; `length` goes before the
specifier (`"L"` for C's `long double`). -/
def ConvSpec.render (cs : ConvSpec) (length : String := "") : String :=
  "%" ++ (if cs.minus then "-" else "") ++ (if cs.plus then "+" else "") ++
    (if cs.space then " " else "") ++ (if cs.alt then "#" else "") ++ (if cs.zero then "0" else "") ++
    (if cs.width = 0 then "" else toString cs.width) ++
    (match cs.prec with | some p => "." ++ toString p | none => "") ++ length ++ cs.conv.toChar.toString

/-- Read a decimal number from the front of a character list. -/
def readNat (cs : List Char) : Nat × List Char :=
  let ds := cs.takeWhile Char.isDigit
  (ds.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0, cs.drop ds.length)

/-- Read the flags. -/
def readFlags (spec : ConvSpec) : List Char → ConvSpec × List Char
  | '-' :: r => readFlags { spec with minus := true } r
  | '+' :: r => readFlags { spec with plus := true } r
  | ' ' :: r => readFlags { spec with space := true } r
  | '#' :: r => readFlags { spec with alt := true } r
  | '0' :: r => readFlags { spec with zero := true } r
  | r => (spec, r)

/-- Parse a whole conversion specification `%[flags][width][.precision][l|L]conv`.
A `.` alone gives precision 0 (7.21.6.1p4).  The length modifier is
accepted and ignored: the C view chosen gives the argument type.  `*`
(width or precision from an argument) is not supported. -/
def ConvSpec.parse? (s : String) : Option ConvSpec :=
  match s.toList with
  | '%' :: r =>
    let (spec, r) := readFlags {} r
    let (w, r) := readNat r
    let (prec, r) := match r with
      | '.' :: r' => let (p, r'') := readNat r'; (some p, r'')
      | r' => (none, r')
    let r := match r with
      | 'l' :: r' => r' | 'L' :: r' => r' | r' => r'
    match r with
    | [c] => (Conv.ofChar? c).map fun conv => { spec with width := w, prec, conv }
    | _ => none
  | _ => none

/-! ## The argument -/

/-- What is printed: a finite number `(-1)^neg · m · 2^q`, an infinity or
a NaN, each with its sign bit. -/
inductive Num where
  | fin (neg : Bool) (m : Nat) (q : Int)
  | inf (neg : Bool)
  | nan (neg : Bool)
deriving DecidableEq, Repr, Inhabited

/-- The number an encoding denotes, read from its fields: the significand
`sig` (with the hidden bit for a normal number) and the exponent of its
last bit. -/
def Num.ofBits {f : Format} (b : Bits f) : Num :=
  if b.bexp = f.maxBExp then
    if b.frac = 0 then .inf b.sign else .nan b.sign
  else
    .fin b.sign (if b.bexp = 0 then b.frac else 2 ^ f.fracBits + b.frac)
      ((max b.bexp 1 : Nat) - (f.bias : Int) - f.fracBits)

/-- The rational value of a finite number. -/
def Num.toRat? : Num → Option Rat
  | .fin neg m q => some ((if neg then -1 else 1) * m * (2 : Rat) ^ q)
  | _ => none

/-! ## Rounding -/

/-- `N / D` rounded to an integer in the mode `rm`, for a number whose
sign is `neg` (`roundToInt`). -/
def roundQ (rm : RoundingMode) (neg : Bool) (N D : Nat) : Nat :=
  roundToInt rm neg ((N : Rat) / D)

/-- `roundQ` on natural numbers. -/
def roundQImpl (rm : RoundingMode) (neg : Bool) (N D : Nat) : Nat :=
  if D = 0 then 0 else (Ref.roundDiv rm neg N D).1

theorem roundToInt_zero (rm : RoundingMode) (neg : Bool) : roundToInt rm neg 0 = 0 := by
  have h := Ref.roundDiv_fst rm neg 0 1 (by decide)
  have e : ((0 : Nat) : Rat) / ((1 : Nat) : Rat) = 0 := by grind
  rw [e] at h; rw [← h]; cases rm <;> rfl

@[csimp] theorem roundQ_eq_impl : @roundQ = @roundQImpl := by
  funext rm neg N D
  unfold roundQ roundQImpl
  split
  · subst D
    have e : (N : Rat) / ((0 : Nat) : Rat) = 0 := by grind
    rw [e, roundToInt_zero]
  · rw [Ref.roundDiv_fst rm neg N D (by lia)]

/-! ## Digits -/

/-- `n` in base `b` (at least one digit), lower case; decimal through
`Nat.repr`. -/
def digitsOf (b n : Nat) : List Char :=
  if b = 10 then (Nat.repr n).toList else (digitsW b (numDigits b n) n).map digitChar

/-- The `w` lowest base-`b` digits of `n`, lower case. -/
def digitsPad (b w n : Nat) : List Char := (digitsW b w n).map digitChar

/-- The fraction part `.ddd`: the point when there are digits or `alt`. -/
def fracPart (alt : Bool) (ds : List Char) : List Char :=
  if ds.isEmpty && !alt then [] else '.' :: ds

/-- A signed exponent with at least `w` decimal digits. -/
def expDigits (w : Nat) (x : Int) : List Char :=
  (if x < 0 then '-' else '+') :: digitsPad 10 (max w (numDigits 10 x.natAbs)) x.natAbs

/-! ## `%e`, `%f`, `%g` -/

/-- `10^x · D ≤ N`, on natural numbers (`le10_iff`). -/
def le10 (N D : Nat) (x : Int) : Prop :=
  if 0 ≤ x then 10 ^ x.toNat * D ≤ N else D ≤ N * 10 ^ (-x).toNat

instance (N D : Nat) (x : Int) : Decidable (le10 N D x) := by unfold le10; infer_instance

/-- `⌊log₁₀ (N / D)⌋` for `N, D > 0`: the `X` with
`10^X · D ≤ N < 10^(X+1) · D` (`floorLog10_spec`), from the decimal
digit counts of `N` and `D`.  Compiled code runs `floorLog10Fast`. -/
def floorLog10 (N D : Nat) : Int :=
  let x : Int := (numDigits 10 N : Int) - numDigits 10 D
  if le10 N D x then x else x - 1

/-- Step from `x` towards `⌊log₁₀ (N / D)⌋`, at most `k` steps (`walk_eq`). -/
def walk (N D : Nat) : Nat → Int → Int
  | 0, x => x
  | k + 1, x =>
    if ¬ le10 N D x then walk N D k (x - 1) else if le10 N D (x + 1) then walk N D k (x + 1) else x

/-- `floorLog10` from an estimate by binary logarithms (`log₁₀ 2 ≈ 1233/4096`),
corrected by `walk`; it needs no digit count. -/
def floorLog10Fast (N D : Nat) : Int :=
  if N = 0 ∨ D = 0 then floorLog10 N D else
  walk N D (2 * (N + D) + 8) (((Nat.log2 N : Int) - Nat.log2 D) * 1233 / 4096)

/-! ### `floorLog10` -/

private theorem numDigits_bounds {n : Nat} (hn : 0 < n) :
    10 ^ (numDigits 10 n - 1) ≤ n ∧ n < 10 ^ numDigits 10 n := by
  have := numDigitsAux_spec (b := 10) (by decide) n n (Nat.le_refl _)
  refine ⟨?_, this.2.1⟩
  rcases this.2.2 with h | h
  · simp only [numDigits, h]; exact hn
  · exact h

private theorem numDigitsAux_le (b : Nat) : ∀ fuel n, numDigitsAux b fuel n ≤ fuel + 1
  | 0, _ => by simp [numDigitsAux]
  | fuel + 1, n => by
    have := numDigitsAux_le b fuel (n / b)
    simp only [numDigitsAux]; split <;> lia

private theorem ten_zpow_pos (k : Int) : (0 : Rat) < 10 ^ k := Rat.zpow_pos (by decide)

private theorem cast_ten_pow (k : Nat) : ((10 ^ k : Nat) : Rat) = (10 : Rat) ^ (k : Int) := by
  rw [Rat.zpow_natCast]; push_cast; rfl

private theorem zpow_split (x y : Int) : (10 : Rat) ^ (x + y) = 10 ^ x * 10 ^ y := Rat.zpow_add (by decide) x y

theorem le10_iff {N D : Nat} (x : Int) : le10 N D x ↔ (10 : Rat) ^ x * D ≤ N := by
  unfold le10
  split
  · rename_i hx0
    have : (10 : Rat) ^ x = ((10 ^ x.toNat : Nat) : Rat) := by
      rw [cast_ten_pow]; congr 1; lia
    rw [this]; constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  · rename_i hx0
    have e : (10 : Rat) ^ x * ((10 ^ (-x).toNat : Nat) : Rat) = 1 := by
      rw [cast_ten_pow, ← zpow_split]; have : x + (((-x).toNat : Nat) : Int) = 0 := by lia
      rw [this]; rfl
    have hp : (0 : Rat) < ((10 ^ (-x).toNat : Nat) : Rat) := by
      rw [cast_ten_pow]; exact ten_zpow_pos _
    constructor
    · intro h
      have h' : (D : Rat) ≤ N * ((10 ^ (-x).toNat : Nat) : Rat) := by exact_mod_cast h
      have := Rat.mul_le_mul_of_nonneg_left h' (Rat.le_of_lt (ten_zpow_pos x))
      calc (10 : Rat) ^ x * D ≤ 10 ^ x * (N * ((10 ^ (-x).toNat : Nat) : Rat)) := this
        _ = N * (10 ^ x * ((10 ^ (-x).toNat : Nat) : Rat)) := by grind
        _ = N := by rw [e, Rat.mul_one]
    · intro h
      have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hp)
      have h2 : ((10 ^ (-x).toNat : Nat) : Rat) * (10 ^ x * D) = D := by
        rw [← Rat.mul_assoc, Rat.mul_comm (((10 ^ (-x).toNat : Nat) : Rat)), e, Rat.one_mul]
      rw [h2, Rat.mul_comm] at this
      exact_mod_cast this

private theorem ten_zpow_le {x y : Int} (h : x ≤ y) : (10 : Rat) ^ x ≤ 10 ^ y := by
  have e : y = x + ((y - x).toNat : Nat) := by lia
  rw [e, zpow_split, ← cast_ten_pow]
  have h1 : (1 : Rat) ≤ ((10 ^ (y - x).toNat : Nat) : Rat) := by
    have : 1 ≤ 10 ^ (y - x).toNat := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast this
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (ten_zpow_pos x))
  rwa [Rat.mul_one] at this

/-- `floorLog10 N D` is `⌊log₁₀ (N / D)⌋`, as products. -/
theorem floorLog10_mul {N D : Nat} (hN : 0 < N) (hD : 0 < D) :
    (10 : Rat) ^ floorLog10 N D * D ≤ N ∧ (N : Rat) < (10 : Rat) ^ (floorLog10 N D + 1) * D := by
  obtain ⟨hN1, hN2⟩ := numDigits_bounds hN
  obtain ⟨hD1, hD2⟩ := numDigits_bounds hD
  have ha : 1 ≤ numDigits 10 N := numDigitsAux_spec (b := 10) (by decide) N N (Nat.le_refl _) |>.1
  have hb : 1 ≤ numDigits 10 D := numDigitsAux_spec (b := 10) (by decide) D D (Nat.le_refl _) |>.1
  unfold floorLog10
  generalize numDigits 10 N = a at *
  generalize numDigits 10 D = b at *
  have rN1 : (10 : Rat) ^ ((a : Int) - 1) ≤ N := by
    have : ((a : Int) - 1) = ((a - 1 : Nat) : Int) := by lia
    rw [this, ← cast_ten_pow]; exact_mod_cast hN1
  have rN2 : (N : Rat) < 10 ^ (a : Int) := by rw [← cast_ten_pow]; exact_mod_cast hN2
  have rD1 : (10 : Rat) ^ ((b : Int) - 1) ≤ D := by
    have : ((b : Int) - 1) = ((b - 1 : Nat) : Int) := by lia
    rw [this, ← cast_ten_pow]; exact_mod_cast hD1
  have rD2 : (D : Rat) < 10 ^ (b : Int) := by rw [← cast_ten_pow]; exact_mod_cast hD2
  generalize hx : (a : Int) - b = x
  have up : (N : Rat) < 10 ^ (x + 1) * D := by
    have h1 : (10 : Rat) ^ (a : Int) = 10 ^ (x + 1) * 10 ^ ((b : Int) - 1) := by
      rw [← zpow_split]; congr 1; lia
    have h2 : (10 : Rat) ^ (x + 1) * 10 ^ ((b : Int) - 1) ≤ 10 ^ (x + 1) * D :=
      Rat.mul_le_mul_of_nonneg_left rD1 (Rat.le_of_lt (ten_zpow_pos _))
    exact Std.lt_of_lt_of_le rN2 (h1 ▸ h2)
  have lo : (10 : Rat) ^ (x - 1) * D < N := by
    have h1 : (10 : Rat) ^ ((a : Int) - 1) = 10 ^ (x - 1) * 10 ^ (b : Int) := by
      rw [← zpow_split]; congr 1; lia
    have h2 : (10 : Rat) ^ (x - 1) * D < 10 ^ (x - 1) * 10 ^ (b : Int) :=
      Rat.mul_lt_mul_of_pos_left rD2 (ten_zpow_pos _)
    exact Std.lt_of_lt_of_le (h1 ▸ h2) rN1
  dsimp only
  by_cases hok : (10 : Rat) ^ x * D ≤ N
  · rw [ite_eq_left ((le10_iff x).2 hok)]
    exact ⟨hok, up⟩
  · rw [ite_eq_right (fun h => hok ((le10_iff x).1 h))]
    have : x - 1 + 1 = x := by lia
    rw [this]; exact ⟨Rat.le_of_lt lo, Rat.not_le.1 hok⟩

/-- `floorLog10 N D` is `⌊log₁₀ (N / D)⌋`. -/
theorem floorLog10_spec {N D : Nat} (hN : 0 < N) (hD : 0 < D) :
    (10 : Rat) ^ floorLog10 N D ≤ (N : Rat) / D ∧ (N : Rat) / D < (10 : Rat) ^ (floorLog10 N D + 1) := by
  have hDp : (0 : Rat) < D := by exact_mod_cast hD
  obtain ⟨h1, h2⟩ := floorLog10_mul hN hD
  exact ⟨Rat.not_lt.1 fun h' => Rat.not_le.2 ((Rat.div_lt_iff hDp).1 h') h1, (Rat.div_lt_iff hDp).2 h2⟩

/-- `walk` reaches `X = ⌊log₁₀ (N / D)⌋` from any `x` within `k` steps of it. -/
theorem walk_eq {N D : Nat} {X : Int}
    (hX : (10 : Rat) ^ X * D ≤ N ∧ (N : Rat) < 10 ^ (X + 1) * D) :
    ∀ (k : Nat) (x : Int), (X - x).natAbs ≤ k → walk N D k x = X := by
  intro k
  induction k with
  | zero => intro x h; simp only [walk]; lia
  | succ k ih =>
    intro x h
    simp only [walk]
    have hDp : (0 : Rat) ≤ D := by exact_mod_cast Nat.zero_le D
    by_cases hlt : X < x
    · have : ¬ le10 N D x := by
        rw [le10_iff]; intro h'
        have := Rat.mul_le_mul_of_nonneg_right (ten_zpow_le (show X + 1 ≤ x by lia)) hDp
        exact Rat.lt_irrefl (Std.lt_of_lt_of_le hX.2 (Std.le_trans this h'))
      rw [ite_eq_left this]; exact ih _ (by lia)
    · have h1 : le10 N D x := by
        rw [le10_iff]
        exact Std.le_trans (Rat.mul_le_mul_of_nonneg_right (ten_zpow_le (show x ≤ X by lia)) hDp) hX.1
      rw [ite_eq_right (fun h => h h1)]
      by_cases heq : x = X
      · subst heq
        have : ¬ le10 N D (x + 1) := by
          rw [le10_iff]; intro h'; exact Rat.lt_irrefl (Std.lt_of_lt_of_le hX.2 h')
        rw [ite_eq_right this]
      · have : le10 N D (x + 1) := by
          rw [le10_iff]
          exact Std.le_trans (Rat.mul_le_mul_of_nonneg_right (ten_zpow_le (show x + 1 ≤ X by lia)) hDp) hX.1
        rw [ite_eq_left this]; exact ih _ (by lia)

@[csimp] theorem floorLog10_eq_fast : @floorLog10 = @floorLog10Fast := by
  funext N D
  unfold floorLog10Fast
  split
  · rfl
  · rename_i h
    have hN : 0 < N := by lia
    have hD : 0 < D := by lia
    refine (walk_eq (floorLog10_mul hN hD) _ _ ?_).symm
    have b1 := numDigitsAux_le 10 N N
    have b2 := numDigitsAux_le 10 D D
    have l1 := Nat.log2_le_self N
    have l2 := Nat.log2_le_self D
    have hX : floorLog10 N D = (numDigits 10 N : Int) - numDigits 10 D ∨
        floorLog10 N D = (numDigits 10 N : Int) - numDigits 10 D - 1 := by
      unfold floorLog10; dsimp only; split
      · exact Or.inl rfl
      · exact Or.inr rfl
    unfold numDigits at hX
    lia

/-- `N / D · 10^s` as a numerator and denominator. -/
def scale10 (N D : Nat) (s : Int) : Nat × Nat :=
  if 0 ≤ s then (N * 10 ^ s.toNat, D) else (N, D * 10 ^ (-s).toNat)

/-- `%e` at precision `P` of `N / D`: the `P + 1` digits as a number in
`[10^P, 10^(P+1))` (0 for zero), and the decimal exponent. -/
def sciDigits (rm : RoundingMode) (neg : Bool) (N D P : Nat) : Nat × Int :=
  if N = 0 then (0, 0) else
  let X := floorLog10 N D
  let (n, d) := scale10 N D ((P : Int) - X)
  let R := roundQ rm neg n d
  if R = 10 ^ (P + 1) then (10 ^ P, X + 1) else (R, X)

/-- The body of `%e`: `d.ddde±dd`. -/
def sciBody (rm : RoundingMode) (neg alt : Bool) (N D P : Nat) : List Char :=
  let (R, X) := sciDigits rm neg N D P
  digitsOf 10 (R / 10 ^ P) ++ fracPart alt (digitsPad 10 P R) ++ 'e' :: expDigits 2 X

/-- The body of `%f`: `ddd.ddd`. -/
def fixedBody (rm : RoundingMode) (neg alt : Bool) (N D P : Nat) : List Char :=
  let R := roundQ rm neg (N * 10 ^ P) D
  digitsOf 10 (R / 10 ^ P) ++ fracPart alt (digitsPad 10 P R)

/-- `%g` without `#`: drop trailing zeros of the fraction, and the point
if nothing follows it.  The exponent part, if any, is kept. -/
def stripZeros (body : List Char) : List Char :=
  let mant := body.takeWhile (· != 'e')
  let ex := body.drop mant.length
  if mant.contains '.' then
    let m := (mant.reverse.dropWhile (· == '0')).reverse
    let m := if m.getLast? == some '.' then m.dropLast else m
    m ++ ex
  else body

/-- The body of `%g`. -/
def generalBody (rm : RoundingMode) (neg alt : Bool) (N D P : Nat) : List Char :=
  let P := if P = 0 then 1 else P
  let X := (sciDigits rm neg N D (P - 1)).2
  let body :=
    if X < P ∧ -4 ≤ X then fixedBody rm neg alt N D (P - 1 - X).toNat
    else sciBody rm neg alt N D (P - 1)
  if alt then body else stripZeros body

/-! ## `%a` -/

/-- The layout of `%a`: `M · 16^(-digits) · 2^E` with `M` of `digits`
fraction digits and a leading part of `lead` bits; the smallest normal
exponent `emin`; and whether a carry into a new leading digit is
renormalised. -/
structure HexForm where
  /-- Hexadecimal digits of the exact fraction. -/
  digits : Nat
  /-- Bits in the leading digit of a normal number: `1` (`0x1.…`) or `4`
  (`0x8.…` to `0xf.…`). -/
  lead : Nat
  /-- The smallest exponent of a normal number. -/
  emin : Int
  /-- Renormalise a carry out of the leading digit. -/
  renorm : Bool
deriving DecidableEq, Repr, Inhabited

/-- The `%a` layout of a format with a hidden bit: `0x1.…` for a normal
number, `0x0.…` with exponent `f.emin` for a subnormal. -/
def HexForm.ieee (f : Format) : HexForm := ⟨(f.fracBits + 3) / 4, 1, f.emin, false⟩

/-- The `%a` layout of the x87 format: the 64-bit significand as 16
hexadecimal digits. -/
def HexForm.x87 : HexForm := ⟨15, 4, -16382, true⟩

/-- `m · 2^s` for `s ≥ 0`, `m / 2^(-s)` otherwise. -/
def shift2 (m : Nat) (s : Int) : Nat := if 0 ≤ s then m * 2 ^ s.toNat else m / 2 ^ (-s).toNat

/-- `m · 2^q` as `M · 16^(-k) · 2^E` in the layout `h`: `(M, k, E)`, with
`k = h.digits` fraction digits, or more when `m · 2^q` has bits below the
last of them, so that `M` is always exact (`parts_exact`).  For the numbers
of the format `h` is for, `k = h.digits`. -/
def HexForm.parts (h : HexForm) (m : Nat) (q : Int) : Nat × Nat × Int :=
  if m = 0 then (0, h.digits, 0) else
  let e : Int := (Nat.log2 m : Int) + q
  let E : Int := (if h.emin ≤ e then e else h.emin) - ((h.lead : Int) - 1)
  let s : Int := q - E + 4 * h.digits
  let extra : Nat := ((-s).toNat + 3) / 4
  (m * 2 ^ (s + 4 * extra).toNat, h.digits + extra, E)

private theorem sixteen_zpow (n : Nat) : (16 : Rat) ^ (n : Int) = (2 : Rat) ^ ((4 * n : Nat) : Int) := by
  rw [Rat.zpow_natCast, Rat.zpow_natCast]
  have : ((16 ^ n : Nat) : Rat) = ((2 ^ (4 * n) : Nat) : Rat) := by rw [Nat.pow_mul]
  push_cast at this
  exact this

/-- `parts` loses nothing: `M · 2^E = m · 2^q · 16^k`. -/
theorem parts_exact (h : HexForm) (m : Nat) (q : Int) :
    ((h.parts m q).1 : Rat) * (2 : Rat) ^ (h.parts m q).2.2 =
      (m : Rat) * (2 : Rat) ^ q * (16 : Rat) ^ ((h.parts m q).2.1 : Int) := by
  unfold HexForm.parts
  split
  · rename_i hm; subst hm; simp
  · dsimp only
    generalize (if h.emin ≤ (Nat.log2 m : Int) + q then (Nat.log2 m : Int) + q else h.emin) -
      ((h.lead : Int) - 1) = E
    generalize hs : q - E + 4 * (h.digits : Int) = s
    generalize hx : ((-s).toNat + 3) / 4 = extra
    have hk : s + 4 * (extra : Int) ≥ 0 := by lia
    have e1 : ((m * 2 ^ (s + 4 * extra).toNat : Nat) : Rat) =
        (m : Rat) * (2 : Rat) ^ (((s + 4 * extra).toNat : Nat) : Int) := by
      rw [Rat.zpow_natCast]; push_cast; rfl
    rw [sixteen_zpow, e1, Rat.mul_assoc, Rat.mul_assoc, ← Rat.zpow_add (by decide),
      ← Rat.zpow_add (by decide)]
    congr 2
    lia

/-- The number of hexadecimal digits of the shortest exact fraction of
`M` with `k` fraction digits. -/
def hexFracLen (M : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if M % 16 = 0 then hexFracLen (M / 16) k else k + 1

/-- The body of `%a`: `0xh.hhhp±d`, the `0x` and the rest returned apart
so that zero padding can go between them. -/
def hexBody (h : HexForm) (rm : RoundingMode) (neg alt : Bool) (prec : Option Nat)
    (m : Nat) (q : Int) : List Char × List Char :=
  let (M, k, E) := h.parts m q
  let P := prec.getD (hexFracLen M k)
  let R := if k ≤ P then M * 16 ^ (P - k) else roundQ rm neg M (16 ^ (k - P))
  let (R, E) := if h.renorm ∧ 16 * 16 ^ P ≤ R then (R / 16, E + 4) else (R, E)
  (['0', 'x'], digitsOf 16 (R / 16 ^ P) ++ fracPart alt (digitsPad 16 P R) ++ 'p' :: expDigits 1 E)

/-! ## The conversion -/

/-- Pad `s` to `w` characters with `c` on the left. -/
def padLeft (w : Nat) (c : Char) (s : List Char) : List Char := List.replicate (w - s.length) c ++ s

/-- **The conversion** of `x` by the specification `cs` in the mode `rm`,
`%a` in the layout `h`. -/
def format (h : HexForm) (cs : ConvSpec) (rm : RoundingMode) (x : Num) : String :=
  let neg := match x with | .fin n _ _ | .inf n | .nan n => n
  let sgn : List Char := if neg then ['-'] else if cs.plus then ['+'] else if cs.space then [' '] else []
  let up := cs.conv.upper
  let (pre, body, finite) : List Char × List Char × Bool := match x with
    | .inf _ => ([], ['i', 'n', 'f'], false)
    | .nan _ => ([], ['n', 'a', 'n'], false)
    | .fin _ m q =>
      let N := shift2 m (max q 0)
      let D := 2 ^ (-q).toNat
      let P := cs.prec.getD 6
      match cs.conv with
      | .a | .A => let (p, b) := hexBody h rm neg cs.alt cs.prec m q; (p, b, true)
      | .e | .E => ([], sciBody rm neg cs.alt N D P, true)
      | .f | .F => ([], fixedBody rm neg cs.alt N D P, true)
      | .g | .G => ([], generalBody rm neg cs.alt N D P, true)
  let pre := sgn ++ pre
  let body := if up then body.map Char.toUpper else body
  let pre := if up then pre.map Char.toUpper else pre
  let len := pre.length + body.length
  let out :=
    if cs.minus then pre ++ body ++ List.replicate (cs.width - len) ' '
    else if cs.zero && finite then pre ++ List.replicate (cs.width - len) '0' ++ body
    else padLeft cs.width ' ' (pre ++ body)
  String.ofList out

/-- The conversion of an encoding of a format with a hidden bit, `%a` in
the layout `HexForm.ieee f`. -/
def formatBits (f : Format) (cs : ConvSpec) (rm : RoundingMode) (b : Bits f) : String :=
  format (HexForm.ieee f) cs rm (Num.ofBits b)

end Printf
end IEEEFloat
