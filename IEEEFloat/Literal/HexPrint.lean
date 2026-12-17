/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Digits
public import IEEEFloat.Literal.Value
public import IEEEFloat.Theory.RoundInterval

@[expose] public section

/-!
# Exact hexadecimal printing

`toHexString f b` prints every bit pattern; `parseHexOutput f` reads the
printed forms back, and `parseHexOutput f (toHexString f b) = some b` for
every `b` (`parseHexOutput_toHexString`).

**Output grammar** (`s` is an optional leading `-`, the sign bit):

* normal: `s0x1.HHHp±D`, or `s0x1p±D` when the trailing significand is
  zero.  `HHH` is the trailing significand field, left-aligned to a whole
  number of hex digits (`⌈(p-1)/4⌉` of them, as C's `%a` does for binary32
  promoted to binary64) with trailing zero digits removed; `D` is the
  unbiased exponent in decimal, always with a sign;
* subnormal: `s0x0.HHHp±D` with `D = emin` (e.g. `0x0.0000000000001p-1022`
  for the smallest binary64 subnormal);
* zero: `s0x0p+0`;
* infinity: `sinf`;
* NaN: `sqnan:0xP` or `ssnan:0xP` — quiet or signalling, and `P` the
  payload (the trailing significand without the quiet bit) in hex without
  leading zeros (`0` for zero).  The default NaN of x86 is `-qnan:0x0`.

Hex digits are lower case.  The exact value of a finite output is
`(lead + 0.HHH₁₆) · 2^D` (`HexNum.magnitude`), with the sign: it equals
`toRat? b` (`toRat?_eq_hexNum_value`), and reading it back as a C literal
(round the magnitude to nearest-even, apply the sign) gives back exactly
`b`, including `-0` (`readSigned_toHexNum`).

With `suffix := true`, finite outputs end in C's `f` (for binary32).  The
round trip through the public C parser `F64/F32.ofSignedLiteral?` is in
`IEEEFloat/Literal/Bridge.lean`.
-/

namespace IEEEFloat
namespace Literal

open RoundInterval

/-! ## Hex-float syntax -/

/-- The syntax of a finite hex-float output: sign, leading digit, fraction
digits and binary exponent. -/
structure HexNum where
  neg : Bool
  lead : Nat
  frac : List Nat
  exp : Int
deriving DecidableEq, Repr

/-- The exact magnitude `(lead + 0.frac₁₆) · 2^exp`. -/
def HexNum.magnitude (h : HexNum) : Rat :=
  ((h.lead : Rat) + (ofDigits 16 h.frac : Rat) / ((16 ^ h.frac.length : Nat) : Rat)) *
    (2 : Rat) ^ h.exp

/-- The exact signed value. -/
def HexNum.value (h : HexNum) : Rat := if h.neg then -h.magnitude else h.magnitude

/-- A binary exponent: sign (always written) and decimal digits. -/
def expChars (e : Int) : List Char := (if e < 0 then '-' else '+') :: natChars 10 e.natAbs

def HexNum.render (h : HexNum) : List Char :=
  (if h.neg then ['-'] else []) ++ ['0', 'x', digitChar h.lead] ++
    (if h.frac = [] then [] else '.' :: h.frac.map digitChar) ++ 'p' :: expChars h.exp

/-- Nonempty decimal digits making up the whole input. -/
def parseNatDigits (cs : List Char) : Option Nat :=
  let s := spanDigits 10 cs
  if s.1 ≠ [] ∧ s.2 = [] then some (ofDigits 10 s.1) else none

/-- `+D` or `-D`. -/
def parseExp : List Char → Option Int
  | c :: r =>
    if c = '+' then (parseNatDigits r).map (fun n => (n : Int))
    else if c = '-' then (parseNatDigits r).map (fun n => -(n : Int))
    else none
  | [] => none

def parseAfterFrac (neg : Bool) (lead : Nat) (ds : List Nat) : List Char → Option HexNum
  | c :: r => if c = 'p' then (parseExp r).map (fun e => ⟨neg, lead, ds, e⟩) else none
  | [] => none

def parseAfterLead (neg : Bool) (lead : Nat) : List Char → Option HexNum
  | c :: r =>
    if c = '.' then
      let s := spanDigits 16 r
      if s.1 = [] then none else parseAfterFrac neg lead s.1 s.2
    else if c = 'p' then (parseExp r).map (fun e => ⟨neg, lead, [], e⟩)
    else none
  | [] => none

def parseHexBody (neg : Bool) : List Char → Option HexNum
  | c0 :: c1 :: c :: rest =>
    if c0 = '0' ∧ c1 = 'x' then
      match charVal 16 c with
      | some lead => parseAfterLead neg lead rest
      | none => none
    else none
  | _ => none

/-- Parse `[-]0xH[.HHH]p±D`. -/
def parseHexNum : List Char → Option HexNum
  | c :: cs => if c = '-' then parseHexBody true cs else parseHexBody false (c :: cs)
  | [] => none

theorem parseNatDigits_natChars (n : Nat) : parseNatDigits (natChars 10 n) = some n := by
  unfold parseNatDigits natChars
  rw [← List.append_nil (List.map digitChar _),
    spanDigits_map (by decide) _ (digitsW_lt (by decide) _ _) [] trivial]
  have hl := length_digitsW 10 (numDigits 10 n) n
  have h1 := numDigits_pos (b := 10) (by decide) n
  have hne : digitsW 10 (numDigits 10 n) n ≠ [] := by
    intro h; rw [h] at hl; simp at hl; lia
  simp [hne, ofDigits_natChars_aux (b := 10) (by decide)]

theorem parseExp_expChars (e : Int) : parseExp (expChars e) = some e := by
  by_cases h : e < 0
  · simp only [expChars, h, ite_true, parseExp]
    simp only [parseNatDigits_natChars]
    simp; lia
  · simp only [expChars, h, ite_false, parseExp]
    simp only [parseNatDigits_natChars]
    simp; lia

theorem noDigitStart_p (r : List Char) : NoDigitStart 16 ('p' :: r) := by
  show charVal 16 'p' = none
  decide

theorem parseHexNum_render (h : HexNum) (hl : h.lead < 16) (hd : ∀ d ∈ h.frac, d < 16) :
    parseHexNum h.render = some h := by
  obtain ⟨neg, lead, frac, exp⟩ := h
  simp only at hl hd
  have body : parseHexBody neg (['0', 'x', digitChar lead] ++
      (if frac = [] then [] else '.' :: frac.map digitChar) ++ 'p' :: expChars exp) =
      some ⟨neg, lead, frac, exp⟩ := by
    simp only [List.cons_append, List.nil_append, parseHexBody]
    simp only [and_self, ite_true, charVal_digitChar (by decide : 16 ≤ 16) hl]
    split
    · rename_i h; subst h
      simp [parseAfterLead, parseExp_expChars]
    · rename_i h
      simp only [List.append_assoc, List.cons_append, parseAfterLead, ite_true]
      rw [spanDigits_map (by decide) _ hd _ (noDigitStart_p _)]
      simp [h, parseAfterFrac, parseExp_expChars]
  unfold HexNum.render
  cases neg
  · simp only [Bool.false_eq_true, ite_false, List.nil_append]
    rw [← body]
    simp only [List.cons_append, parseHexNum]
    simp
  · simp only [ite_true]
    simp only [List.cons_append, List.nil_append, parseHexNum, ite_true]
    simpa using body

/-! ## Printing finite values -/

/-- Number of hex digits of the trailing significand: `⌈(p-1)/4⌉`. -/
def hexWidth (f : Format) : Nat := (f.fracBits + 3) / 4

/-- Left shift aligning the trailing significand to whole hex digits. -/
def hexShift (f : Format) : Nat := 4 * hexWidth f - f.fracBits

/-- Remove up to `k` trailing zero hex digits: `strip16 k D = (D', n)` with
`D = D' · 16^(k-n)`. -/
def strip16 : Nat → Nat → Nat × Nat
  | 0, D => (D, 0)
  | k + 1, D => if D % 16 = 0 then strip16 k (D / 16) else (D, k + 1)

theorem strip16_spec (k D : Nat) :
    (strip16 k D).2 ≤ k ∧ (strip16 k D).1 * 16 ^ (k - (strip16 k D).2) = D ∧
      (D < 16 ^ k → (strip16 k D).1 < 16 ^ (strip16 k D).2) := by
  induction k generalizing D with
  | zero => simp [strip16]
  | succ k ih =>
    unfold strip16
    split
    · rename_i h
      obtain ⟨a1, a2, a3⟩ := ih (D / 16)
      refine ⟨by lia, ?_, fun hD => a3 ?_⟩
      · rw [show k + 1 - (strip16 k (D / 16)).2 = (k - (strip16 k (D / 16)).2) + 1 by lia,
          Nat.pow_succ, ← Nat.mul_assoc, a2]
        lia
      · rw [Nat.pow_succ] at hD; lia
    · simp

/-- The hex-float syntax of a finite bit pattern. -/
def toHexNum {f : Format} (b : Bits f) : HexNum :=
  let r := strip16 (hexWidth f) (b.frac * 2 ^ hexShift f)
  { neg := b.sign
    lead := if b.bexp = 0 then 0 else 1
    frac := digitsW 16 r.2 r.1
    exp := if b.bexp = 0 then (if b.frac = 0 then 0 else f.emin) else (b.bexp : Int) - f.bias }

theorem natCast_div_eq_iff {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / b = (c : Rat) / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := (natCast_div_le_iff hb hd).mp (Rat.le_iff_lt_or_eq.mpr (Or.inr h))
    have h2 := (natCast_div_le_iff hd hb).mp (Rat.le_iff_lt_or_eq.mpr (Or.inr h.symm))
    exact Nat.le_antisymm h1 h2
  · intro h
    apply Rat.le_antisymm
    · exact (natCast_div_le_iff hb hd).mpr (Nat.le_of_eq h)
    · exact (natCast_div_le_iff hd hb).mpr (Nat.le_of_eq h.symm)

/-- The fraction part of the printed significand is `frac / 2^(p-1)`. -/
theorem toHexNum_frac_value {f : Format} (b : Bits f) :
    (ofDigits 16 (toHexNum b).frac : Rat) / ((16 ^ (toHexNum b).frac.length : Nat) : Rat) =
      (b.frac : Rat) / ((2 ^ f.fracBits : Nat) : Rat) := by
  simp only [toHexNum]
  obtain ⟨a1, a2, a3⟩ := strip16_spec (hexWidth f) (b.frac * 2 ^ hexShift f)
  generalize strip16 (hexWidth f) (b.frac * 2 ^ hexShift f) = r at a1 a2 a3
  obtain ⟨D, n⟩ := r
  simp only at a1 a2 a3 ⊢
  have hw : 4 * hexWidth f = f.fracBits + hexShift f := by unfold hexShift hexWidth; lia
  have h16 : ∀ k, 16 ^ k = 2 ^ (4 * k) := fun k => by rw [Nat.pow_mul]
  have hlt : b.frac * 2 ^ hexShift f < 16 ^ hexWidth f := by
    rw [h16, hw, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (Bits.frac_lt b) (Nat.le_refl _) (Nat.two_pow_pos _)
  have hD := a3 hlt
  rw [length_digitsW, ofDigits_digitsW, Nat.mod_eq_of_lt hD,
    natCast_div_eq_iff (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)]
  -- D · 2^F = frac · 16^n, from D · 16^(w-n) = frac · 2^shift
  have e1 : D * 2 ^ f.fracBits * 16 ^ hexWidth f * 2 ^ hexShift f =
      b.frac * 16 ^ n * 16 ^ hexWidth f * 2 ^ hexShift f := by
    have : 16 ^ hexWidth f = 16 ^ (hexWidth f - n) * 16 ^ n := by
      rw [← Nat.pow_add]; congr 1; lia
    calc D * 2 ^ f.fracBits * 16 ^ hexWidth f * 2 ^ hexShift f
        = D * 16 ^ (hexWidth f - n) * 16 ^ n * (2 ^ f.fracBits * 2 ^ hexShift f) := by
          rw [this]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = b.frac * 2 ^ hexShift f * 16 ^ n * 2 ^ (4 * hexWidth f) := by
          rw [a2, hw, Nat.pow_add]
      _ = b.frac * 16 ^ n * 16 ^ hexWidth f * 2 ^ hexShift f := by
          rw [← h16]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hp1 := Nat.pow_pos (n := hexWidth f) (show 0 < 16 by decide)
  have hp2 := Nat.two_pow_pos (hexShift f)
  exact Nat.eq_of_mul_eq_mul_right hp1 (Nat.eq_of_mul_eq_mul_right hp2 e1)

theorem decode_of_finite {f : Format} {b : Bits f} (h : b.bexp ≠ f.maxBExp) :
    decode b = .finite b.sign b.bexp b.frac := by
  simp [decode_eq_decodeFields, decodeFields, h]

/-- The printed magnitude is the exact magnitude of `b`. -/
theorem toHexNum_magnitude {f : Format} (b : Bits f) (hfin : b.bexp ≠ f.maxBExp) :
    (toHexNum b).magnitude = ((decode b).sig : Rat) * 2 ^ (decode b).qexp := by
  unfold HexNum.magnitude
  rw [toHexNum_frac_value, decode_of_finite hfin]
  simp only [toHexNum, Value.sig, Value.qexp]
  have hP : (0 : Rat) < ((2 ^ f.fracBits : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos _)
  have hP' := Rat.ne_of_gt hP
  by_cases h0 : b.bexp = 0
  · simp only [h0, ite_true]
    by_cases hm : b.frac = 0
    · simp [hm, Rat.div_def]; exact Rat.add_zero 0
    · simp only [hm, ite_false, Nat.zero_max]
      have e := two_zpow_add_nat (f.emin - f.fracBits) f.fracBits
      rw [show f.emin - (f.fracBits : Int) + (f.fracBits : Nat) = f.emin by lia] at e
      rw [e, show ((1 : Nat) : Int) - f.bias - f.fracBits = f.emin - f.fracBits from rfl]
      generalize (2 : Rat) ^ (f.emin - f.fracBits) = X
      generalize ((2 ^ f.fracBits : Nat) : Rat) = P at hP hP' ⊢
      grind
  · simp only [h0, ite_false]
    have e := two_zpow_add_nat ((b.bexp : Int) - f.bias - f.fracBits) f.fracBits
    rw [show (b.bexp : Int) - f.bias - f.fracBits + (f.fracBits : Nat) = (b.bexp : Int) - f.bias
      by lia] at e
    rw [e, show ((max b.bexp 1 : Nat) : Int) = b.bexp by lia, Rat.natCast_add]
    generalize (2 : Rat) ^ ((b.bexp : Int) - f.bias - f.fracBits) = X
    generalize ((2 ^ f.fracBits : Nat) : Rat) = P at hP hP' ⊢
    grind

/-- **Exactness.** The exact value of the printed hex float is the value of
`b`. -/
theorem toRat?_eq_hexNum_value {f : Format} (b : Bits f) (hfin : b.bexp ≠ f.maxBExp) :
    b.toRat? = some (toHexNum b).value := by
  unfold Bits.toRat? HexNum.value
  rw [toHexNum_magnitude b hfin]
  rw [decode_of_finite hfin]
  simp only [Value.toRat?, Value.signRat, toHexNum]
  by_cases hs : b.sign = true <;> simp [hs] <;> grind

/-- Reading the exact magnitude of a finite `b` with its sign gives back
`b`: rounding a representable value is exact, and `-0` comes back as `-0`
because the sign is applied after rounding. -/
theorem readSigned_exact {f : Format} (hf : f.WF) (b : Bits f) (hfin : b.bexp ≠ f.maxBExp) :
    readSigned f b.sign (((decode b).sig : Rat) * 2 ^ (decode b).qexp) = b := by
  have hv := decode_valid b
  rw [decode_of_finite hfin] at hv ⊢
  have hsig : (Value.finite b.sign b.bexp b.frac : Value f).sig =
      (Value.finite false b.bexp b.frac : Value f).sig := rfl
  have hq : (Value.finite b.sign b.bexp b.frac : Value f).qexp =
      (Value.finite false b.bexp b.frac : Value f).qexp := rfl
  unfold readSigned
  rw [hsig, hq, roundBits_exact hf hv.1 hv.2]
  have hb : b = encode (Value.finite b.sign b.bexp b.frac : Value f) := by
    rw [← decode_of_finite hfin, encode_decode]
  cases hs : b.sign
  · simp only [Bool.false_eq_true, ite_false]; rw [hs] at hb; exact hb.symm
  · simp only [ite_true]
    rw [← encode_negate (v := (Value.finite false b.bexp b.frac : Value f)) hv]
    rw [hs] at hb; exact hb.symm

/-- **Round trip through the exact value.**  Reading the printed hex float
(nearest-even rounding of the magnitude, then the sign) gives `b`. -/
theorem readSigned_toHexNum {f : Format} (hf : f.WF) (b : Bits f) (hfin : b.bexp ≠ f.maxBExp) :
    readSigned f (toHexNum b).neg (toHexNum b).magnitude = b := by
  rw [toHexNum_magnitude b hfin]
  exact readSigned_exact hf b hfin

/-- For nonzero finite `b`, rounding the signed exact value of the printed
hex float gives `b`. -/
theorem roundBits_toHexNum_value {f : Format} (hf : f.WF) (b : Bits f) (hfin : b.bexp ≠ f.maxBExp)
    (hnz : b.bexp ≠ 0 ∨ b.frac ≠ 0) :
    (roundBits f .nearestEven (toHexNum b).value).1 = b := by
  have hm : (toHexNum b).magnitude ≠ 0 := by
    rw [toHexNum_magnitude b hfin, decode_of_finite hfin]
    intro h
    rcases Rat.mul_eq_zero.mp h with h | h
    · have : (Value.finite b.sign b.bexp b.frac : Value f).sig = 0 := by
        have := Rat.natCast_inj.mp (h.trans (by rfl : (0 : Rat) = ((0 : Nat) : Rat)))
        exact this
      simp only [Value.sig] at this
      have hP := Nat.two_pow_pos f.fracBits
      split at this
      · lia
      · lia
    · exact Rat.ne_of_gt (RatPow.two_zpow_pos _) h
  have := readSigned_toHexNum hf b hfin
  unfold readSigned at this
  unfold HexNum.value
  split
  · rename_i hneg
    rw [roundBits_ne_neg hf hm]
    simpa [hneg] using this
  · rename_i hneg
    simpa [hneg] using this

/-! ## Infinities and NaNs -/

def infChars : List Char := ['i', 'n', 'f']
def qnanChars : List Char := ['q', 'n', 'a', 'n', ':', '0', 'x']
def snanChars : List Char := ['s', 'n', 'a', 'n', ':', '0', 'x']

/-- The printed form of any bit pattern, as characters. -/
def toHexChars {f : Format} (b : Bits f) : List Char :=
  if b.bexp = f.maxBExp then
    (if b.sign then ['-'] else []) ++
      (if b.frac = 0 then infChars
       else (if b.frac / Value.quietBit f = 1 then qnanChars else snanChars) ++
         natChars 16 (b.frac % Value.quietBit f))
  else (toHexNum b).render

/-- The C suffix `f`, appended to finite outputs when `suffix` is set. -/
def hexSuffixChars {f : Format} (b : Bits f) (suffix : Bool) : List Char :=
  if suffix ∧ b.bexp ≠ f.maxBExp then ['f'] else []

/-- Exact hexadecimal printing of a bit pattern (see the module
documentation for the grammar).  `suffix` appends C's `f` to finite
outputs (meant for binary32, so that the output is a C `float` constant);
infinities and NaNs are never suffixed. -/
def toHexString (f : Format) (b : Bits f) (suffix : Bool := false) : String :=
  String.ofList (toHexChars b ++ hexSuffixChars b suffix)

theorem hexSuffixChars_false {f : Format} (b : Bits f) : hexSuffixChars b false = [] := by
  simp [hexSuffixChars]

/-- Bits from a parsed finite hex float, if it is in the output grammar:
the leading digit is `1` (normal, biased exponent in range) or `0`
(subnormal with exponent `emin`, or zero with exponent `0`), and the
fraction digits encode a trailing significand. -/
def hexNumToBits (f : Format) (h : HexNum) : Option (Bits f) :=
  let n := h.frac.length
  let A := ofDigits 16 h.frac * 16 ^ (hexWidth f - n)
  if n ≤ hexWidth f ∧ A % 2 ^ hexShift f = 0 ∧ A / 2 ^ hexShift f < 2 ^ f.fracBits then
    let m := A / 2 ^ hexShift f
    if h.lead = 1 then
      if 1 ≤ h.exp + f.bias ∧ h.exp + f.bias < f.maxBExp then
        some (Bits.ofFields h.neg (h.exp + f.bias).toNat m)
      else none
    else if h.lead = 0 then
      if (m = 0 ∧ h.exp = 0) ∨ (m ≠ 0 ∧ h.exp = f.emin) then some (Bits.ofFields h.neg 0 m)
      else none
    else none
  else none

/-- A NaN payload: hex digits making up the rest of the input. -/
def parseNaN (f : Format) (neg quiet : Bool) (cs : List Char) : Option (Bits f) :=
  let s := spanDigits 16 cs
  if s.1 ≠ [] ∧ s.2 = [] then
    let pl := ofDigits 16 s.1
    if pl < Value.quietBit f ∧ (quiet ∨ pl ≠ 0) then
      some (Bits.ofFields neg f.maxBExp ((if quiet then Value.quietBit f else 0) + pl))
    else none
  else none

/-- `inf`, `qnan:0x…` and `snan:0x…` after the sign. -/
def parseSpecial (f : Format) (neg : Bool) (body : List Char) : Option (Bits f) :=
  if body = infChars then some (Bits.ofFields neg f.maxBExp 0)
  else if body.take 7 = qnanChars then parseNaN f neg true (body.drop 7)
  else if body.take 7 = snanChars then parseNaN f neg false (body.drop 7)
  else none

/-- Split off a leading `-`. -/
def splitSign (cs : List Char) : Bool × List Char :=
  match cs with
  | c :: r => if c = '-' then (true, r) else (false, c :: r)
  | [] => (false, [])

def parseHexChars (f : Format) (cs : List Char) : Option (Bits f) :=
  match parseSpecial f (splitSign cs).1 (splitSign cs).2 with
  | some b => some b
  | none => (parseHexNum cs).bind (hexNumToBits f)

/-- Parse the output of `toHexString`. -/
def parseHexOutput (f : Format) (s : String) : Option (Bits f) := parseHexChars f s.toList

theorem hexNumToBits_toHexNum {f : Format} (hf : f.WF) (b : Bits f) (hfin : b.bexp ≠ f.maxBExp) :
    hexNumToBits f (toHexNum b) = some b := by
  have hbl : b.bexp < f.maxBExp := by
    have := Bits.bexp_lt b; have := Bijection.maxBExp_lt f
    unfold Format.maxBExp at *; lia
  obtain ⟨a1, a2, a3⟩ := strip16_spec (hexWidth f) (b.frac * 2 ^ hexShift f)
  have hw : 4 * hexWidth f = f.fracBits + hexShift f := by unfold hexShift hexWidth; lia
  have hlt : b.frac * 2 ^ hexShift f < 16 ^ hexWidth f := by
    rw [show 16 ^ hexWidth f = 2 ^ (4 * hexWidth f) by rw [Nat.pow_mul], hw, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (Bits.frac_lt b) (Nat.le_refl _) (Nat.two_pow_pos _)
  have hD := a3 hlt
  have hfr := Bits.frac_lt b
  unfold hexNumToBits toHexNum
  simp only [length_digitsW, ofDigits_digitsW, Nat.mod_eq_of_lt hD, a2, a1, true_and]
  have hs := Nat.two_pow_pos (hexShift f)
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ hs]
  simp only [hfr, and_self, ite_true]
  have hb : b = Bits.ofFields b.sign b.bexp b.frac := (Bits.ofFields_fields b).symm
  by_cases h0 : b.bexp = 0
  · simp only [h0, ite_true, show (0 : Nat) ≠ 1 by decide, ite_false]
    rw [h0] at hb
    by_cases hm : b.frac = 0
    · simp [hm]; rw [hm] at hb; exact hb.symm
    · simp [hm]; exact hb.symm
  · simp only [h0, ite_false, ite_true]
    have : (b.bexp : Int) - f.bias + f.bias = b.bexp := by lia
    rw [this]
    simp only [show 1 ≤ (b.bexp : Int) by lia, show (b.bexp : Int) < f.maxBExp by lia,
      and_self, ite_true, Int.toNat_natCast]
    exact congrArg some hb.symm

theorem toHexNum_lead_lt {f : Format} (b : Bits f) : (toHexNum b).lead < 16 := by
  simp only [toHexNum]; split <;> lia

theorem toHexNum_frac_lt {f : Format} (b : Bits f) : ∀ d ∈ (toHexNum b).frac, d < 16 :=
  digitsW_lt (by decide) _ _

theorem toHexNum_render_eq {f : Format} (b : Bits f) :
    ∃ rest, (toHexNum b).render = (if b.sign then ['-'] else []) ++ '0' :: 'x' :: rest := by
  unfold HexNum.render
  refine ⟨digitChar (toHexNum b).lead :: ((if (toHexNum b).frac = [] then [] else
    '.' :: (toHexNum b).frac.map digitChar) ++ 'p' :: expChars (toHexNum b).exp), ?_⟩
  have : (toHexNum b).neg = b.sign := rfl
  rw [this]
  cases b.sign <;> simp

theorem splitSign_signed (neg : Bool) (c : Char) (r : List Char) (hc : c ≠ '-') :
    splitSign ((if neg then ['-'] else []) ++ c :: r) = (neg, c :: r) := by
  cases neg <;> simp [splitSign, hc]

theorem parseSpecial_hex {f : Format} (neg : Bool) (rest : List Char) :
    parseSpecial f neg ('0' :: 'x' :: rest) = none := by
  simp [parseSpecial, infChars, qnanChars, snanChars]

theorem parseSpecial_inf {f : Format} (neg : Bool) :
    parseSpecial f neg infChars = some (Bits.ofFields neg f.maxBExp 0) := by
  simp [parseSpecial]

theorem parseSpecial_qnan {f : Format} (neg : Bool) (x : List Char) :
    parseSpecial f neg (qnanChars ++ x) = parseNaN f neg true x := by
  simp [parseSpecial, infChars, qnanChars]

theorem parseSpecial_snan {f : Format} (neg : Bool) (x : List Char) :
    parseSpecial f neg (snanChars ++ x) = parseNaN f neg false x := by
  simp [parseSpecial, infChars, qnanChars, snanChars]

theorem parseHexChars_render {f : Format} (hf : f.WF) (b : Bits f) (hfin : b.bexp ≠ f.maxBExp) :
    parseHexChars f (toHexNum b).render = some b := by
  have hp := parseHexNum_render (toHexNum b) (toHexNum_lead_lt b) (toHexNum_frac_lt b)
  have hb := hexNumToBits_toHexNum hf b hfin
  obtain ⟨rest, hr⟩ := toHexNum_render_eq b
  unfold parseHexChars
  rw [hr, splitSign_signed _ _ _ (by decide)]
  simp only [parseSpecial_hex]
  rw [← hr, hp]
  exact hb

theorem parseNaN_natChars {f : Format} (neg quiet : Bool) (pl : Nat) (hpl : pl < Value.quietBit f)
    (hq : quiet ∨ pl ≠ 0) :
    parseNaN f neg quiet (natChars 16 pl) =
      some (Bits.ofFields neg f.maxBExp ((if quiet then Value.quietBit f else 0) + pl)) := by
  unfold parseNaN natChars
  rw [← List.append_nil (List.map digitChar _),
    spanDigits_map (by decide) _ (digitsW_lt (by decide) _ _) [] trivial]
  have hl := length_digitsW 16 (numDigits 16 pl) pl
  have h1 := numDigits_pos (b := 16) (by decide) pl
  have hne : digitsW 16 (numDigits 16 pl) pl ≠ [] := by
    intro h; rw [h] at hl; simp at hl; lia
  simp only [ne_eq, hne, not_false_eq_true, and_true, ite_true,
    ofDigits_natChars_aux (b := 16) (by decide), hpl, true_and]
  rw [ite_eq_left (by simpa using hq)]

theorem parseHexChars_toHexChars {f : Format} (hf : f.WF) (b : Bits f) :
    parseHexChars f (toHexChars b) = some b := by
  unfold toHexChars
  by_cases hmax : b.bexp = f.maxBExp
  · rw [ite_eq_left hmax]
    have hb : b = Bits.ofFields b.sign b.bexp b.frac := (Bits.ofFields_fields b).symm
    rw [hmax] at hb
    have hF : 1 ≤ f.fracBits := by unfold Format.fracBits; have := hf.2; lia
    have hqb : 2 ^ f.fracBits = 2 * Value.quietBit f := by
      unfold Value.quietBit; rw [← Nat.pow_succ']; congr 1; lia
    have hfr := Bits.frac_lt b
    have hqb0 : 0 < Value.quietBit f := Nat.two_pow_pos _
    by_cases h0 : b.frac = 0
    · rw [ite_eq_left h0]
      unfold parseHexChars
      rw [show infChars = 'i' :: ['n', 'f'] from rfl, splitSign_signed _ _ _ (by decide),
        ← show infChars = 'i' :: ['n', 'f'] from rfl, parseSpecial_inf]
      rw [h0] at hb; exact congrArg some hb.symm
    · rw [ite_eq_right h0]
      have hpl := Nat.mod_lt b.frac hqb0
      have hsplit : b.frac = Value.quietBit f * (b.frac / Value.quietBit f) + b.frac % Value.quietBit f :=
        (Nat.div_add_mod _ _).symm
      have hq01 : b.frac / Value.quietBit f < 2 := by
        rw [Nat.div_lt_iff_lt_mul hqb0]; lia
      generalize hdq : b.frac / Value.quietBit f = dq at *
      generalize hrq : b.frac % Value.quietBit f = rq at *
      unfold parseHexChars
      by_cases hq : dq = 1
      · rw [ite_eq_left hq]
        have hpar := parseNaN_natChars (f := f) b.sign true rq hpl (Or.inl rfl)
        have hval : (if true = true then Value.quietBit f else 0) + rq = b.frac := by
          simp only [ite_true]; rw [hq] at hsplit; lia
        rw [hval] at hpar
        rw [show qnanChars ++ natChars 16 rq =
            'q' :: (List.tail qnanChars ++ natChars 16 rq) from rfl,
          splitSign_signed _ _ _ (by decide),
          show 'q' :: (List.tail qnanChars ++ natChars 16 rq) =
            qnanChars ++ natChars 16 rq from rfl,
          parseSpecial_qnan, hpar]
        exact congrArg some hb.symm
      · rw [ite_eq_right hq]
        have hq0 : dq = 0 := by lia
        subst hq0
        have hpl0 : rq ≠ 0 := by simp at hsplit; lia
        have hpar := parseNaN_natChars (f := f) b.sign false rq hpl
          (Or.inr hpl0)
        have hval : (if false = true then Value.quietBit f else 0) + rq = b.frac := by
          simp only [Bool.false_eq_true, ite_false]; simp at hsplit; lia
        rw [hval] at hpar
        rw [show snanChars ++ natChars 16 rq =
            's' :: (List.tail snanChars ++ natChars 16 rq) from rfl,
          splitSign_signed _ _ _ (by decide),
          show 's' :: (List.tail snanChars ++ natChars 16 rq) =
            snanChars ++ natChars 16 rq from rfl,
          parseSpecial_snan, hpar]
        exact congrArg some hb.symm
  · rw [ite_eq_right hmax]
    exact parseHexChars_render hf b hmax

/-- **Round trip.** Every bit pattern — finite, infinite or NaN, with any
payload — is recovered from its printed form. -/
theorem parseHexOutput_toHexString {f : Format} (hf : f.WF) (b : Bits f) :
    parseHexOutput f (toHexString f b) = some b := by
  unfold parseHexOutput toHexString
  rw [String.toList_ofList, hexSuffixChars_false, List.append_nil]
  exact parseHexChars_toHexChars hf b

/-- The exact signed value of a printed hex float, if it is one. -/
def hexStringValue (s : String) : Option Rat := (parseHexNum s.toList).map HexNum.value

/-- **Exactness, on strings.** The exact value of the printed string is the
value of `b`. -/
theorem hexStringValue_toHexString {f : Format} (b : Bits f) (hfin : b.bexp ≠ f.maxBExp) :
    hexStringValue (toHexString f b) = b.toRat? := by
  unfold hexStringValue toHexString toHexChars
  rw [hexSuffixChars_false, List.append_nil, ite_eq_right hfin, String.toList_ofList,
    parseHexNum_render (toHexNum b) (toHexNum_lead_lt b) (toHexNum_frac_lt b),
    toRat?_eq_hexNum_value b hfin]
  rfl

end Literal
end IEEEFloat
