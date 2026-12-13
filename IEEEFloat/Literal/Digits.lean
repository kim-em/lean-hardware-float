/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

@[expose] public section

/-!
# Digit strings

Rendering natural numbers as digit lists (most significant first), the
digit characters `0`–`9`, `a`–`f`, and a greedy digit scanner, with the
round-trip lemmas the printers need.  Everything works on `List Char`;
the printers convert to `String` at the end.
-/

namespace IEEEFloat
namespace Literal

/-- The sixteen digit characters. -/
def digitChars : List Char :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

/-- The character of a digit `d < 16` (lower case). -/
def digitChar (d : Nat) : Char := digitChars.getD d '?'

/-- The value of a digit character in base `base ≤ 16`, if it is one.
Only lower-case letters are produced by the printers, and only they are
accepted. -/
def charVal (base : Nat) (c : Char) : Option Nat :=
  match digitChars.idxOf? c with
  | some d => if d < base then some d else none
  | none => none

theorem charVal_digitChar_aux : ∀ d < 16, digitChars.idxOf? (digitChar d) = some d := by decide

theorem charVal_digitChar {base d : Nat} (hb : base ≤ 16) (hd : d < base) :
    charVal base (digitChar d) = some d := by
  unfold charVal
  rw [charVal_digitChar_aux d (by omega)]
  simp [hd]

/-- `w` digits of `n` in base `b`, most significant first (`n` is reduced
modulo `b^w`). -/
def digitsW (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, n => digitsW b w (n / b) ++ [n % b]

/-- The number denoted by a digit list, most significant first. -/
def ofDigits (b : Nat) (l : List Nat) : Nat := l.foldl (fun acc d => acc * b + d) 0

theorem ofDigits_append_single (b : Nat) (l : List Nat) (d : Nat) :
    ofDigits b (l ++ [d]) = ofDigits b l * b + d := by
  simp [ofDigits, List.foldl_append]

theorem ofDigits_digitsW (b w n : Nat) : ofDigits b (digitsW b w n) = n % b ^ w := by
  induction w generalizing n with
  | zero => simp [digitsW, ofDigits, Nat.mod_one]
  | succ w ih =>
    rw [digitsW, ofDigits_append_single, ih, Nat.pow_succ, Nat.mul_comm (b ^ w) b, Nat.mod_mul]
    rw [Nat.mul_comm b]; omega

theorem length_digitsW (b w n : Nat) : (digitsW b w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [digitsW, ih]

theorem digitsW_lt {b : Nat} (hb : 0 < b) (w n : Nat) : ∀ d ∈ digitsW b w n, d < b := by
  induction w generalizing n with
  | zero => simp [digitsW]
  | succ w ih =>
    intro d hd
    simp only [digitsW, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | hd
    · exact ih _ d hd
    · subst hd; exact Nat.mod_lt _ hb

theorem foldl_lt {b : Nat} (l : List Nat) (hl : ∀ d ∈ l, d < b) (acc : Nat) :
    l.foldl (fun acc d => acc * b + d) acc < (acc + 1) * b ^ l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons d l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (fun x hx => hl x (by simp [hx])) (acc * b + d)
    have h2 := hl d (by simp)
    have h3 : (acc * b + d + 1) * b ^ l.length ≤ (acc + 1) * b ^ (l.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (b ^ l.length) b, ← Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      rw [Nat.succ_mul]; omega
    omega

theorem ofDigits_lt {b : Nat} (l : List Nat) (hl : ∀ d ∈ l, d < b) : ofDigits b l < b ^ l.length := by
  have := foldl_lt l hl 0
  simpa [ofDigits] using this

/-- Number of base-`b` digits of `n` (at least one).  `fuel` bounds the
recursion; `n` is always enough for `b ≥ 2`. -/
def numDigitsAux (b : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n < b then 1 else numDigitsAux b fuel (n / b) + 1

/-- Number of base-`b` digits of `n`; `numDigits b 0 = 1`. -/
def numDigits (b n : Nat) : Nat := numDigitsAux b n n

theorem numDigitsAux_spec {b : Nat} (hb : 2 ≤ b) (fuel n : Nat) (hn : n ≤ fuel) :
    1 ≤ numDigitsAux b fuel n ∧ n < b ^ numDigitsAux b fuel n ∧
      (numDigitsAux b fuel n = 1 ∨ b ^ (numDigitsAux b fuel n - 1) ≤ n) := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; simp [numDigitsAux]; omega
  | succ fuel ih =>
    unfold numDigitsAux
    split
    · simp; omega
    · rename_i h
      have hdiv : n / b ≤ fuel := by
        have : n / b < n := Nat.div_lt_self (by omega) (by omega)
        omega
      obtain ⟨a1, a2, a3⟩ := ih (n / b) hdiv
      refine ⟨by omega, ?_, Or.inr ?_⟩
      · rw [Nat.pow_succ]
        have := (Nat.div_lt_iff_lt_mul (by omega)).mp a2
        exact this
      · rw [Nat.add_sub_cancel]
        rcases a3 with a3 | a3
        · rw [a3, Nat.pow_one]; omega
        · have : b ^ (numDigitsAux b fuel (n / b) - 1) * b ≤ n := by
            have := Nat.mul_le_mul_right b a3
            exact Nat.le_trans this (Nat.div_mul_le_self n b)
          rw [← Nat.pow_succ, Nat.succ_eq_add_one,
            show numDigitsAux b fuel (n / b) - 1 + 1 = numDigitsAux b fuel (n / b) by omega] at this
          exact this

theorem numDigits_pos {b : Nat} (hb : 2 ≤ b) (n : Nat) : 1 ≤ numDigits b n :=
  (numDigitsAux_spec hb n n (Nat.le_refl _)).1

theorem lt_pow_numDigits {b : Nat} (hb : 2 ≤ b) (n : Nat) : n < b ^ numDigits b n :=
  (numDigitsAux_spec hb n n (Nat.le_refl _)).2.1

/-- `n < b^k` iff `n` has at most `k` digits (for `k ≥ 1`). -/
theorem lt_pow_iff_numDigits_le {b : Nat} (hb : 2 ≤ b) (n : Nat) {k : Nat} (hk : 1 ≤ k) :
    n < b ^ k ↔ numDigits b n ≤ k := by
  obtain ⟨a1, a2, a3⟩ := numDigitsAux_spec hb n n (Nat.le_refl _)
  change 1 ≤ numDigits b n at a1
  change n < b ^ numDigits b n at a2
  change numDigits b n = 1 ∨ b ^ (numDigits b n - 1) ≤ n at a3
  constructor
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    rcases a3 with a3 | a3
    · omega
    · have : b ^ k ≤ b ^ (numDigits b n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  · intro h
    exact Nat.lt_of_lt_of_le a2 (Nat.pow_le_pow_right (by omega) h)

/-- The digit characters of `n` in base `b` (no leading zeros; `0` is
`"0"`). -/
def natChars (b n : Nat) : List Char := (digitsW b (numDigits b n) n).map digitChar

/-- Scan a maximal run of base-`base` digits. -/
def spanDigits (base : Nat) : List Char → List Nat × List Char
  | [] => ([], [])
  | c :: cs =>
    match charVal base c with
    | some d => let r := spanDigits base cs; (d :: r.1, r.2)
    | none => ([], c :: cs)

/-- `rest` does not start with a base-`base` digit. -/
def NoDigitStart (base : Nat) : List Char → Prop
  | [] => True
  | c :: _ => charVal base c = none

theorem spanDigits_map {base : Nat} (hb : base ≤ 16) (ds : List Nat) (hds : ∀ d ∈ ds, d < base)
    (rest : List Char) (hr : NoDigitStart base rest) :
    spanDigits base (ds.map digitChar ++ rest) = (ds, rest) := by
  induction ds with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp only [NoDigitStart] at hr
      simp [spanDigits, hr]
  | cons d ds ih =>
    simp only [List.map_cons, List.cons_append, spanDigits]
    rw [charVal_digitChar hb (hds d (by simp))]
    simp only
    rw [ih (fun x hx => hds x (by simp [hx]))]

theorem ofDigits_natChars_aux {b : Nat} (hb : 2 ≤ b) (n : Nat) :
    ofDigits b (digitsW b (numDigits b n) n) = n := by
  rw [ofDigits_digitsW, Nat.mod_eq_of_lt (lt_pow_numDigits hb n)]

end Literal
end IEEEFloat
