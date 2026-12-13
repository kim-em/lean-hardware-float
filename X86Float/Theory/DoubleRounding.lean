/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Theory.Characterisation
public import X86Float.Theory.RoundBasic
public import X86Float.Theory.RoundInterval
public import X86Float.API

@[expose] public section

/-!
# Double rounding

**The theorem** (`round_round_odd_of_minQuantumExp`).  Let `f` be the target format and `g`
an intermediate format with
* `f.p + 2 ≤ g.p` (at least two extra bits of precision);
* `g.minQuantumExp + 2 ≤ f.minQuantumExp` (`g`'s smallest quantum is at least two bits finer
  than `f`'s, so `g`'s grid, subnormals included, is twice as fine as the grid of `f`'s
  midpoints `2^(f.emin - f.p)` everywhere below `f`'s normal range);
* `f.emax + 1 ≤ g.emax` (`g` represents `2^(f.emax + 1)`, beyond which `f` overflows in every
  mode).  Since `emin = 1 - emax`, this also gives `g.emin < f.emin`, so the tininess boundary
  just below `2^f.emin` (on the grid `2^(f.emin - 1 - f.p)` in round to nearest) lies in `g`'s
  normal range, where `g`'s grid is fine enough.

`round_round_odd` is the corollary under the older, stronger hypothesis `g.emin + f.p ≤ f.emin`
(`g`'s *normal* range reaches down to `2^(f.emin - f.p)`, half of `f`'s smallest subnormal).
The new hypothesis also covers pairs such as target `⟨3, 5⟩` and intermediate `⟨4, 7⟩`, where
`g`'s subnormals supply the spacing.

Then for every rational `q` and every rounding mode `rm`, rounding `q` to odd in `g` and then
to `f` in mode `rm` gives exactly the result of rounding `q` to `f` directly:
`round f rm (round g .odd q).1.rat = round f rm q`.  This is an equality of the pair, so the
**flags** agree as well: precision, underflow (with SSE's after-rounding tininess) and
overflow are the same as for a single rounding.  (The flags of the intermediate step are a
separate matter: the round-to-odd step raises precision exactly when `q` is not representable
in `g`, and never overflow or underflow in the cases we use.)

The proof: every value that `round f rm` can distinguish is on the grid `2^(E - f.p)` of the
binade `[2^E, 2^(E+1))` of `q` (`round_eq_of_cell`), and `g`'s grid is twice as fine there.
If `q` is not representable in `g`, its two `g`-neighbours lie in the same closed cell of that
grid, and its round-to-odd neighbour cannot be a cell end (those have even `g`-significands),
so it lies strictly inside the same open cell as `q`.  In binades below `g.emin` (all below
`2^(f.emin - 1)`, where every value is tiny) the cells are those of the coarser grid
`2^(f.emin - f.p)` instead (`round_eq_of_low_cell`), whose ends are multiples of twice `g`'s
smallest quantum (`sub_end`).  Below `2^(f.emin - f.p)` and from `2^(f.emax + 1)` on,
`round_of_tiny` and `round_of_huge` finish the job.

**The integer step** (`round_odd_nat`, `round_odd_nat_shift1`): truncating a natural number
to its top `g.p` bits and ORing a sticky bit (whether any discarded bit was set) into the
last kept bit is rounding to odd in `g`.  With one discarded bit this is the
`(n >> 1) | (n & 1)` of the `uint64 → double` sequence.

**The non-theorem** (`double_rounding_nearest_counterexample`): two round-to-nearest-even
steps are not one.  For `n = 2^60 + 2^36 + 1`, `int64 → double → float` gives `2^60` while
`int64 → float` gives `2^60 + 2^37`.
-/

namespace X86Float

open RatPow Grid

section

variable {f g : Format}

theorem signed_eq_signRat (neg : Bool) (a : Rat) : signed neg a = Value.signRat neg * a := by
  cases neg <;> simp [signed, Value.signRat] <;> grind

/-- `2^E` is representable when `emin ≤ E ≤ emax`. -/
theorem representable_two_pow (hg : g.WF) {E : Int} (h1 : g.emin ≤ E) (h2 : E ≤ g.emax) :
    Representable g (2 ^ E) := by
  rw [representable_iff_lt hg, Rat.abs_of_nonneg (pow_nonneg E)]
  exact ⟨pow_onGrid hg h1, pow_lt_pow_iff.mpr (by omega)⟩

/-- `m · 2^Q` is representable when `m ≤ 2^p`, `Q ≥ minQuantumExp` and it is below
`2^(emax+1)`. -/
theorem representable_natMul (hg : g.WF) {m : Nat} {Q : Int} (hm : m ≤ 2 ^ g.p)
    (hQ : g.minQuantumExp ≤ Q) (hlt : (m : Rat) * 2 ^ Q < 2 ^ (g.emax + 1)) :
    Representable g ((m : Rat) * 2 ^ Q) := by
  rw [representable_iff_lt hg, Rat.abs_of_nonneg (natMul_pow_nonneg _ _)]
  exact ⟨onGrid_natMul hg hm hQ, hlt⟩

/-- A cell end `n · 2^(E - f.p)` (`2^f.p ≤ n ≤ 2^(f.p+1)`, so in binade `E` or equal to
`2^(E+1)`) has an even significand in a format `g` with `g.p ≥ f.p + 2` whose normal range
contains binade `E`. -/
theorem sig_even_of_cell_end (hg : g.WF) (hp : f.p + 2 ≤ g.p) {v : Value g} (hv : v.Valid)
    {s : Bool} {n : Nat} {E : Int} (hn1 : 2 ^ f.p ≤ n) (hn2 : n ≤ 2 ^ (f.p + 1))
    (hE : g.emin ≤ E) (h : v.toRat? = some (Value.signRat s * ((n : Rat) * 2 ^ (E - f.p)))) :
    v.sig % 2 = 0 := by
  have hfb := fracBits_add_one hg
  have hfb1 := one_le_fracBits hg
  -- `d` extra bits; `E - f.p = (E - g.fracBits) + d`
  have hd : 1 ≤ g.p - 1 - f.p := by omega
  have eG : E - (f.p : Int) = (E - g.fracBits) + ((g.p - 1 - f.p : Nat) : Int) := by omega
  rcases Nat.lt_or_eq_of_le hn2 with hlt | heq
  · have e : (n : Rat) * 2 ^ (E - (f.p : Int)) =
        ((n * 2 ^ (g.p - 1 - f.p) : Nat) : Rat) * 2 ^ (E - g.fracBits) := by
      rw [eG, pow_add_nat, ← Rat.mul_assoc, ← Rat.natCast_mul]
    rw [e] at h
    have hm : n * 2 ^ (g.p - 1 - f.p) < 2 ^ g.p := by
      have := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos (g.p - 1 - f.p))
      rwa [← Nat.pow_add, show f.p + 1 + (g.p - 1 - f.p) = g.p by omega] at this
    have hm2 : 2 ^ g.fracBits ≤ n * 2 ^ (g.p - 1 - f.p) := by
      have := Nat.mul_le_mul_right (2 ^ (g.p - 1 - f.p)) hn1
      rwa [← Nat.pow_add, show f.p + (g.p - 1 - f.p) = g.fracBits by unfold Format.fracBits; omega]
        at this
    rw [sig_of_toRat?_canon hg hv h hm (by unfold Format.minQuantumExp; omega) (Or.inr hm2)]
    rw [show g.p - 1 - f.p = (g.p - 2 - f.p) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_mod_left _ _
  · subst heq
    have e : ((2 ^ (f.p + 1) : Nat) : Rat) * 2 ^ (E - (f.p : Int)) =
        ((2 ^ g.fracBits : Nat) : Rat) * 2 ^ (E + 1 - g.fracBits) := by
      rw [← pow_add_nat, ← pow_add_nat]; congr 1; omega
    rw [e] at h
    rw [sig_of_toRat?_canon hg hv h (Nat.pow_lt_pow_right (by omega) (by omega))
      (by unfold Format.minQuantumExp; omega) (Or.inr (Nat.le_refl _))]
    rw [show g.fracBits = (g.fracBits - 1) + 1 by omega, Nat.pow_succ]
    exact Nat.mul_mod_left _ _

theorem floor_cell {x : Rat} (hx : 0 ≤ x) (G : Int) :
    (((x / 2 ^ G).floor.toNat : Nat) : Rat) * 2 ^ G ≤ x ∧
      x < (((x / 2 ^ G).floor.toNat : Nat) + 1 : Rat) * 2 ^ G := by
  have h0 : 0 ≤ x / 2 ^ G := by
    rw [Rat.div_def]; exact Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr (pow_pos G)))
  have h1 := RoundInterval.floor_toNat_le h0
  have h2 := RoundInterval.lt_floor_toNat_add_one h0
  constructor
  · have := Rat.mul_le_mul_of_nonneg_right h1 (pow_nonneg G); rwa [div_mul_pow] at this
  · have := (mul_pow_lt_iff (x := x / 2 ^ G) G).mpr h2; rwa [div_mul_pow] at this

/-- `emin = 1 - emax`: the exponent range is symmetric about the bias. -/
theorem emin_add_emax (f : Format) : f.emin + f.emax = 1 := by
  unfold Format.emin Format.emax; omega

/-- A multiple `n · 2^G` of a power at least twice `g`'s smallest quantum, at most `2^g.emin`
(the subnormal range of `g` and its top end): it is representable in `g`, and its significand
there is even. -/
theorem sub_end (hg : g.WF) {n : Nat} {G : Int} (hG : g.minQuantumExp + 1 ≤ G)
    (hle : (n : Rat) * 2 ^ G ≤ 2 ^ g.emin) :
    Representable g ((n : Rat) * 2 ^ G) ∧ ∀ {v : Value g}, v.Valid → ∀ {s : Bool},
      v.toRat? = some (Value.signRat s * ((n : Rat) * 2 ^ G)) → v.sig % 2 = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, G = g.minQuantumExp + 1 + d :=
    ⟨(G - g.minQuantumExp - 1).toNat, by omega⟩
  have e : (n : Rat) * 2 ^ G = ((n * 2 ^ (d + 1) : Nat) : Rat) * 2 ^ g.minQuantumExp := by
    rw [hd, show g.minQuantumExp + 1 + (d : Int) = g.minQuantumExp + ((d + 1 : Nat) : Int) by omega,
      pow_add_nat, ← Rat.mul_assoc, ← Rat.natCast_mul]
  have hemin : (2 : Rat) ^ g.emin = ((2 ^ g.fracBits : Nat) : Rat) * 2 ^ g.minQuantumExp := by
    rw [← pow_add_nat]; congr 1; unfold Format.minQuantumExp; omega
  have hle' := hle
  rw [e, hemin, mul_pow_le_iff] at hle'
  have hm : n * 2 ^ (d + 1) ≤ 2 ^ g.fracBits := by exact_mod_cast hle'
  have hm' : n * 2 ^ (d + 1) < 2 ^ g.p := by
    have := two_pow_p hg; have := Nat.two_pow_pos g.fracBits; omega
  refine ⟨?_, ?_⟩
  · rw [e]
    refine representable_natMul hg (Nat.le_of_lt hm') (Int.le_refl _) ?_
    rw [← e]
    exact Std.lt_of_le_of_lt hle (pow_lt_pow_iff.mpr (by have := emin_le_emax hg; omega))
  · intro v hv s h
    rw [e] at h
    rw [sig_of_toRat?_canon hg hv h hm' (Int.le_refl _) (Or.inl rfl), Nat.pow_succ,
      ← Nat.mul_assoc]
    exact Nat.mul_mod_left _ _

/-- Below `2^(emin - 1)` every rounding boundary of `f` (representable values and midpoints;
everything there is tiny) is on the grid `2^(emin - p)`, half the smallest subnormal: two
positive values strictly inside the same cell of that grid round the same. -/
theorem round_eq_of_low_cell (f : Format) (rm : RoundingMode) (neg : Bool) (hp : 2 ≤ f.p)
    {a₁ a₂ : Rat} {k : Nat}
    (h1l : (k : Rat) * 2 ^ (f.emin - f.p) < a₁) (h1u : a₁ < ((k : Rat) + 1) * 2 ^ (f.emin - f.p))
    (h2l : (k : Rat) * 2 ^ (f.emin - f.p) < a₂) (h2u : a₂ < ((k : Rat) + 1) * 2 ^ (f.emin - f.p))
    (hlow : ((k : Rat) + 1) * 2 ^ (f.emin - f.p) ≤ 2 ^ (f.emin - 1)) :
    round f rm (signed neg a₁) = round f rm (signed neg a₂) := by
  have hfb := fracBits_int f (by omega)
  have key : ∀ a : Rat, (k : Rat) * 2 ^ (f.emin - f.p) < a →
      a < ((k : Rat) + 1) * 2 ^ (f.emin - f.p) →
      round f rm (signed neg a) =
        roundFinish f rm neg (cellRound rm neg k) (f.emin - f.fracBits) true true := by
    intro a hl hu
    have ha0 : 0 < a := Std.lt_of_le_of_lt (natMul_pow_nonneg _ _) hl
    rw [round_signed f rm neg ha0]
    obtain ⟨l1, l2⟩ := Rat'.log2_spec ha0
    have hL : Rat'.log2 a + 1 < f.emin := by
      have := two_zpow_lt_two_zpow_iff.mp (Std.lt_of_le_of_lt l1 (Std.lt_of_lt_of_le hu hlow))
      omega
    have hQ : f.quantumExp (Rat'.log2 a) = f.emin - f.fracBits := by
      unfold Format.quantumExp; omega
    rw [hQ]
    have e2 : (2 : Rat) ^ (f.emin - f.fracBits) = 2 * 2 ^ (f.emin - f.p) := by
      rw [show f.emin - (f.fracBits : Int) = (f.emin - f.p) + ((1 : Nat) : Int) by omega,
        pow_add_nat]; rfl
    have hx0 : (k : Rat) / 2 < a / (2 : Rat) ^ (f.emin - f.fracBits) := by
      rw [lt_div_two_zpow_iff, e2]
      have : (k : Rat) / 2 * (2 * 2 ^ (f.emin - f.p)) = (k : Rat) * 2 ^ (f.emin - f.p) := by
        rw [Rat.div_def, Rat.mul_assoc, ← Rat.mul_assoc 2⁻¹, Rat.inv_mul_cancel _ (by decide),
          Rat.one_mul]
      rw [this]; exact hl
    have hx1 : a / (2 : Rat) ^ (f.emin - f.fracBits) < ((k : Rat) + 1) / 2 := by
      rw [div_two_zpow_lt_iff, e2]
      have : ((k : Rat) + 1) / 2 * (2 * 2 ^ (f.emin - f.p)) = ((k : Rat) + 1) * 2 ^ (f.emin - f.p) := by
        rw [Rat.div_def, Rat.mul_assoc, ← Rat.mul_assoc 2⁻¹, Rat.inv_mul_cancel _ (by decide),
          Rat.one_mul]
      rw [this]; exact hu
    rw [roundToInt_of_cell rm neg hx0 hx1]
    have hin : decide (((cellRound rm neg k : Nat) : Rat) * (2 : Rat) ^ (f.emin - f.fracBits) ≠ a)
        = true := by
      simp only [decide_eq_true_eq]
      exact mul_two_zpow_ne_of_ne (natCast_ne_of_cell hx0 hx1 _)
    have htiny : tinyOf f rm neg a = true := by
      unfold tinyOf
      simp only [decide_eq_true_eq]
      have hy : a / (2 : Rat) ^ (Rat'.log2 a - f.fracBits) < ((2 ^ f.p : Nat) : Rat) := by
        have := div_two_zpow_lt (Q := Rat'.log2 a - f.fracBits) l2
        rwa [show Rat'.log2 a + 1 - (Rat'.log2 a - f.fracBits) = (f.p : Int) by omega,
          two_zpow_natCast] at this
      have hmu := roundToInt_le_of_lt (rm := rm) (neg := neg) (Nat.two_pow_pos _) hy
      have hmu' : ((roundToInt rm neg (a / (2 : Rat) ^ (Rat'.log2 a - f.fracBits)) : Nat) : Rat) ≤
          ((2 ^ f.p : Nat) : Rat) := by exact_mod_cast hmu
      have := Rat.mul_le_mul_of_nonneg_right hmu'
        (Rat.le_of_lt (two_zpow_pos (Rat'.log2 a - f.fracBits)))
      rw [← two_zpow_natCast, ← two_zpow_add,
        show (f.p : Int) + (Rat'.log2 a - f.fracBits) = Rat'.log2 a + 1 by omega] at this
      apply Std.lt_of_le_of_lt this
      exact two_zpow_lt_two_zpow (by omega)
    rw [hin, htiny]; rfl
  rw [key a₁ h1l h1u, key a₂ h2l h2u]

/-- **The positive case of double rounding.**  `a > 0` is not representable in `g`, `b` is one
of its two `g`-neighbours, and `b` is the value of a `g`-value with an odd significand (that
is, `b` is the round-to-odd of `a` in `g`).  Then `±b` and `±a` round to `f` identically. -/
theorem round_eq_of_odd_neighbour (hf : f.WF) (hg : g.WF) (hp : f.p + 2 ≤ g.p)
    (hmq : g.minQuantumExp + 2 ≤ f.minQuantumExp) (hhi : f.emax + 1 ≤ g.emax)
    (rm : RoundingMode) (neg : Bool)
    {a b : Rat} (ha : 0 < a) (hrep : ¬ Representable g a) (hn : IsNeighbour g a b)
    {v : Value g} (hv : v.Valid) (hvb : v.toRat? = some (Value.signRat neg * b))
    (hodd : v.sig % 2 = 1) :
    round f rm (signed neg b) = round f rm (signed neg a) := by
  have hfe := emin_le_emax hf
  have hge := emin_le_emax hg
  -- `g`'s exponent range is wider below too (`emin = 1 - emax`)
  have hgmin : g.emin + 1 ≤ f.emin := by
    have := emin_add_emax f; have := emin_add_emax g; omega
  have hmq' : g.minQuantumExp + 1 ≤ f.emin - f.p := by
    have := fracBits_add_one hf; unfold Format.minQuantumExp at hmq ⊢; omega
  -- `b > 0`
  have hb : 0 < b := by
    have hb0 : 0 ≤ b := by
      rcases hn with h | h
      · exact h.2.2 0 (representable_zero hg) (Rat.le_of_lt ha)
      · exact Rat.le_trans (Rat.le_of_lt ha) h.2.1
    rcases rat_lt_or_le 0 b with h | h
    · exact h
    · have hb' : b = 0 := Rat.le_antisymm h hb0
      subst hb'
      have : v.sig = 0 := sig_of_toRat?_canon hg hv (s := neg) (m := 0) (Q := g.minQuantumExp)
        (by rw [hvb]; simp) (Nat.two_pow_pos _) (Int.le_refl _) (Or.inl rfl)
      omega
  -- a representable `z ≤ a` is `≤ b`; a representable `z ≥ a` is `≥ b`
  have below : ∀ z, Representable g z → z ≤ a → z ≤ b := by
    intro z hz h
    rcases hn with hn | hn
    · exact hn.2.2 z hz h
    · exact Rat.le_trans h hn.2.1
  have above : ∀ z, Representable g z → a ≤ z → b ≤ z := by
    intro z hz h
    rcases hn with hn | hn
    · exact Rat.le_trans hn.2.1 h
    · exact hn.2.2 z hz h
  have b_le_a_or : b ≤ a ∨ a ≤ b := by
    rcases hn with hn | hn
    · exact Or.inl hn.2.1
    · exact Or.inr hn.2.1
  rcases rat_lt_or_le a (2 ^ (f.emin - f.p)) with htiny | hnt
  · -- tiny: both below half the smallest subnormal of `f`
    -- `2^(emin - p)` is representable in `g` with an even significand
    have hTe : Representable g (2 ^ (f.emin - f.p)) ∧ ∀ {v : Value g}, v.Valid → ∀ {s : Bool},
        v.toRat? = some (Value.signRat s * 2 ^ (f.emin - f.p)) → v.sig % 2 = 0 := by
      by_cases hn : g.emin ≤ f.emin - f.p
      · refine ⟨representable_two_pow hg hn (by omega), fun {v} hv {s} h => ?_⟩
        have e : (2 : Rat) ^ (f.emin - f.p) =
            ((2 ^ f.p : Nat) : Rat) * 2 ^ ((f.emin - f.p) - f.p) := by
          rw [← pow_add_nat]; congr 1; omega
        rw [e] at h
        exact sig_even_of_cell_end hg hp hv (Nat.le_refl _)
          (Nat.pow_le_pow_right (by omega) (by omega)) hn h
      · have h1 : ((1 : Nat) : Rat) * (2 : Rat) ^ (f.emin - f.p) = 2 ^ (f.emin - f.p) :=
          Rat.one_mul _
        have := sub_end hg (n := 1) hmq' (by rw [h1]; exact pow_le_pow_iff.mpr (by omega))
        rw [h1] at this
        exact this
    have hT := hTe.1
    have hbT : b < 2 ^ (f.emin - f.p) := by
      rcases Grid.rat_lt_or_le b (2 ^ (f.emin - f.p)) with h | h
      · exact h
      · have hle := above _ hT (Rat.le_of_lt htiny)
        have hbeq : b = 2 ^ (f.emin - f.p) := Rat.le_antisymm hle h
        rw [hbeq] at hvb
        have := hTe.2 hv hvb
        omega
    rw [round_of_tiny f rm neg (by have := hf.2; omega) hfe hb hbT,
      round_of_tiny f rm neg (by have := hf.2; omega) hfe ha htiny]
  by_cases hhuge : (2 : Rat) ^ (f.emax + 1) ≤ a
  · -- huge: both at least `2^(emax+1)`
    have hH := representable_two_pow hg (E := f.emax + 1) (by omega) hhi
    rw [round_of_huge f rm neg (by
        rcases b_le_a_or with h | h
        · exact below _ hH hhuge
        · exact Rat.le_trans hhuge h),
      round_of_huge f rm neg hhuge]
  have hnh : a < 2 ^ (f.emax + 1) := Rat.not_le.mp hhuge
  -- the middle range: the binade `E` of `a`, the grid `2^(E - f.p)`
  obtain ⟨l1, l2⟩ := Rat'.log2_spec ha
  generalize hEdef : Rat'.log2 a = E at l1 l2
  have hE1 : f.emin - (f.p : Int) ≤ E := by rw [← hEdef]; exact le_log2_of_pow_le ha hnt
  have hE2 : E ≤ f.emax := by
    have := log2_le_of_lt_pow ha (E := f.emax) hnh; omega
  by_cases hEg' : E + 1 ≤ g.emin
  · -- below `g`'s normal range (so in `f`'s subnormal range): the cells of `2^(emin - p)`
    obtain ⟨c1, c2⟩ := floor_cell (Rat.le_of_lt ha) (f.emin - f.p)
    generalize ((a / 2 ^ (f.emin - (f.p : Int))).floor.toNat : Nat) = k at c1 c2
    -- `2^g.emin` is a multiple of the cell, so the cell is below it
    have hM : (2 : Rat) ^ g.emin =
        ((2 ^ (g.emin - (f.emin - f.p)).toNat : Nat) : Rat) * 2 ^ (f.emin - (f.p : Int)) := by
      rw [← pow_add_nat]; congr 1; omega
    have hag : a < 2 ^ g.emin := Std.lt_of_lt_of_le l2 (pow_le_pow_iff.mpr hEg')
    have hk : k + 1 ≤ 2 ^ (g.emin - (f.emin - f.p)).toNat := by
      have : (k : Rat) * 2 ^ (f.emin - (f.p : Int)) <
          ((2 ^ (g.emin - (f.emin - f.p)).toNat : Nat) : Rat) * 2 ^ (f.emin - (f.p : Int)) := by
        rw [← hM]; exact Std.lt_of_le_of_lt c1 hag
      have := Rat.natCast_lt_natCast.mp ((mul_pow_lt_iff _).mp this); omega
    have e1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    have hk1le : ((k : Rat) + 1) * 2 ^ (f.emin - (f.p : Int)) ≤ 2 ^ g.emin := by
      rw [hM, mul_pow_le_iff, ← e1]; exact_mod_cast hk
    have hkle : (k : Rat) * 2 ^ (f.emin - (f.p : Int)) ≤ 2 ^ g.emin := by
      refine Rat.le_trans ?_ hk1le
      rw [mul_pow_le_iff]; grind
    obtain ⟨hz0, ev0⟩ := sub_end hg hmq' hkle
    obtain ⟨hz1, ev1⟩ := sub_end hg (n := k + 1) hmq' (by rw [e1]; exact hk1le)
    rw [e1] at hz1 ev1
    have c1' : (k : Rat) * 2 ^ (f.emin - (f.p : Int)) < a := by
      rcases Grid.rat_lt_or_le ((k : Rat) * 2 ^ (f.emin - (f.p : Int))) a with h | h
      · exact h
      · exact absurd (Rat.le_antisymm c1 h ▸ hz0) hrep
    have hb1 : (k : Rat) * 2 ^ (f.emin - (f.p : Int)) ≤ b := by
      rcases b_le_a_or with h | h
      · exact below _ hz0 c1
      · exact Rat.le_trans c1 h
    have hb2 : b ≤ ((k : Rat) + 1) * 2 ^ (f.emin - (f.p : Int)) := by
      rcases b_le_a_or with h | h
      · exact Rat.le_trans h (Rat.le_of_lt c2)
      · exact above _ hz1 (Rat.le_of_lt c2)
    have hb1' : (k : Rat) * 2 ^ (f.emin - (f.p : Int)) < b := by
      rcases Grid.rat_lt_or_le ((k : Rat) * 2 ^ (f.emin - (f.p : Int))) b with h | h
      · exact h
      · have hbeq : b = (k : Rat) * 2 ^ (f.emin - (f.p : Int)) := Rat.le_antisymm h hb1
        rw [hbeq] at hvb
        have := ev0 hv hvb
        omega
    have hb2' : b < ((k : Rat) + 1) * 2 ^ (f.emin - (f.p : Int)) := by
      rcases Grid.rat_lt_or_le b (((k : Rat) + 1) * 2 ^ (f.emin - (f.p : Int))) with h | h
      · exact h
      · have hbeq : b = ((k : Rat) + 1) * 2 ^ (f.emin - (f.p : Int)) := Rat.le_antisymm hb2 h
        rw [hbeq] at hvb
        have := ev1 hv hvb
        omega
    exact round_eq_of_low_cell f rm neg (by have := hf.2; omega) hb1' hb2' c1' c2
      (Rat.le_trans hk1le (pow_le_pow_iff.mpr (by omega)))
  have hEg : g.emin ≤ E := by omega
  obtain ⟨c1, c2⟩ := floor_cell (Rat.le_of_lt ha) (E - f.p)
  generalize hk : ((a / 2 ^ (E - (f.p : Int))).floor.toNat : Nat) = k at c1 c2
  have ek : (2 : Rat) ^ E = ((2 ^ f.p : Nat) : Rat) * 2 ^ (E - (f.p : Int)) := by
    rw [← pow_add_nat]; congr 1; omega
  have ek1 : (2 : Rat) ^ (E + 1) = ((2 ^ (f.p + 1) : Nat) : Rat) * 2 ^ (E - (f.p : Int)) := by
    rw [← pow_add_nat]; congr 1; omega
  have hk1 : 2 ^ f.p ≤ k := by
    have : ((2 ^ f.p : Nat) : Rat) * 2 ^ (E - (f.p : Int)) < ((k + 1 : Nat) : Rat) * 2 ^ (E - (f.p : Int)) := by
      rw [← ek, Rat.natCast_add]; exact Std.lt_of_le_of_lt l1 c2
    have := Rat.natCast_lt_natCast.mp ((mul_pow_lt_iff _).mp this); omega
  have hk2 : k < 2 ^ (f.p + 1) := by
    have : (k : Rat) * 2 ^ (E - (f.p : Int)) < ((2 ^ (f.p + 1) : Nat) : Rat) * 2 ^ (E - (f.p : Int)) := by
      rw [← ek1]; exact Std.lt_of_le_of_lt c1 l2
    exact Rat.natCast_lt_natCast.mp ((mul_pow_lt_iff _).mp this)
  -- the cell ends are representable in `g`
  have hfb := fracBits_add_one hg
  have eG : E - (f.p : Int) = (E - g.fracBits) + ((g.p - 1 - f.p : Nat) : Int) := by omega
  have repEnd : ∀ n : Nat, n ≤ 2 ^ (f.p + 1) → Representable g ((n : Rat) * 2 ^ (E - (f.p : Int))) := by
    intro n hn
    have hlt : (n : Rat) * 2 ^ (E - (f.p : Int)) < 2 ^ (g.emax + 1) := by
      have h1 : (n : Rat) * 2 ^ (E - (f.p : Int)) ≤ 2 ^ (E + 1) := by
        rw [ek1, mul_pow_le_iff, Rat.natCast_le_natCast]; exact hn
      exact Std.lt_of_le_of_lt h1 (pow_lt_pow_iff.mpr (by omega))
    have e : (n : Rat) * 2 ^ (E - (f.p : Int)) =
        ((n * 2 ^ (g.p - 1 - f.p) : Nat) : Rat) * 2 ^ (E - g.fracBits) := by
      rw [eG, pow_add_nat, ← Rat.mul_assoc, ← Rat.natCast_mul]
    rw [e] at hlt ⊢
    refine representable_natMul hg ?_ (by unfold Format.minQuantumExp; omega) hlt
    have := Nat.mul_le_mul_right (2 ^ (g.p - 1 - f.p)) hn
    rwa [← Nat.pow_add, show f.p + 1 + (g.p - 1 - f.p) = g.p by omega] at this
  have hz0 := repEnd k (by omega)
  have hz1 := repEnd (k + 1) (by omega)
  -- `a` is strictly inside the cell (it is not representable)
  have c1' : (k : Rat) * 2 ^ (E - (f.p : Int)) < a := by
    rcases Grid.rat_lt_or_le ((k : Rat) * 2 ^ (E - (f.p : Int))) a with h | h
    · exact h
    · exact absurd (Rat.le_antisymm c1 h ▸ hz0) hrep
  -- and so is `b`: it is in the closed cell, and the ends have even significands
  have hb1 : (k : Rat) * 2 ^ (E - (f.p : Int)) ≤ b := by
    rcases b_le_a_or with h | h
    · exact below _ hz0 c1
    · exact Rat.le_trans c1 h
  have hb2 : b ≤ ((k : Rat) + 1) * 2 ^ (E - (f.p : Int)) := by
    have hz1' : Representable g (((k : Rat) + 1) * 2 ^ (E - (f.p : Int))) := by
      have := hz1; rwa [Rat.natCast_add] at this
    rcases b_le_a_or with h | h
    · exact Rat.le_trans h (Rat.le_of_lt c2)
    · exact above _ hz1' (Rat.le_of_lt c2)
  have hb1' : (k : Rat) * 2 ^ (E - (f.p : Int)) < b := by
    rcases Grid.rat_lt_or_le ((k : Rat) * 2 ^ (E - (f.p : Int))) b with h | h
    · exact h
    · have hbeq : b = (k : Rat) * 2 ^ (E - (f.p : Int)) := Rat.le_antisymm h hb1
      rw [hbeq] at hvb
      have := sig_even_of_cell_end hg hp hv hk1 (by omega) hEg hvb
      omega
  have hb2' : b < ((k : Rat) + 1) * 2 ^ (E - (f.p : Int)) := by
    rcases Grid.rat_lt_or_le b (((k : Rat) + 1) * 2 ^ (E - (f.p : Int))) with h | h
    · exact h
    · have hbeq : b = ((k + 1 : Nat) : Rat) * 2 ^ (E - (f.p : Int)) := by
        rw [Rat.natCast_add]; exact Rat.le_antisymm hb2 h
      rw [hbeq] at hvb
      have := sig_even_of_cell_end hg hp hv (by omega) (by omega) hEg hvb
      omega
  exact (round_eq_of_cell f rm neg (by have := hf.2; omega) l1 l2 c1' c2 hb1' hb2').symm

/-- **Double rounding through round-to-odd is innocuous.**  With `g.p ≥ f.p + 2`,
`g.minQuantumExp + 2 ≤ f.minQuantumExp` (`g`'s smallest quantum is at least two bits finer
than `f`'s; `g`'s subnormals may be used) and `f.emax + 1 ≤ g.emax`, rounding to odd in `g`
and then to `f` in any mode is rounding to `f` directly — value *and* flags. -/
theorem round_round_odd_of_minQuantumExp (hf : f.WF) (hg : g.WF) (hp : f.p + 2 ≤ g.p)
    (hmq : g.minQuantumExp + 2 ≤ f.minQuantumExp) (hhi : f.emax + 1 ≤ g.emax)
    (rm : RoundingMode) (q : Rat) :
    round f rm (round g .odd q).1.rat = round f rm q := by
  by_cases hq : q = 0
  · subst hq
    have : (round g .odd 0).1.rat = 0 := by
      rw [round_zero]; simp [Value.rat, Value.zero, Value.toRat?, Value.sig]
    rw [this]
  obtain ⟨r, h1, h2, h3⟩ := (round_odd_spec hg).finite q
  have hR : (round g .odd q).1.rat = r := by unfold Value.rat; rw [h1]; rfl
  rw [hR]
  by_cases hrep : Representable g q
  · rw [h2 hrep]
  obtain ⟨hn, hodd⟩ := h3 hrep
  rw [isNeighbour_abs hq] at hn
  have hr : r = Value.signRat (decide (q < 0)) * (Value.signRat (decide (q < 0)) * r) :=
    (signRat_mul_signRat_mul _ _).symm
  have hq' : q = signed (decide (q < 0)) q.abs := by
    rw [signed_eq_signRat, signRat_mul_abs]
  rw [hr, ← signed_eq_signRat]
  conv => rhs; rw [hq']
  exact round_eq_of_odd_neighbour hf hg hp hmq hhi rm _ (abs_pos_of_ne hq)
    (by rwa [representable_abs hg]) hn (round_valid hg .odd q) (by rw [h1, ← hr]) hodd

/-- `round_round_odd_of_minQuantumExp` under the stronger hypothesis `g.emin + f.p ≤ f.emin`
(`f`'s subnormals, down to half the smallest, are normal in `g`). -/
theorem round_round_odd (hf : f.WF) (hg : g.WF) (hp : f.p + 2 ≤ g.p)
    (hlo : g.emin + f.p ≤ f.emin) (hhi : f.emax + 1 ≤ g.emax) (rm : RoundingMode) (q : Rat) :
    round f rm (round g .odd q).1.rat = round f rm q :=
  round_round_odd_of_minQuantumExp hf hg hp
    (by have := hf.2; unfold Format.minQuantumExp Format.fracBits; omega) hhi rm q

/-- The lower-range hypothesis covers intermediate formats whose *subnormals* provide the
spacing: target `⟨3, 5⟩` and intermediate `⟨4, 7⟩` (smallest quantum exponents `-6` and
`-12`) satisfy the hypotheses of `round_round_odd_of_minQuantumExp` but not
`g.emin + f.p ≤ f.emin` (`-6 + 5 > -2`). -/
example (rm : RoundingMode) (q : Rat) :
    round ⟨3, 5⟩ rm (round ⟨4, 7⟩ .odd q).1.rat = round ⟨3, 5⟩ rm q :=
  round_round_odd_of_minQuantumExp (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) rm q

example : ¬ ((⟨4, 7⟩ : Format).emin + (⟨3, 5⟩ : Format).p ≤ (⟨3, 5⟩ : Format).emin) := by
  decide +kernel

end

/-! ## Integer truncation with a sticky bit is round-to-odd -/

section

variable {g : Format}

theorem Nat.or_one_eq (t : Nat) : t ||| 1 = if t % 2 = 1 then t else t + 1 := by
  obtain ⟨a, ha⟩ : ∃ a, a = t / 2 := ⟨_, rfl⟩
  have e : 2 * a + 1 = 2 * a ||| 1 := by
    simpa using Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) a
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · have ht : t = 2 * a := by omega
    subst ht
    have hc : ¬ ((2 * a) % 2 = 1) := by omega
    simp only [hc, ↓reduceIte]; exact e.symm
  · have ht : t = 2 * a + 1 := by omega
    subst ht
    simp only [h1, ↓reduceIte]; rw [e, Nat.or_assoc, Nat.or_self]

/-- **Truncation with a sticky bit is round-to-odd.**  For `n` with exactly `g.p + s` bits
(`2^(g.p - 1 + s) ≤ n < 2^(g.p + s)`) in the normal range of `g`, rounding `n` to odd in `g`
keeps the top `g.p` bits `n / 2^s` and ORs into the last one a sticky bit, set iff some
discarded bit is set. -/
theorem round_odd_nat (hg : g.WF) {n s : Nat} (hn1 : 2 ^ (g.p - 1 + s) ≤ n)
    (hn2 : n < 2 ^ (g.p + s)) (he1 : g.emin ≤ ((g.p - 1 + s : Nat) : Int))
    (he2 : ((g.p - 1 + s : Nat) : Int) ≤ g.emax) :
    (round g .odd (n : Rat)).1.rat =
      (((n / 2 ^ s ||| (if n % 2 ^ s = 0 then 0 else 1)) * 2 ^ s : Nat) : Rat) := by
  have hp := p_eq hg
  have hn0 : (0 : Rat) < n := by
    have := Nat.two_pow_pos (g.p - 1 + s); exact_mod_cast (show 0 < n by omega)
  have hq : (n : Rat) ≠ 0 := Rat.ne_of_gt hn0
  have habs : (n : Rat).abs = n := Rat.abs_of_nonneg (Rat.le_of_lt hn0)
  have hneg : decide ((n : Rat) < 0) = false := signRat_of_pos hn0
  -- binade and quantum
  have hE : Rat'.log2 (n : Rat) = ((g.p - 1 + s : Nat) : Int) := by
    rw [Rat'.log2_eq_iff hn0]
    constructor
    · rw [two_zpow_natCast]; exact_mod_cast hn1
    · rw [show ((g.p - 1 + s : Nat) : Int) + 1 = ((g.p + s : Nat) : Int) by omega, two_zpow_natCast]
      exact_mod_cast hn2
  have hQ : cellQ g (n : Rat) = (s : Int) := by
    unfold cellQ; rw [hE, quantumExp_of_le he1]; unfold Format.fracBits; omega
  have hpow : (2 : Rat) ^ (s : Int) = ((2 ^ s : Nat) : Rat) := two_zpow_natCast s
  have hT : cellT g (n : Rat) = n / 2 ^ s := by
    unfold cellT; rw [hQ, hpow]
    have hd : 0 < 2 ^ s := Nat.two_pow_pos s
    rw [natDiv_decomp n (2 ^ s) hd]
    have h1 := mod_div_lt_one n (2 ^ s) hd
    have h0 : (0 : Rat) ≤ ((n % 2 ^ s : Nat) : Rat) / ((2 ^ s : Nat) : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.mpr (by exact_mod_cast hd)))
    rw [floor_eq_of_bounds (t := ((n / 2 ^ s : Nat) : Int))]
    · rfl
    · rw [Rat.intCast_natCast]; grind
    · rw [Rat.intCast_natCast]; grind
  have hlo : lo g (n : Rat) = ((n / 2 ^ s * 2 ^ s : Nat) : Rat) := by
    unfold lo; rw [hT, hQ, hpow, Rat.natCast_mul]
  have hhi : hi g (n : Rat) = (((n / 2 ^ s + 1) * 2 ^ s : Nat) : Rat) := by
    unfold hi; rw [hT, hQ, hpow, Rat.natCast_mul]
  have hloeq : lo g (n : Rat) = n ↔ n % 2 ^ s = 0 := by
    rw [hlo, Rat.natCast_inj]
    have := Nat.div_add_mod n (2 ^ s)
    constructor
    · intro h; rw [Nat.mul_comm] at this; omega
    · intro h; rw [Nat.mul_comm] at this; omega
  -- the result before the range check
  have hrm : rmag g .odd false (n : Rat) =
      (((n / 2 ^ s ||| (if n % 2 ^ s = 0 then 0 else 1)) * 2 ^ s : Nat) : Rat) := by
    rw [rmag_odd, hT]
    by_cases h0 : n % 2 ^ s = 0
    · simp only [hloeq.mpr h0, true_or, ↓reduceIte, h0, Nat.or_zero]; rw [← hlo, hloeq.mpr h0]
    · have hne : ¬ lo g (n : Rat) = n := fun h => h0 (hloeq.mp h)
      simp only [h0, ↓reduceIte, Nat.or_one_eq, hne, false_or]
      split
      · rw [hlo]
      · rw [hhi]
  -- it is in range
  have hTlt : n / 2 ^ s < 2 ^ g.p := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add]; exact hn2
  have hb : rmag g .odd false (n : Rat) ≤ g.maxFiniteRat := by
    apply le_maxFiniteRat_of_onGrid hg (onGrid_rmag hg hn0 .odd false)
    · rw [hrm]
      have : 0 < (n / 2 ^ s ||| (if n % 2 ^ s = 0 then 0 else 1)) * 2 ^ s := by
        have : 0 < n / 2 ^ s := by
          rw [Nat.lt_div_iff_mul_lt (Nat.two_pow_pos s)]
          have := Nat.pow_le_pow_right (n := 2) (by omega) (show s ≤ g.p - 1 + s by omega)
          omega
        have := Nat.left_le_or (n := n / 2 ^ s) (m := if n % 2 ^ s = 0 then 0 else 1)
        exact Nat.mul_pos (by omega) (Nat.two_pow_pos s)
      exact_mod_cast this
    · rw [hrm]
      have hlt : (n / 2 ^ s ||| (if n % 2 ^ s = 0 then 0 else 1)) < 2 ^ g.p := by
        apply Nat.or_lt_two_pow hTlt
        split
        · exact Nat.two_pow_pos _
        · exact Nat.one_lt_two_pow (by have := hg.2; omega)
      have : (n / 2 ^ s ||| (if n % 2 ^ s = 0 then 0 else 1)) * 2 ^ s < 2 ^ (g.p + s) := by
        rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos s)
      have h2 : (((n / 2 ^ s ||| (if n % 2 ^ s = 0 then 0 else 1)) * 2 ^ s : Nat) : Rat) <
          ((2 ^ (g.p + s) : Nat) : Rat) := by exact_mod_cast this
      rw [← two_zpow_natCast] at h2
      exact Std.lt_of_lt_of_le h2 (pow_le_pow_iff.mpr (by omega))
  have := round_toRat?_eq hg .odd hq (by rw [hneg, habs]; exact hb)
  rw [hneg, habs, hrm, signRat_false_mul] at this
  unfold Value.rat; rw [this]; rfl

/-- The one-bit case used by the `uint64 → double/float` sequences: for `n` with `g.p + 1`
bits, rounding `n` to odd in `g` is `2 · ((n >> 1) | (n & 1))`. -/
theorem round_odd_nat_shift1 (hg : g.WF) {n : Nat} (hn1 : 2 ^ g.p ≤ n) (hn2 : n < 2 ^ (g.p + 1))
    (he1 : g.emin ≤ (g.p : Int)) (he2 : (g.p : Int) ≤ g.emax) :
    (round g .odd (n : Rat)).1.rat = ((2 * (n / 2 ||| n % 2) : Nat) : Rat) := by
  have h := round_odd_nat (s := 1) hg (by rw [show g.p - 1 + 1 = g.p by have := hg.2; omega]; exact hn1)
    hn2 (by have := hg.2; omega) (by have := hg.2; omega)
  rw [h, Nat.pow_one, Nat.mul_comm]
  congr 3
  split <;> omega

end

/-! ## The non-theorem: two round-to-nearest steps are not one -/

/-- **Double rounding to nearest is not single rounding.**  For the 64-bit integer
`n = 2^60 + 2^36 + 1`, converting to `double` (`cvtsi2sd`) rounds to `2^60 + 2^36`, the
midpoint between the neighbouring floats `2^60` and `2^60 + 2^37`; converting that to `float`
(`cvtsd2ss`) breaks the tie to the even `2^60` (`0x5D800000`).  Converting `n` directly
(`cvtsi2ss`) gives `2^60 + 2^37` (`0x5D800001`), since `n` is above the midpoint. -/
theorem double_rounding_nearest_counterexample :
    F64.toF32 (F64.ofInt64 0x1000001000000001#64) = 0x5D800000#32 ∧
      F32.ofInt64 0x1000001000000001#64 = 0x5D800001#32 := by
  constructor <;> decide +kernel

theorem double_rounding_nearest_ne :
    F64.toF32 (F64.ofInt64 0x1000001000000001#64) ≠ F32.ofInt64 0x1000001000000001#64 := by
  rw [double_rounding_nearest_counterexample.1, double_rounding_nearest_counterexample.2]
  decide

end X86Float
