/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Arith
public import X86Float.X87.Exec.PC
public import IEEEFloat.Theory.Tininess

open IEEEFloat

@[expose] public section

/-!
# Fast x87 arithmetic: rounding under precision control

The fast extended-precision operations compute a rounding input: a 128-bit
`c` and an exponent `j` such that `(-1)^neg · c · 2^j` is the exact result
or its round-to-odd compression with at least 66 bits (`rndX_correct`).
At precision control single or double the same input is rounded to `p`
bits (24 or 53) on the extended exponent range (`Precision.fmt`):

* `compress` brings `c` to 64 bits with its top bit set: a left shift when
  `c` has at most 64 bits, its round-to-odd compression otherwise
  (`U128.shrSticky`).  64 bits are more than the `p + 2` that the
  compression theorem `round_of_rto` needs, so the rounding at `p` bits of
  the 64-bit word is that of the exact value.
* `roundW` rounds the 64-bit word at the constant shift `64 - p`: one
  shift, one mask and the core's rounding decision (`pick`).
* `rndP` takes a result in the normal range whose truncation is not all
  ones; `rndXP` sends the rest (a tiny, subnormal or overflowing result,
  and a truncation of all ones, whose rounding may carry into the next
  binade) to `rndSlowP`, the integer reference rounding `Ref.round` at
  `pc.fmt` of `c · 2^j`, widened to the 80-bit encoding.
* `rndXA` is the rounding at any precision control: at extended it is the
  extended-precision `rndX` itself.

`rndXA_correct` states the result as `pcR`, the specification's rounded
result with its `C1` (the body of `rebiasResult`).  `tinyA` is the
tininess test (of `pcTiny`, and of `storeTiny` at binary32 and binary64)
on the same input at a format of at most 64 bits: by the exponent alone
away from `emin - 1`, and by the reference (`tinySlow`) at `emin - 1`,
where the rounding may carry to `2^emin`.
-/

namespace X86Float
namespace X87

namespace Fast

/-- The result of rounding `q` under precision control `pc` in mode `rm`,
written as the instructions return it: the canonical encoding, the flags
and `C1` (rounded up in magnitude).  `rebiasResult` returns it for the
scaled exact result. -/
def pcR (pc : Precision) (rm : RoundingMode) (q : Rat) : F80 × Status :=
  (ofCanon (pcRoundBits pc rm q).1,
    { flags := (pcRoundBits pc rm q).2, c1 := roundedUp q (decode (pcRoundBits pc rm q).1) (pcRoundBits pc rm q).2 })

theorem rebiasResult_eq (pc : Precision) (rm : RoundingMode) (q : Rat) (ovf : Bool) :
    rebiasResult pc rm q ovf = pcR pc rm (q * (2 : Rat) ^ (if ovf then -(rebiasExp : Int) else (rebiasExp : Int))) :=
  rfl


open IEEEFloat.Fast IEEEFloat.Ref

/-! ## The formats -/

theorem pc_bits (pc : Precision) (h : pc ≠ .extended) : pc.bits = 24 ∨ pc.bits = 53 := by
  cases pc
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl h

theorem pc_emin (pc : Precision) : pc.fmt.emin = -16382 := by cases pc <;> rfl
theorem pc_fracBits (pc : Precision) : pc.fmt.fracBits = pc.bits - 1 := rfl
theorem pc_p (pc : Precision) : pc.fmt.p = pc.bits := rfl
theorem pc_maxQ (pc : Precision) : pc.fmt.maxQuantumExp = 16383 - ((pc.bits - 1 : Nat) : Int) := by
  cases pc <;> rfl

/-! ## The 64-bit compression -/

/-- `c` (`L = ⌊log₂ c⌋`) as 64 bits with the top bit set: shifted left when
it has at most 64 bits, its round-to-odd compression otherwise; its
quantum is `2^(j + L - 63)`. -/
@[inline] def compress (c : U128) (L : Nat) : UInt64 :=
  if L ≤ 63 then c.lo <<< (63 - L).toUInt64 else (U128.shrSticky c (L - 63)).lo

theorem compress_spec (c : U128) (hc : 0 < c.toNat) :
    (compress c (Nat.log2 c.toNat)).toNat = rtoAt c.toNat 1 (63 - (Nat.log2 c.toNat : Int)) ∧
      2 ^ 63 ≤ (compress c (Nat.log2 c.toNat)).toNat := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hc)
  have hL2 := @Nat.lt_log2_self c.toNat
  obtain ⟨L, hL⟩ : ∃ L, Nat.log2 c.toNat = L := ⟨_, rfl⟩
  rw [hL] at hL1 hL2 ⊢
  unfold compress rtoAt
  rw [scale_eq]
  split
  · rename_i hle
    have hlo : c.lo.toNat = c.toNat := U128.lo_toNat_of_lt c (by
      have : 2 ^ (L + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia)
      lia)
    have hfit : c.toNat * 2 ^ (63 - L) < 2 ^ 64 := by
      have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos (63 - L))
      rw [← Nat.pow_add, show L + 1 + (63 - L) = 64 by lia] at this; exact this
    rw [shl_toNat _ _ (by lia) (by rw [hlo]; exact hfit), hlo,
      show (63 - (L : Int)).toNat = 63 - L by lia, show (-(63 - (L : Int))).toNat = 0 by lia,
      Nat.pow_zero, Nat.mul_one, rto_eq]
    simp only [Nat.mod_one, true_or, ite_true, Nat.div_one]
    refine ⟨by simp, ?_⟩
    have := Nat.mul_le_mul_right (2 ^ (63 - L)) hL1
    rwa [← Nat.pow_add, show L + (63 - L) = 63 by lia] at this
  · rename_i hgt
    rw [show (63 - (L : Int)).toNat = 0 by lia, show (-(63 - (L : Int))).toNat = L - 63 by lia,
      Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    have hD : 0 < 2 ^ (L - 63) := Nat.two_pow_pos _
    have hq1 : 2 ^ 63 ≤ c.toNat / 2 ^ (L - 63) := by
      apply (Nat.le_div_iff_mul_le hD).2
      rw [← Nat.pow_add, show 63 + (L - 63) = L by lia]; exact hL1
    have hq2 : c.toNat / 2 ^ (L - 63) < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul hD, ← Nat.pow_add, show 64 + (L - 63) = L + 1 by lia]; exact hL2
    have hr : rto c.toNat (2 ^ (L - 63)) < 2 ^ 64 := by
      rw [rto_eq]; split
      · exact hq2
      · rename_i h
        have : c.toNat / 2 ^ (L - 63) % 2 = 0 := by lia
        have : c.toNat / 2 ^ (L - 63) ≠ 2 ^ 64 - 1 := by intro h'; rw [h'] at this; simp at this
        lia
    rw [U128.lo_toNat_of_lt _ (by rw [U128.shrSticky_toNat]; exact hr), U128.shrSticky_toNat]
    exact ⟨rfl, Nat.le_trans hq1 (rto_le_floor _ _)⟩

/-! ## Rounding a 64-bit word to `p` bits -/

/-- Round the 64-bit `w` at the shift `64 - p` (`2 ≤ p ≤ 62`): the truncation
`t = ⌊w / 2^(64-p)⌋`, the rounded `m`, and whether it is inexact. -/
@[inline] def roundW (p : Nat) (rm : RoundingMode) (neg : Bool) (w : UInt64) : UInt64 × UInt64 × Bool :=
  let s : UInt64 := (64 - p).toUInt64
  let t := w >>> s
  let r := w &&& ((1 <<< s) - 1)
  let half : UInt64 := 1 <<< (63 - p).toUInt64
  (t, pick rm neg t (r < half) (half < r) (r == 0), r != 0)

theorem roundW_spec (p : Nat) (hp1 : 2 ≤ p) (hp2 : p ≤ 62) (rm : RoundingMode) (neg : Bool) (w : UInt64) :
    (roundW p rm neg w).1.toNat = w.toNat / 2 ^ (64 - p) ∧
    (roundW p rm neg w).2.1.toNat = (roundDiv rm neg w.toNat (2 ^ (64 - p))).1 ∧
    (roundW p rm neg w).2.2 = (roundDiv rm neg w.toNat (2 ^ (64 - p))).2 := by
  unfold roundW
  simp only
  have hs : ((64 - p).toUInt64).toNat = 64 - p := toNat_toUInt64_of_lt (by lia)
  have ht : (w >>> (64 - p).toUInt64).toNat = w.toNat / 2 ^ (64 - p) := by
    rw [UInt64.toNat_shiftRight, hs, Nat.mod_eq_of_lt (by lia), Nat.shiftRight_eq_div_pow]
  have hr : (w &&& ((1 <<< (64 - p).toUInt64) - 1)).toNat = w.toNat % 2 ^ (64 - p) :=
    U128.mask_toNat w (64 - p) (by lia)
  have hh : ((1 : UInt64) <<< (63 - p).toUInt64).toNat = 2 ^ (63 - p) := two_pow_toUInt64 _ (by lia)
  have e2 : 2 ^ (64 - p) = 2 * 2 ^ (63 - p) := by rw [← Nat.pow_succ']; congr 1; lia
  have hD : 0 < 2 ^ (64 - p) := Nat.two_pow_pos _
  have htlt : w.toNat / 2 ^ (64 - p) < 2 ^ p := by
    rw [Nat.div_lt_iff_lt_mul hD, ← Nat.pow_add, show p + (64 - p) = 64 by lia]; exact w.toNat_lt
  have ht1 : (w >>> (64 - p).toUInt64).toNat + 1 < 2 ^ 64 := by
    rw [ht]; have : 2 ^ p ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) hp2; lia
  have hpk := pick_spec rm neg (w >>> (64 - p).toUInt64) w.toNat (2 ^ (64 - p)) hD ht ht1
  generalize (w &&& ((1 <<< (64 - p).toUInt64) - 1)) = r at hr ⊢
  have hlt' : decide (r < (1 : UInt64) <<< (63 - p).toUInt64) =
      decide (2 * (w.toNat % 2 ^ (64 - p)) < 2 ^ (64 - p)) := by
    simp only [UInt64.lt_iff_toNat_lt, hr, hh, e2, decide_eq_decide]; lia
  have hgt' : decide ((1 : UInt64) <<< (63 - p).toUInt64 < r) =
      decide (2 ^ (64 - p) < 2 * (w.toNat % 2 ^ (64 - p))) := by
    simp only [UInt64.lt_iff_toNat_lt, hr, hh, e2, decide_eq_decide]; lia
  have hz : (r == 0) = decide (w.toNat % 2 ^ (64 - p) = 0) := by rw [beq_zero, hr]; rfl
  have hsnd : (roundDiv rm neg w.toNat (2 ^ (64 - p))).2 = (w.toNat % 2 ^ (64 - p) != 0) := by
    unfold roundDiv; cases rm <;> rfl
  refine ⟨ht, ?_, ?_⟩
  · rw [hlt', hgt', hz]; exact hpk
  · rw [hsnd, bne_zero, hr]

/-! ## The kernel -/

/-- Round `(-1)^neg · c · 2^j` to `pc.bits` bits (precision control single
or double) for a normal result; `none` for a zero `c`, a result exponent
outside `[emin, emax]` and a truncation of all ones. -/
@[inline] def rndP (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    Option (Ext × Status) :=
  if c.hi == 0 && c.lo == 0 then none else
  let L := U128.log2 c
  let E : Int := (L : Int) + j
  if E < -16382 || 16383 < E then none else
  let p := pc.bits
  let r := roundW p rm neg (compress c L)
  if r.1 == ((1 : UInt64) <<< p.toUInt64) - 1 then none else
  some ((⟨r.2.1 <<< (64 - p).toUInt64, hiWord neg E⟩ : Ext),
    { flags := { precision := r.2.2 }, c1 := r.2.1 != r.1 })

/-- **Rounding at `p` bits into the normal range**, for a 64-bit `w` with
its top bit set. -/
theorem round_normalP (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (neg : Bool)
    (w : Nat) (jw : Int) (hw1 : 2 ^ 63 ≤ w) (hw2 : w < 2 ^ 64)
    (hlo : -16382 ≤ 63 + jw) (hhi : 63 + jw ≤ 16383) (m : Nat) (ix : Bool)
    (hR : roundDiv rm neg w (2 ^ (64 - pc.bits)) = (m, ix)) (hm : m < 2 ^ pc.bits) :
    Ref.round pc.fmt rm neg w 1 jw =
      (.finite neg (63 + jw + 16383).toNat (m - 2 ^ (pc.bits - 1)), { precision := ix }) := by
  have hp := pc_bits pc hpc
  have hw0 : w ≠ 0 := by lia
  have hlw : Nat.log2 w = 63 := by
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.1 ((Nat.log2_lt hw0).2 hw2)
    · exact (Nat.le_log2 hw0).2 hw1
  have hE : log2 w 1 jw = 63 + jw := by rw [log2_c w jw (by lia), hlw]; rfl
  generalize hpb : pc.bits = p at hp hR hm ⊢
  have hfb : pc.fmt.fracBits = p - 1 := by rw [pc_fracBits, hpb]
  have hQ : pc.fmt.quantumExp (63 + jw) = 63 + jw - ((p - 1 : Nat) : Int) := by
    unfold Format.quantumExp; rw [pc_emin, Int.max_eq_left (by lia), hfb]
  have hs : jw - (63 + jw - ((p - 1 : Nat) : Int)) = -((64 - p : Nat) : Int) := by lia
  have hsc : scale w 1 (-((64 - p : Nat) : Int)) = (w, 2 ^ (64 - p)) := by
    rw [scale_eq]
    rw [show (-((64 - p : Nat) : Int)).toNat = 0 by lia,
      show (-(-((64 - p : Nat) : Int))).toNat = 64 - p by lia]
    simp
  have hD : 0 < 2 ^ (64 - p) := Nat.two_pow_pos _
  have h63 : 2 ^ (p - 1) * 2 ^ (64 - p) = 2 ^ 63 := by
    rw [← Nat.pow_add]; congr 1; lia
  have hge : 2 ^ (p - 1) ≤ m := by
    have h1 := roundDiv_ge rm neg w (2 ^ (64 - p))
    rw [hR] at h1
    have : 2 ^ (p - 1) ≤ w / 2 ^ (64 - p) := (Nat.le_div_iff_mul_le hD).2 (by rw [h63]; exact hw1)
    simp only at h1; lia
  unfold Ref.round
  simp only [hw0, ite_false, hE, hQ, hs, hsc, hR]
  have hne : m ≠ 2 ^ pc.fmt.p := by rw [pc_p, hpb]; lia
  have hov : ¬ pc.fmt.maxQuantumExp < 63 + jw - ((p - 1 : Nat) : Int) := by rw [pc_maxQ, hpb]; lia
  have hsub : ¬ m < 2 ^ pc.fmt.fracBits := by rw [hfb]; lia
  simp only [hne, ite_false, hov, hfb, pc_emin, hs, hsc, hR]
  rw [ite_eq_right (by rw [hfb] at hsub; exact hsub)]
  have hu : (if 63 + jw - ((p - 1 : Nat) : Int) < -16382 then
      decide (m < 2 ^ (-16382 - (63 + jw - ((p - 1 : Nat) : Int))).toNat) else false) = false := by
    split
    · have : (-16382 - (63 + jw - ((p - 1 : Nat) : Int))).toNat ≤ p - 1 := by lia
      have := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) this) hge
      simp only [decide_eq_false_iff_not]; lia
    · rfl
  rw [hu, Bool.and_false]
  congr 2
  lia

/-- The kernel's result, by its parts. -/
theorem rndP_some (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (neg : Bool) (c : U128)
    (j : Int) (F : Ext) (st : Status) (h : rndP pc rm neg c j = some (F, st)) :
    0 < c.toNat ∧ -16382 ≤ (Nat.log2 c.toNat : Int) + j ∧ (Nat.log2 c.toNat : Int) + j ≤ 16383 ∧
    ∃ w m : Nat, w = rtoAt c.toNat 1 (63 - (Nat.log2 c.toNat : Int)) ∧ 2 ^ 63 ≤ w ∧ w < 2 ^ 64 ∧
      w / 2 ^ (64 - pc.bits) + 1 < 2 ^ pc.bits ∧
      roundDiv rm neg w (2 ^ (64 - pc.bits)) = (m, st.flags.precision) ∧
      F = (⟨(m * 2 ^ (64 - pc.bits)).toUInt64, hiWord neg ((Nat.log2 c.toNat : Int) + j)⟩ : Ext) ∧
      st = { flags := { precision := st.flags.precision }, c1 := decide (m ≠ w / 2 ^ (64 - pc.bits)) } := by
  have hp := pc_bits pc hpc
  unfold rndP at h
  have hz := U128.isZero_eq c
  split at h
  · simp at h
  rename_i h0
  have hc : 0 < c.toNat := by rw [hz] at h0; simp at h0; lia
  simp only [U128.log2_eq] at h
  split at h
  · simp at h
  rename_i hE
  have hE1 : -16382 ≤ (Nat.log2 c.toNat : Int) + j := by simp at hE; lia
  have hE2 : (Nat.log2 c.toNat : Int) + j ≤ 16383 := by simp at hE; lia
  obtain ⟨hw, hw1⟩ := compress_spec c hc
  generalize compress c (Nat.log2 c.toNat) = w at hw hw1 h
  generalize hpb : pc.bits = p at hp h ⊢
  have hp1 : 2 ≤ p := by lia
  have hp2 : p ≤ 62 := by lia
  obtain ⟨ht, hm, hx⟩ := roundW_spec p hp1 hp2 rm neg w
  generalize roundW p rm neg w = r at ht hm hx h
  obtain ⟨t, m, ix⟩ := r
  simp only at ht hm hx h
  split at h
  · simp at h
  rename_i hmax
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hD : 0 < 2 ^ (64 - p) := Nat.two_pow_pos _
  have htlt : w.toNat / 2 ^ (64 - p) < 2 ^ p := by
    rw [Nat.div_lt_iff_lt_mul hD, ← Nat.pow_add, show p + (64 - p) = 64 by lia]; exact w.toNat_lt
  have hpp : ((1 : UInt64) <<< p.toUInt64 - 1).toNat = 2 ^ p - 1 := by
    rw [sub_toNat_of_le _ _ (by rw [two_pow_toUInt64 _ (by lia)]; simp; exact Nat.one_le_two_pow),
      two_pow_toUInt64 _ (by lia)]; rfl
  have ht1 : w.toNat / 2 ^ (64 - p) + 1 < 2 ^ p := by
    have : t.toNat ≠ 2 ^ p - 1 := by
      intro h'; apply hmax; rw [beq_toNat, hpp, h']; simp
    lia
  have hle := (roundDiv_le_succ rm neg w.toNat (2 ^ (64 - p))).2
  have hmlt : m.toNat < 2 ^ p := by lia
  have hfit : m.toNat * 2 ^ (64 - p) < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hmlt hD
    rwa [← Nat.pow_add, show p + (64 - p) = 64 by lia] at this
  refine ⟨hc, hE1, hE2, w.toNat, m.toNat, hw, hw1, w.toNat_lt, ht1, ?_, ?_, ?_⟩
  · show _ = (m.toNat, ix); rw [hm, hx]
  · congr 1
    apply UInt64.toNat_inj.1
    rw [shl_toNat _ _ (by lia) hfit, toNat_toUInt64_of_lt hfit]
  · simp only [Status.mk.injEq, true_and]
    rw [bne, beq_toNat, ht]
    by_cases e : m.toNat = w.toNat / 2 ^ (64 - p) <;> simp [e]

open RatPow in
/-- An exact compression is the exact value. -/
theorem exact_val (n d c : Nat) (s : Int) (hd : 0 < d) (hc : c = rtoAt n d s)
    (h : (scale n d s).1 % (scale n d s).2 = 0) : (n : Rat) / d * 2 ^ s = c := by
  have hD := scale_den_pos n d s hd
  rw [← scale_val n d s hd]
  have : c = (scale n d s).1 / (scale n d s).2 := by
    rw [hc]; unfold rtoAt; rw [rto_eq]; simp [h]
  rw [this]
  have hdv := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  have hD' : (0 : Rat) < (scale n d s).2 := Rat.natCast_pos.mpr hD
  conv => lhs; rw [← hdv]
  rw [Rat.natCast_mul, Rat.mul_div_cancel (Rat.ne_of_gt hD')]

open RatPow in
/-- Comparing the exact value with a multiple of a coarser quantum is
comparing its compression. -/
theorem lt_iff_rto (n d c : Nat) (k j : Int) (hd : 0 < d) (hc : c = rtoAt n d (k - j))
    (M : Nat) (e : Int)
    (h : (j ≤ e ∧ (j < e ∨ M % 2 = 0)) ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0) :
    (n : Rat) / d * 2 ^ k < (M : Rat) * 2 ^ e ↔ (c : Rat) * 2 ^ j < (M : Rat) * 2 ^ e := by
  have e1 : (n : Rat) / d * 2 ^ k = ((n : Rat) / d * 2 ^ (k - j)) * 2 ^ j := by
    rw [Rat.mul_assoc, ← two_zpow_add]; congr 2; lia
  rw [e1]
  rcases h with h | h
  · have hV : (M : Rat) * 2 ^ e = ((M * 2 ^ (e - j).toNat : Nat) : Rat) * 2 ^ j := by
      rw [Rat.natCast_mul, two_zpow_toNat (by lia), Rat.mul_assoc, ← two_zpow_add]; congr 2; lia
    rw [hV, mul_zpow_lt_iff, mul_zpow_lt_iff, c1_rto n d (k - j) c _ hd hc (Or.inl (by
      rcases h.2 with h2 | h2
      · rw [show (e - j).toNat = ((e - j).toNat - 1) + 1 by lia, Nat.pow_succ, ← Nat.mul_assoc]
        exact Nat.mul_mod_left _ _
      · rw [Nat.mul_mod, h2, Nat.zero_mul, Nat.zero_mod])), Rat.natCast_lt_natCast]
  · rw [exact_val n d c (k - j) hd hc h]

theorem toNat_toUInt64_mul (m s : Nat) (h : m * 2 ^ s < 2 ^ 64) :
    (m * 2 ^ s).toUInt64.toNat = m * 2 ^ s := toNat_toUInt64_of_lt h

open RatPow in
/-- **The kernel rounds as the specification**, with `C1`, when `c` is
the round-to-odd compression of the exact `n/d · 2^k` at quantum `2^j`
with at least 66 bits, or an exact one. -/
theorem rndP_correct (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (neg : Bool)
    (c : U128) (j : Int) (n d : Nat) (k : Int)
    (hd : 0 < d) (hc : c.toNat = rtoAt n d (k - j))
    (hbig : 2 ^ 65 ≤ c.toNat ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0)
    (F : Ext) (st : Status) (h : rndP pc rm neg c j = some (F, st)) :
    (F, st) = Ext.lift (pcR pc rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k)) := by
  have hp := pc_bits pc hpc
  obtain ⟨hc0, hlo, hhi, w, m, hw, hw1, hw2, ht1, hR, hF, hst⟩ := rndP_some pc hpc rm neg c j F st h
  generalize hL : Nat.log2 c.toNat = L at hlo hhi hw hF hst
  have hL1 : 2 ^ L ≤ c.toNat := hL ▸ Nat.log2_self_le (Nat.ne_of_gt hc0)
  generalize hix : st.flags.precision = ix at hR hst
  have hp1 : 1 ≤ pc.fmt.p := by rw [pc_p]; lia
  have hR1 : Ref.round pc.fmt rm neg n d k = Ref.round pc.fmt rm neg c.toNat 1 j :=
    round_of_rto pc.fmt rm neg n d c.toNat k j hd hp1 hc (by
      rcases hbig with hb | hb
      · left; rw [pc_p]
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hb
      · exact Or.inr hb)
  have hR2 : Ref.round pc.fmt rm neg c.toNat 1 j = Ref.round pc.fmt rm neg w 1 (j + L - 63) :=
    round_of_rto pc.fmt rm neg c.toNat 1 w j (j + L - 63) Nat.one_pos hp1
      (by rw [hw]; congr 1; lia) (Or.inl (by
        rw [pc_p]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hw1))
  have hmlt : m < 2 ^ pc.bits := by
    have := (roundDiv_le_succ rm neg w (2 ^ (64 - pc.bits))).2; rw [hR] at this; simp at this; lia
  have hR3 := round_normalP pc hpc rm neg w (j + L - 63) hw1 hw2 (by lia) (by lia) m ix hR hmlt
  unfold pcR pcRoundBits
  rw [← Ref.round_eq _ _ _ _ _ _ hd, hR1, hR2, hR3]
  simp only [widenValue]
  generalize hpb : pc.bits = p at hp hR hmlt ht1 hF hst ⊢
  have hD : 0 < 2 ^ (64 - p) := Nat.two_pow_pos _
  have h63 : 2 ^ (p - 1) * 2 ^ (64 - p) = 2 ^ 63 := by rw [← Nat.pow_add]; congr 1; lia
  have hge : 2 ^ (p - 1) ≤ m := by
    have h1 := roundDiv_ge rm neg w (2 ^ (64 - p))
    rw [hR] at h1
    have : 2 ^ (p - 1) ≤ w / 2 ^ (64 - p) := (Nat.le_div_iff_mul_le hD).2 (by rw [h63]; exact hw1)
    simp only at h1; lia
  have hM2 : m * 2 ^ (64 - p) < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hmlt hD
    rwa [← Nat.pow_add, show p + (64 - p) = 64 by lia] at this
  have hM1 : 2 ^ 63 ≤ m * 2 ^ (64 - p) := by rw [← h63]; exact Nat.mul_le_mul_right _ hge
  have hfr : (m - 2 ^ (p - 1)) * 2 ^ (64 - p) = m * 2 ^ (64 - p) - 2 ^ 63 := by
    rw [Nat.sub_mul, h63]
  have hBE : (63 + (j + (L : Int) - 63) + 16383).toNat = ((L : Int) + j + 16383).toNat := by
    congr 1; lia
  rw [hBE, hfr]
  have hvalid : (Value.finite neg ((L : Int) + j + 16383).toNat (m * 2 ^ (64 - p) - 2 ^ 63) :
      Value fmt).Valid := by
    show _ < fmt.maxBExp ∧ _ < 2 ^ fmt.fracBits
    rw [maxBExp_eq, fracBits_eq]; constructor <;> lia
  rw [decode_encode hvalid]
  refine Prod.ext ?_ ?_
  · simp only
    rw [hF, mk_hiWord neg _ _ hlo hhi hM1 hM2]; rfl
  · simp only
    rw [hst]
    congr 1
    unfold roundedUp
    simp only
    have hX : (0 : Rat) ≤ (n : Rat) / d * 2 ^ k := by
      have : (0 : Rat) ≤ (n : Rat) / d := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp [Rat.div_def]
        · exact Rat.le_of_lt (natDiv_pos h0 hd)
      exact Rat.mul_nonneg this (Rat.le_of_lt (two_zpow_pos k))
    have hq : (if Value.signRat neg * ((n : Rat) / d) * 2 ^ k < 0 then
        -(Value.signRat neg * ((n : Rat) / d) * 2 ^ k) else Value.signRat neg * ((n : Rat) / d) * 2 ^ k)
        = (n : Rat) / d * 2 ^ k := by
      rw [Rat.mul_assoc]; exact abs_signRat _ _ hX
    have hvr : (Value.finite neg ((L : Int) + j + 16383).toNat (m * 2 ^ (64 - p) - 2 ^ 63) :
        Value fmt).rat = Value.signRat neg * (((m * 2 ^ (64 - p) : Nat) : Rat) * 2 ^ ((L : Int) + j - 63)) := by
      rw [rat_eq, Rat.mul_assoc, vsig neg _ _ (by lia) hM1, vqexp neg _ _ (by lia)]
      congr 3; lia
    have hvq : (if (Value.finite neg ((L : Int) + j + 16383).toNat (m * 2 ^ (64 - p) - 2 ^ 63) :
        Value fmt).rat < 0 then
        -(Value.finite neg ((L : Int) + j + 16383).toNat (m * 2 ^ (64 - p) - 2 ^ 63) : Value fmt).rat
        else (Value.finite neg ((L : Int) + j + 16383).toNat (m * 2 ^ (64 - p) - 2 ^ 63) : Value fmt).rat) =
        ((m * 2 ^ (64 - p) : Nat) : Rat) * 2 ^ ((L : Int) + j - 63) := by
      rw [hvr]
      exact abs_signRat _ _ (Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (two_zpow_pos _)))
    simp only [hq, hvq]
    -- the exact value against the result, by `c`, then by `w`
    have hA := lt_iff_rto n d c.toNat k j hd hc (m * 2 ^ (64 - p)) ((L : Int) + j - 63) (by
      rcases hbig with hb | hb
      · left
        have : 65 ≤ L := by rw [← hL]; exact (Nat.le_log2 (Nat.ne_of_gt hc0)).2 hb
        constructor <;> lia
      · exact Or.inr hb)
    have hB := lt_iff_rto c.toNat 1 w j (j + (L : Int) - 63) Nat.one_pos (by rw [hw]; congr 1; lia)
      (m * 2 ^ (64 - p)) ((L : Int) + j - 63) (Or.inl ⟨by lia, Or.inr (by
        rw [show 64 - p = (63 - p) + 1 by lia, Nat.pow_succ, ← Nat.mul_assoc]
        exact Nat.mul_mod_left _ _)⟩)
    have hC : ((w : Rat) * 2 ^ (j + (L : Int) - 63) < ((m * 2 ^ (64 - p) : Nat) : Rat) * 2 ^ ((L : Int) + j - 63)) ↔
        w < m * 2 ^ (64 - p) := by
      rw [show j + (L : Int) - 63 = (L : Int) + j - 63 by lia, natCast_zpow_lt]
    have hc1 : ((c.toNat : Rat) / ((1 : Nat) : Rat)) = (c.toNat : Rat) := by
      rw [Rat.div_def, show ((1 : Nat) : Rat)⁻¹ = 1 by decide +kernel, Rat.mul_one]
    rw [hc1] at hB
    have hle := roundDiv_le_succ rm neg w (2 ^ (64 - p))
    rw [hR] at hle
    simp only at hle
    have hdm := Nat.div_mul_le_self w (2 ^ (64 - p))
    have hlt2 : w < (w / 2 ^ (64 - p) + 1) * 2 ^ (64 - p) := by
      rw [Nat.succ_mul]; have := Nat.mod_lt w hD; have := Nat.div_add_mod w (2 ^ (64 - p)); grind
    cases ix
    · have := roundDiv_exact rm neg w (2 ^ (64 - p)) hD (by rw [hR])
      rw [hR] at this
      simp only at this
      simp [this.1]
    · simp only [Bool.true_and]
      rw [decide_eq_decide, hA, hB, hC]
      constructor
      · intro hne
        have : m = w / 2 ^ (64 - p) + 1 := by lia
        rw [this]; exact hlt2
      · intro hlt e
        rw [e] at hlt; lia

/-! ## Results outside the normal range -/

/-- The reference rounding at `pc.fmt` of `(-1)^neg · c · 2^j`, written in
the 80-bit encoding, with `C1` by the compression (`c1X`). -/
@[noinline] def rndSlowP (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    Ext × Status :=
  let R := Ref.round pc.fmt rm neg c.toNat 1 j
  let B : Bits fmt × Flags := (encode (widenValue pc R.1), R.2)
  (Ext.ofBits (ofCanon B.1), { flags := B.2, c1 := c1X c j B })

/-- The specification's rounding at `pc.fmt` of an exact value, by its
compression. -/
theorem pcRound_rto (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int)
    (n d : Nat) (k : Int) (hd : 0 < d) (hc : c.toNat = rtoAt n d (k - j))
    (hbig : 2 ^ 65 ≤ c.toNat ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0) :
    IEEEFloat.round pc.fmt rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) =
      Ref.round pc.fmt rm neg c.toNat 1 j := by
  rw [← Ref.round_eq _ _ _ _ _ _ hd]
  apply round_of_rto pc.fmt rm neg n d c.toNat k j hd (by rw [pc_p]; cases pc <;> decide) hc
  rcases hbig with hb | hb
  · left; rw [pc_p]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by have := pc.bits_le; lia)) hb
  · exact Or.inr hb

theorem rndSlowP_correct (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int)
    (n d : Nat) (k : Int) (hd : 0 < d) (hc : c.toNat = rtoAt n d (k - j))
    (hbig : 2 ^ 65 ≤ c.toNat ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0) :
    rndSlowP pc rm neg c j = Ext.lift (pcR pc rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k)) := by
  have h1 := pcRound_rto pc rm neg c j n d k hd hc hbig
  generalize hB : ((encode (widenValue pc (Ref.round pc.fmt rm neg c.toNat 1 j).1),
    (Ref.round pc.fmt rm neg c.toNat 1 j).2) : Bits fmt × Flags) = B
  have h2 := c1X_eq neg c j n d k hd hc hbig B
  have e1 : rndSlowP pc rm neg c j = (Ext.ofBits (ofCanon B.1), { flags := B.2, c1 := c1X c j B }) := by
    rw [← hB]; rfl
  have e2 : pcRoundBits pc rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) = B := by
    rw [← hB]; unfold pcRoundBits; rw [h1]
  rw [e1, h2]
  unfold pcR
  rw [e2]
  rfl

/-- Round `(-1)^neg · c · 2^j` to `pc.bits` bits (single or double), any
result; `none` for a zero `c`. -/
@[inline] def rndXP (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    Option (Ext × Status) :=
  match rndP pc rm neg c j with
  | some r => some r
  | none => if c.hi == 0 && c.lo == 0 then none else some (rndSlowP pc rm neg c j)

/-- Round `(-1)^neg · c · 2^j` under precision control `pc`: at extended
the extended-precision rounding `rndX`. -/
@[inline] def rndXA (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    Option (Ext × Status) :=
  match pc with
  | .extended => rndX rm neg c j
  | .single => rndXP .single rm neg c j
  | .double => rndXP .double rm neg c j

theorem rndXP_pos (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (neg : Bool) (c : U128)
    (j : Int) (r : Ext × Status) (h : rndXP pc rm neg c j = some r) : 0 < c.toNat := by
  unfold rndXP at h
  cases hr : rndP pc rm neg c j with
  | some r' => exact (rndP_some pc hpc rm neg c j r'.1 r'.2 hr).1
  | none =>
    rw [hr] at h
    simp only at h
    split at h
    · cases h
    · rename_i hz
      rw [U128.isZero_eq] at hz
      simp at hz; lia

theorem rndXA_pos (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int)
    (r : Ext × Status) (h : rndXA pc rm neg c j = some r) : 0 < c.toNat := by
  cases pc
  · exact rndXP_pos .single (by decide) rm neg c j r h
  · exact rndXP_pos .double (by decide) rm neg c j r h
  · exact rndX_pos rm neg c j r h

theorem rndXP_correct (pc : Precision) (hpc : pc ≠ .extended) (rm : RoundingMode) (neg : Bool)
    (c : U128) (j : Int) (n d : Nat) (k : Int) (hd : 0 < d) (hc : c.toNat = rtoAt n d (k - j))
    (hbig : 2 ^ 65 ≤ c.toNat ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0)
    (r : Ext × Status) (h : rndXP pc rm neg c j = some r) :
    r = Ext.lift (pcR pc rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k)) := by
  unfold rndXP at h
  cases hr : rndP pc rm neg c j with
  | some r' =>
    rw [hr] at h
    simp only [Option.some.injEq] at h
    rw [← h]
    exact rndP_correct pc hpc rm neg c j n d k hd hc hbig r'.1 r'.2 hr
  | none =>
    rw [hr] at h
    simp only at h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      rw [← h]
      exact rndSlowP_correct pc rm neg c j n d k hd hc hbig

/-- At extended, the specification's rounding is the extended-precision
reference rounding. -/
theorem pcR_extended (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) (hd : 0 < d) :
    pcR .extended rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) =
      (ofCanon (roundBitsP x87Policy fmt rm neg n d k).1,
        { flags := (roundBitsP x87Policy fmt rm neg n d k).2,
          c1 := roundedUp (Value.signRat neg * ((n : Rat) / d) * 2 ^ k)
            (decode (roundBitsP x87Policy fmt rm neg n d k).1) (roundBitsP x87Policy fmt rm neg n d k).2 }) := by
  rw [roundBitsP_x87, Ref.roundBits_eq _ _ _ _ _ _ hd]
  unfold pcR pcRoundBits; rw [roundBits_def]
  simp only [widenValue_extended]
  rfl

theorem rndXA_correct (pc : Precision) (rm : RoundingMode) (neg : Bool)
    (c : U128) (j : Int) (n d : Nat) (k : Int) (hd : 0 < d) (hc : c.toNat = rtoAt n d (k - j))
    (hbig : 2 ^ 65 ≤ c.toNat ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0)
    (r : Ext × Status) (h : rndXA pc rm neg c j = some r) :
    r = Ext.lift (pcR pc rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k)) := by
  cases pc
  · exact rndXP_correct .single (by decide) rm neg c j n d k hd hc hbig r h
  · exact rndXP_correct .double (by decide) rm neg c j n d k hd hc hbig r h
  · obtain ⟨F, st⟩ := r
    rw [pcR_extended rm neg n d k hd]
    exact rndX_correct rm neg c j n d k hd hc hbig F st h

/-! ## Tininess -/

theorem scale_div_ge (c : Nat) (L : Nat) (s : Int) (B : Nat) (hc : 2 ^ L ≤ c) (h : (B : Int) ≤ L + s) :
    2 ^ B ≤ (scale c 1 s).1 / (scale c 1 s).2 := by
  rw [scale_eq, Nat.one_mul]
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2
  rw [← Nat.pow_add]
  calc 2 ^ (B + (-s).toNat) ≤ 2 ^ (L + s.toNat) := Nat.pow_le_pow_right (by decide) (by lia)
    _ = 2 ^ L * 2 ^ s.toNat := Nat.pow_add _ _ _
    _ ≤ c * 2 ^ s.toNat := Nat.mul_le_mul_right _ hc

/-- **Tininess away from `emin - 1`**: decided by the exponent of `c · 2^j`. -/
theorem tinyWith_far (f : Format) (hp : 1 ≤ f.p) (rm : RoundingMode) (neg : Bool) (c : Nat) (j : Int)
    (hc : 0 < c) :
    ((Nat.log2 c : Int) + j < f.emin - 1 → tinyWith .afterRounding f rm neg c 1 j = true) ∧
    (f.emin ≤ (Nat.log2 c : Int) + j → tinyWith .afterRounding f rm neg c 1 j = false) := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hc)
  have hL2 := @Nat.lt_log2_self c
  obtain ⟨L, hL⟩ : ∃ L, Nat.log2 c = L := ⟨_, rfl⟩
  rw [hL] at hL1 hL2 ⊢
  have hfb : (f.fracBits : Int) = (f.p : Int) - 1 := by unfold Format.fracBits; lia
  unfold tinyWith
  simp only [log2_c c j hc, hL]
  constructor
  · intro hE
    rw [ite_eq_left (by lia)]
    simp only [decide_eq_true_eq]
    have hlt := scale_div_lt c L (j - ((L : Int) + j - f.fracBits)) f.p hL2 (by lia)
    have hle := (roundDiv_le_succ rm neg (scale c 1 (j - ((L : Int) + j - f.fracBits))).1
      (scale c 1 (j - ((L : Int) + j - f.fracBits))).2).2
    have : 2 ^ (f.p + 1) ≤ 2 ^ (f.emin - ((L : Int) + j - f.fracBits)).toNat :=
      Nat.pow_le_pow_right (by decide) (by lia)
    have : 2 ^ (f.p + 1) = 2 * 2 ^ f.p := by rw [Nat.pow_succ]; lia
    have : 0 < 2 ^ f.p := Nat.two_pow_pos _
    lia
  · intro hE
    split
    · simp only [decide_eq_false_iff_not, Nat.not_lt]
      have hge := scale_div_ge c L (j - ((L : Int) + j - f.fracBits)) (f.p - 1) hL1 (by lia)
      refine Nat.le_trans ?_ (Nat.le_trans hge (roundDiv_ge rm neg _ _))
      exact Nat.pow_le_pow_right (by decide) (by lia)
    · rfl

/-- The reference tininess test at the format `f` of `(-1)^neg · c · 2^j`. -/
@[noinline] def tinySlow (f : Format) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) : Bool :=
  tinyWith .afterRounding f rm neg c.toNat 1 j

/-- Is `(-1)^neg · c · 2^j` nonzero and tiny at the format `f` (tininess
after rounding)?  By its exponent, except at `emin - 1`. -/
@[inline] def tinyA (f : Format) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) : Bool :=
  if c.hi == 0 && c.lo == 0 then false else
  let E : Int := (U128.log2 c : Int) + j
  if E < f.emin - 1 then true else if f.emin ≤ E then false else tinySlow f rm neg c j

theorem rtoAt_pos (n d : Nat) (s : Int) (hd : 0 < d) (hn : 0 < n) : 0 < rtoAt n d s := by
  unfold rtoAt
  have hD := scale_den_pos n d s hd
  have : (scale n d s).1 ≠ 0 := by
    rw [scale_eq]; exact Nat.mul_ne_zero (by lia) (Nat.ne_of_gt (Nat.two_pow_pos _))
  exact Nat.pos_of_ne_zero fun h0 => this ((rto_eq_zero _ _ hD).1 h0)

open RatPow in
/-- **Tininess of a rounding input** at a format of at most 64 bits. -/
theorem tinyA_correct (f : Format) (hp1 : 1 ≤ f.p) (hp2 : f.p ≤ 64) (rm : RoundingMode) (neg : Bool)
    (c : U128) (j : Int) (n d : Nat) (k : Int) (hd : 0 < d) (hc : c.toNat = rtoAt n d (k - j))
    (hbig : 2 ^ 65 ≤ c.toNat ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0) :
    tinyA f rm neg c j = (decide (Value.signRat neg * ((n : Rat) / d) * 2 ^ k ≠ 0) &&
      isTiny f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hc0 : c.toNat = 0 := by
      rw [hc]; unfold rtoAt; rw [rto_eq]; simp [scale_eq]
    have hz : (c.hi == 0 && c.lo == 0) = true := by rw [U128.isZero_eq]; simp [hc0]
    unfold tinyA
    rw [ite_eq_left hz]
    simp [Rat.div_def]
  have hq : Value.signRat neg * ((n : Rat) / d) * 2 ^ k ≠ 0 := by
    have h1 : (n : Rat) / d ≠ 0 := Rat.ne_of_gt (natDiv_pos hn hd)
    have h2 : (2 : Rat) ^ k ≠ 0 := two_zpow_ne_zero k
    have h3 : Value.signRat neg ≠ 0 := by cases neg <;> decide
    intro h
    rcases Rat.mul_eq_zero.1 h with h | h
    · rcases Rat.mul_eq_zero.1 h with h | h
      · exact h3 h
      · exact h1 h
    · exact h2 h
  have hc0 : 0 < c.toNat := by rw [hc]; exact rtoAt_pos n d _ hd hn
  have hT := tiny_of_rto .afterRounding f rm neg n d c.toNat k j hd hp1 hc
    (by
      rcases hbig with hb | hb
      · left
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hb
      · exact Or.inr hb)
  have hn' : (n != 0) = true := by simp; lia
  have hc' : (c.toNat != 0) = true := by simp; lia
  rw [hn', hc', Bool.true_and, Bool.true_and, tinyWith_eq _ _ _ _ _ _ _ hd hn] at hT
  rw [decide_eq_true hq, Bool.true_and]
  change _ = isTinyWith .afterRounding _ _ _
  rw [hT]
  have hz : (c.hi == 0 && c.lo == 0) = false := by rw [U128.isZero_eq]; simp; lia
  have hf := tinyWith_far f hp1 rm neg c.toNat j hc0
  unfold tinyA
  rw [ite_eq_right (by simp [hz]), U128.log2_eq]
  simp only
  split
  · rw [hf.1 (by lia)]
  · split
    · rw [hf.2 (by lia)]
    · rfl

theorem pcTiny_eq (pc : Precision) (rm : RoundingMode) (q : Rat) :
    pcTiny pc rm q = (decide (q ≠ 0) && isTiny pc.fmt rm q) := rfl

theorem pc_p_le (pc : Precision) : 1 ≤ pc.fmt.p ∧ pc.fmt.p ≤ 64 := by
  rw [pc_p]; cases pc <;> decide

end Fast
end X87
end X86Float
