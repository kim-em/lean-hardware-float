/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.API
public import AArch64Float.Theory
public import IEEEFloat.Theory.Representable
public import IEEEFloat.Theory.RoundBasic

open IEEEFloat

@[expose] public section

/-!
# `bfcvt` and the FPCR

`bfcvt Hd, Sn` (`FEAT_BF16`) is `FPConvertBF(op, FPCR)` of the Arm ARM (DDI
0487): `FPUnpack` of the single-precision operand under `FPCR.FZ` (a
subnormal becomes a zero of its sign, raising `IDC`), then for a NaN
`FPConvertNaN` (the top 16 bits of the quieted NaN) or under `FPCR.DN` the
default NaN, raising invalid for a signalling NaN; an infinity or a zero
of the operand's sign; otherwise `FPRoundBF`, which is `FPRoundBase` with
`isbfloat16`: precision 8, `minimum_exp = -126`, the `RMode` direction,
tininess before rounding, `FZ` output flushing (`N = 32`, so `FZ`, not
`FZ16`), underflow when tiny and inexact or `UFE = 1`, overflow by
direction.  `FPConvertBF` reads neither `FZ16` nor `AHP`.  With `AH = 0`
every exception goes through `FPProcessException`, so all five trap
enables it can raise (`IOE`, `UFE`, `OFE`, `IXE`, `IDE`) apply.

The specification (`AArch64Float.Spec.bfcvt`: the core's generic
`convert` at `aarch64Policy env`, binary32 to bfloat16; `EnvOps.bfcvt`
with traps) is unchanged by this milestone; this file proves that it has
these environment interactions:

* **Controls read** (`Spec.bfcvt_congr`): the result and flags depend on
  the FPCR only through `RMode`, `FZ`, `DN` and `UFE`; in particular not on
  `FZ16`, `AHP` (`Spec.bfcvt_fz16`, `Spec.bfcvt_ahp`) or the other trap
  enables (`Spec.bfcvt_trapEnables`).  With traps (`EnvOps.bfcvt_congr`):
  `RMode`, `FZ`, `DN` and the trap enables.
* **`FZ`**: on a subnormal operand it gives the zero of the operand's sign
  with `IDC` and nothing else (`Spec.bfcvt_fz_subnormal`); it changes
  nothing on any other operand (`Spec.bfcvt_fz_of_not_subnormal`).  Output
  flushing never applies: a binary32 operand that is not subnormal is at
  least `2^-126`, the smallest bfloat16 normal, in magnitude, so under `FZ`
  no underflow is ever raised (`Spec.bfcvt_underflow_fz`).
* **`DN`** changes only NaN results (`Spec.bfcvt_dn_of_not_isNaN`); a NaN
  gives `convertNaN` (`Spec.bfcvt_nan`), the default NaN `0x7FC0` under
  `DN` (`Spec.bfcvt_nan_dn`), with invalid exactly for a signalling NaN.
* **Rounding** (`Spec.bfcvt_finite`, `Spec.bfcvt_eq_cases`): a finite
  nonzero operand that is not flushed gives `IEEEFloat.round` to bfloat16
  in the `RMode` direction, in every mode, with its overflow and inexact
  flags; zeros and infinities are exact (`Spec.bfcvt_zero`,
  `Spec.bfcvt_inf`).
* **Flags**: invalid iff the operand is a signalling NaN
  (`Spec.bfcvt_invalid`), never divide by zero (`Spec.bfcvt_divByZero`),
  `IDC` iff `FZ` and a subnormal operand (`Spec.bfcvt_denormal`), and
  underflow iff `FZ = 0`, the operand is subnormal (the only operands tiny
  before rounding) and the result is inexact or `UFE = 1`
  (`Spec.bfcvt_underflow`).
* **Traps**: since no flush-to-zero `UFC` can arise, every flag raised is
  trappable (`EnvOps.bfcvt_eq_finish`), and the instruction completes iff
  no raised flag is enabled (`EnvOps.bfcvt_ok`).
-/

namespace AArch64Float

open IEEEFloat Grid RatPow

namespace BFCvt

theorem bf16_ne_binary16 : Format.bfloat16 ≠ Format.binary16 := by decide

theorem binary32_ne_binary16 : Format.binary32 ≠ Format.binary16 := by decide

theorem abs_rat_finite {f : Format} (s : Bool) (be m : Nat) :
    (Value.finite s be m : Value f).rat.abs = ((Value.finite s be m : Value f).sig : Rat) * 2 ^ (Value.finite s be m : Value f).qexp := by
  simp only [Value.rat, Value.toRat?, Option.getD_some]
  rw [Rat.mul_assoc]
  exact Grid.abs_signRat_mul s (Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (two_zpow_pos _)))

theorem tiny32 (s : Bool) (be m : Nat) (hm : m < 2 ^ 23) :
    (Value.finite s be m : Value Format.binary32).rat.abs < (2 : Rat) ^ (-126 : Int) ↔ be = 0 := by
  rw [abs_rat_finite]
  have hfb : Format.binary32.fracBits = 23 := rfl
  have hbias : Format.binary32.bias = 127 := rfl
  by_cases hb : be = 0
  · subst hb
    simp only [Value.sig_finite_zero, Value.qexp_finite_zero, iff_true]
    have h1 : (m : Rat) < ((2 ^ 23 : Nat) : Rat) := by exact_mod_cast hm
    have := Rat.mul_lt_mul_of_pos_right h1 (two_zpow_pos (Format.binary32.minQuantumExp))
    rw [← two_zpow_natCast, ← two_zpow_add] at this
    exact this
  · simp only [hb, iff_false, Rat.not_lt]
    rw [Value.sig_finite_pos _ _ hb, Value.qexp_finite_pos _ _ hb, hfb, hbias]
    have h1 : ((2 ^ 23 : Nat) : Rat) ≤ ((2 ^ 23 + m : Nat) : Rat) := by
      exact_mod_cast (show 2 ^ 23 ≤ 2 ^ 23 + m by lia)
    have h2 : (2 : Rat) ^ (-149 : Int) ≤ 2 ^ ((be : Int) - 127 - 23) :=
      two_zpow_le_two_zpow (by lia)
    have h3 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (two_zpow_pos ((be : Int) - 127 - 23)))
    have h4 := Rat.mul_le_mul_of_nonneg_left h2 (show (0 : Rat) ≤ ((2 ^ 23 : Nat) : Rat) by exact_mod_cast Nat.zero_le _)
    rw [← two_zpow_natCast, ← two_zpow_add] at h4
    exact Rat.le_trans h4 h3

theorem flushInput_b32 (env : Env) :
    (aarch64Policy env).flushInput Format.binary32 = bif env.fz then some { denormal := true } else none := by
  simp [aarch64Policy, basePolicy, flushInput, binary32_ne_binary16]

theorem bfcvt_hook (env : Env) (rm : RoundingMode) (a : Bits Format.binary32) :
    (aarch64Policy env).convertHook rm Format.binary32 Format.bfloat16 a = none := by
  simp [aarch64Policy, ahpHook, bf16_ne_binary16, binary32_ne_binary16]

theorem decode_finite_eq {f : Format} {a : Bits f} {s : Bool} {be m : Nat}
    (h : decode a = .finite s be m) : s = a.sign ∧ be = a.bexp ∧ m = a.frac := by
  simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields] at h
  split at h
  · split at h <;> cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

theorem frac_lt32 (a : Bits Format.binary32) : a.frac < 2 ^ 23 := Nat.mod_lt _ (by decide)

theorem ite_abs (q : Rat) : (if q < 0 then -q else q) = q.abs := by
  unfold Rat.abs; split <;> split <;> grind

theorem rat_ne_zero_of_sig {f : Format} {s : Bool} {be m : Nat}
    (h : (Value.finite s be m : Value f).sig ≠ 0) : (Value.finite s be m : Value f).rat ≠ 0 := by
  intro h0
  have := abs_rat_finite (f := f) s be m
  rw [h0] at this
  have hpos : (0 : Rat) < ((Value.finite s be m : Value f).sig : Rat) * 2 ^ (Value.finite s be m : Value f).qexp :=
    Rat.mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h) (two_zpow_pos _)
  rw [← this] at hpos
  exact absurd hpos (by decide)

/-- A value below `2^emin` in magnitude does not overflow when rounded to bfloat16. -/
theorem round_bf16_no_overflow (rm : RoundingMode) {q : Rat} (hq : q.abs < (2 : Rat) ^ (-126 : Int)) :
    (round Format.bfloat16 rm q).2.overflow = false := by
  unfold round roundWith
  split
  · rfl
  · rename_i h0
    simp only []
    have habs : (if decide (q < 0) = true then -q else q) = q.abs := Grid.abs_eq_ite q
    rw [habs]
    obtain ⟨l1, _⟩ := floorLog2_spec (Grid.abs_pos_of_ne h0)
    have hL : floorLog2 q.abs < -126 := two_zpow_lt_two_zpow_iff.mp (Std.lt_of_le_of_lt l1 hq)
    have hQ : Format.bfloat16.quantumExp (floorLog2 q.abs) = -133 := by
      unfold Format.quantumExp; simp [Format.emin, Format.bias, Format.fracBits, Format.bfloat16]; lia
    rw [hQ]
    have hmq : Format.bfloat16.maxQuantumExp = 120 := by decide
    split <;> split <;> (try split) <;> first | rfl | (exfalso; simp_all) | simp_all

theorem flushOutput_bf16 (env : Env) :
    (aarch64Policy env).flushOutput Format.bfloat16 = bif env.fz then some { underflow := true } else none := by
  simp [aarch64Policy, basePolicy, flushOutput, bf16_ne_binary16]

theorem decode_zero32 (s : Bool) : decode (encode (Value.zero s) : Bits Format.binary32) = Value.zero s := by
  cases s <;> decide

theorem round_flags (f : Format) (rm : RoundingMode) (q : Rat) :
    (round f rm q).2.invalid = false ∧ (round f rm q).2.denormal = false ∧
      (round f rm q).2.divByZero = false := by
  unfold round roundWith
  split
  · exact ⟨rfl, rfl, rfl⟩
  · simp only []
    repeat' split
    all_goals first | exact ⟨rfl, rfl, rfl⟩ | simp

theorem isSubnormal_of_decode {a : Bits Format.binary32} :
    a.isSubnormal = (match decode a with | .finite _ be m => decide (be = 0 ∧ m ≠ 0) | _ => false) := by
  simp only [Bits.isSubnormal, Value.isSubnormal]
  cases decode a with
  | finite s be m =>
    by_cases hb : be = 0 <;> by_cases hm : m = 0 <;> simp [Value.cls, hb, hm] <;> rfl
  | inf s => rfl
  | nan s m => simp only [Value.cls]; split <;> rfl

theorem isSNaN_of_decode {a : Bits Format.binary32} :
    a.isSNaN = (match decode a with | .nan _ m => decide (m / Value.quietBit Format.binary32 % 2 ≠ 1) | _ => false) := by
  simp only [Bits.isSNaN, Value.isSNaN]
  cases decode a with
  | finite s be m => simp only [Value.cls]; split <;> (try split) <;> rfl
  | inf s => rfl
  | nan s m => simp only [Value.cls]; split <;> simp_all

theorem enabled_of_underflow_false (env : Env) (fl : Flags) (h : fl.underflow = false) :
    enabled env true fl = enabled env false fl := by
  cases fl; simp_all [enabled, trappable]

theorem finish_congr {α : Type} (impl : TrapImpl) {env env' : Env} (ht : env.traps = env'.traps)
    (flushed : Bool) (r : α × Flags) : finish impl env flushed r = finish impl env' flushed r := by
  unfold finish enabled; rw [ht]

/-- `IEEEFloat.Spec.convert` reads only these fields of the policy. -/
theorem convert_congr {P Q : Policy} {rm : RoundingMode} {src dst : Format}
    (hh : ∀ a, P.convertHook rm src dst a = Q.convertHook rm src dst a)
    (hi : P.flushInput src = Q.flushInput src) (ho : P.flushOutput dst = Q.flushOutput dst)
    (hn : P.nan.convert src dst = Q.nan.convert src dst) (ht : P.tininess = Q.tininess)
    (hu : P.exactTinyUnderflow = Q.exactTinyUnderflow) (hd : P.denormalOperand = Q.denormalOperand)
    (a : Bits src) :
    IEEEFloat.Spec.convert P rm src dst a = IEEEFloat.Spec.convert Q rm src dst a := by
  unfold IEEEFloat.Spec.convert Policy.unpack1 Policy.finite Policy.roundBits Policy.round
    Policy.isTiny Policy.denormalValue
  rw [hh, hi, ho, hn, ht, hu, hd]

end BFCvt

open BFCvt

namespace Spec
open IEEEFloat.Spec

/-- **The controls `bfcvt` reads**: `RMode`, `FZ`, `DN` and `UFE` (which makes
an exact tiny result raise underflow); nothing else of the FPCR. -/
theorem bfcvt_congr {env env' : Env} (hr : env.rmode = env'.rmode) (hz : env.fz = env'.fz)
    (hd : env.dn = env'.dn) (hu : env.ufe = env'.ufe) (a : Bits Format.binary32) :
    bfcvt env a = bfcvt env' a := by
  unfold bfcvt
  rw [show env.mode = env'.mode by simp [Env.mode, hr]]
  apply convert_congr
  · intro a; rw [bfcvt_hook, bfcvt_hook]
  · simp [aarch64Policy, basePolicy, flushInput, binary32_ne_binary16, hz]
  · simp [aarch64Policy, basePolicy, flushOutput, bf16_ne_binary16, hz]
  · simp [aarch64Policy, basePolicy, nanRules, hd]
  · rfl
  · simp [aarch64Policy, basePolicy, hu]
  · rfl

/-- `bfcvt` ignores `FZ16`. -/
theorem bfcvt_fz16 (env : Env) (b : Bool) (a : Bits Format.binary32) :
    bfcvt { env with fz16 := b } a = bfcvt env a :=
  bfcvt_congr (env := { env with fz16 := b }) (env' := env) rfl rfl rfl rfl a

/-- `bfcvt` ignores `AHP`. -/
theorem bfcvt_ahp (env : Env) (b : Bool) (a : Bits Format.binary32) :
    bfcvt { env with ahp := b } a = bfcvt env a :=
  bfcvt_congr (env := { env with ahp := b }) (env' := env) rfl rfl rfl rfl a

/-- The untrapped result and flags do not depend on the trap enables other
than `UFE`. -/
theorem bfcvt_trapEnables (env : Env) (i d o x e : Bool) (a : Bits Format.binary32) :
    bfcvt { env with ioe := i, dze := d, ofe := o, ixe := x, ide := e } a = bfcvt env a :=
  bfcvt_congr (env := { env with ioe := i, dze := d, ofe := o, ixe := x, ide := e }) (env' := env)
    rfl rfl rfl rfl a

theorem bfcvt_noflush (env : Env) (a : Bits Format.binary32)
    (h : ¬(env.fz = true ∧ a.isSubnormal = true)) :
    bfcvt env a = match decode a with
      | .nan _ _ => convertNaN env.dn Format.binary32 Format.bfloat16 a
      | .inf s => (encode (Value.inf s), {})
      | x => (aarch64Policy env).finite Format.bfloat16 env.mode x.rat x.sign := by
  unfold Spec.bfcvt IEEEFloat.Spec.convert
  rw [bfcvt_hook]
  simp only [Policy.unpack1, flushInput_b32]
  cases hz : env.fz
  · simp only [Bool.cond_false]
    cases decode a <;> simp [Policy.denormalValue, aarch64Policy, basePolicy, nanRules, Flags.or_empty]
  · have hs : a.isSubnormal = false := by simpa [hz] using h
    simp only [Bool.cond_true, flushIn, hs, Bool.false_eq_true, ↓reduceIte]
    cases decode a <;> simp [Policy.denormalValue, aarch64Policy, basePolicy, nanRules, Flags.or_empty]

/-- **Rounding**: a finite nonzero operand that is not flushed is rounded to
bfloat16 in the `RMode` direction (`IEEEFloat.round`), with that rounding's
flags, except that underflow is raised for a subnormal operand (the only
operands that are tiny before rounding) that is inexact, or with `UFE` set. -/
theorem bfcvt_finite (env : Env) (a : Bits Format.binary32) {s : Bool} {be m : Nat}
    (hd : decode a = .finite s be m) (h0 : be ≠ 0 ∨ m ≠ 0) (hf : ¬(env.fz = true ∧ be = 0)) :
    bfcvt env a =
      (encode (round Format.bfloat16 env.mode (decode a).rat).1,
        { (round Format.bfloat16 env.mode (decode a).rat).2 with
          underflow := (be == 0) && ((round Format.bfloat16 env.mode (decode a).rat).2.precision || env.ufe) }) := by
  have hsub : ¬(env.fz = true ∧ a.isSubnormal = true) := by
    intro ⟨h1, h2⟩
    simp only [Bits.isSubnormal, hd, Value.isSubnormal, Value.cls] at h2
    exact hf ⟨h1, by split at h2 <;> simp_all⟩
  rw [bfcvt_noflush env a hsub, hd]
  obtain ⟨_, _, hm⟩ := decode_finite_eq hd
  have hm23 : m < 2 ^ 23 := hm ▸ frac_lt32 a
  have hsig : (Value.finite s be m : Value Format.binary32).sig ≠ 0 := by
    have : 0 < 2 ^ Format.binary32.fracBits := Nat.two_pow_pos _
    simp only [Value.sig]; split <;> lia
  have hq := rat_ne_zero_of_sig hsig
  have htiny : isTinyWith .beforeRounding Format.bfloat16 env.mode (Value.finite s be m : Value Format.binary32).rat
      = (be == 0) := by
    simp only [isTinyWith, isTinyBefore, ite_abs]
    have := tiny32 s be m hm23
    have he : Format.bfloat16.emin = -126 := by decide
    rw [he]
    by_cases hb : be = 0 <;> simp_all
  simp only [Policy.finite, hq, ite_false, Policy.roundBits, Policy.round, flushOutput_bf16,
    Policy.isTiny, roundWith_eq]
  have hov : be = 0 → (round Format.bfloat16 env.mode (Value.finite s be m : Value Format.binary32).rat).2.overflow = false := by
    intro hb
    apply round_bf16_no_overflow
    exact (tiny32 s be m hm23).2 hb
  cases hz : env.fz
  · simp only [Bool.cond_false]
    by_cases hb : be = 0
    · have := hov hb
      cases hp : (round Format.bfloat16 env.mode (Value.finite s be m : Value Format.binary32).rat).2.precision <;>
      cases hu : env.ufe <;> simp_all [aarch64Policy, basePolicy]
    · have hb2 : (be == 0) = false := by simpa using hb
      simp [hb2, hq, htiny, aarch64Policy, basePolicy]
  · have hb : be ≠ 0 := fun hb => hf ⟨hz, hb⟩
    have hb2 : (be == 0) = false := by simpa using hb
    simp [hb2, htiny, aarch64Policy, basePolicy]

theorem bfcvt_fz_subnormal (env : Env) (a : Bits Format.binary32) (hz : env.fz = true)
    (ha : a.isSubnormal = true) :
    bfcvt env a = (encode (Value.zero a.sign), { denormal := true }) := by
  unfold Spec.bfcvt IEEEFloat.Spec.convert
  rw [bfcvt_hook]
  simp only [Policy.unpack1, flushInput_b32, hz, Bool.cond_true, flushIn, ha, ite_true, decode_zero32]
  simp [Policy.finite, Value.rat, Value.toRat?, Value.zero, Value.sig, Policy.denormalValue,
    aarch64Policy, basePolicy, Value.sign]
  rfl

/-- The case analysis of `bfcvt`. -/
theorem bfcvt_eq_cases (env : Env) (a : Bits Format.binary32) :
    bfcvt env a =
      if env.fz = true ∧ a.isSubnormal = true then (encode (Value.zero a.sign), { denormal := true })
      else match decode a with
        | .nan _ _ => convertNaN env.dn Format.binary32 Format.bfloat16 a
        | .inf s => (encode (Value.inf s), {})
        | .finite s be m =>
          if be = 0 ∧ m = 0 then (encode (Value.zero s), {})
          else (encode (round Format.bfloat16 env.mode (decode a).rat).1,
            { (round Format.bfloat16 env.mode (decode a).rat).2 with
              underflow := (be == 0) && ((round Format.bfloat16 env.mode (decode a).rat).2.precision || env.ufe) }) := by
  split
  · rename_i h; exact bfcvt_fz_subnormal env a h.1 h.2
  · rename_i h
    cases hd : decode a with
    | finite s be m =>
      simp only []
      split
      · rename_i h0
        rw [bfcvt_noflush env a h, hd]
        obtain ⟨rfl, rfl⟩ := h0
        simp [Policy.finite, Value.rat, Value.toRat?, Value.sig, Value.sign]
      · rename_i h0
        have hf : ¬(env.fz = true ∧ be = 0) := by
          intro ⟨h1, h2⟩
          apply h ⟨h1, ?_⟩
          simp only [Bits.isSubnormal, hd, Value.isSubnormal, Value.cls]
          simp [h2]; lia
        rw [bfcvt_finite env a hd (by lia) hf, hd]
    | inf s => rw [bfcvt_noflush env a h, hd]
    | nan s m => rw [bfcvt_noflush env a h, hd]

theorem bfcvt_invalid (env : Env) (a : Bits Format.binary32) :
    (bfcvt env a).2.invalid = a.isSNaN := by
  rw [bfcvt_eq_cases, isSNaN_of_decode]
  split
  · rename_i h; have h2 := h.2; rw [isSubnormal_of_decode] at h2
    cases hd : decode a <;> simp_all
  · cases hd : decode a with
    | finite s be m => simp only []; split <;> simp [(round_flags ..).1]
    | inf s => rfl
    | nan s m => simp [convertNaN, isSNaN_of_decode, hd]

theorem bfcvt_divByZero (env : Env) (a : Bits Format.binary32) :
    (bfcvt env a).2.divByZero = false := by
  rw [bfcvt_eq_cases]
  split
  · rfl
  · cases decode a with
    | finite s be m => simp only []; split <;> simp [(round_flags ..).2.2]
    | inf s => rfl
    | nan s m => rfl

theorem bfcvt_denormal (env : Env) (a : Bits Format.binary32) :
    (bfcvt env a).2.denormal = (env.fz && a.isSubnormal) := by
  rw [bfcvt_eq_cases]
  split
  · rename_i h; simp [h.1, h.2]
  · rename_i h
    have h' : (env.fz && a.isSubnormal) = false := by
      cases hz : env.fz <;> cases hs : a.isSubnormal <;> simp_all
    rw [h']
    cases decode a with
    | finite s be m => simp only []; split <;> simp [(round_flags ..).2.1]
    | inf s => rfl
    | nan s m => rfl

theorem bfcvt_underflow (env : Env) (a : Bits Format.binary32) :
    (bfcvt env a).2.underflow =
      (!env.fz && a.isSubnormal && ((bfcvt env a).2.precision || env.ufe)) := by
  have hsub := isSubnormal_of_decode (a := a)
  rw [bfcvt_eq_cases]
  by_cases h : env.fz = true ∧ a.isSubnormal = true
  · rw [ite_eq_left h]; simp [h.1]
  · rw [ite_eq_right h, hsub]
    cases hd : decode a with
    | finite s be m =>
      rw [hd] at hsub
      simp only []
      by_cases h0 : be = 0 ∧ m = 0
      · rw [ite_eq_left h0]; simp [h0.2]
      · rw [ite_eq_right h0]
        cases hz : env.fz
        · by_cases hb : be = 0
          · have hm : m ≠ 0 := by lia
            simp [hb, hm]
          · simp [hb]
        · have hb : be ≠ 0 := by
            intro hb; apply h ⟨hz, ?_⟩; rw [hsub]; simp only [decide_eq_true_eq]; lia
          simp [hb]
    | inf s => simp
    | nan s m => simp [convertNaN]

/-- Under `FZ` no underflow is ever raised: subnormal operands are flushed
on input, and every other finite operand is at least `2^-126`, the smallest
bfloat16 normal, so output flushing never applies. -/
theorem bfcvt_underflow_fz (env : Env) (a : Bits Format.binary32) (hz : env.fz = true) :
    (bfcvt env a).2.underflow = false := by
  rw [bfcvt_underflow]; simp [hz]

theorem bfcvt_fz_of_not_subnormal (env : Env) (b : Bool) (a : Bits Format.binary32)
    (hs : a.isSubnormal = false) : bfcvt { env with fz := b } a = bfcvt env a := by
  rw [bfcvt_eq_cases, bfcvt_eq_cases]
  simp only [hs, Bool.false_eq_true, and_false, ite_false]
  rfl

theorem bfcvt_dn_of_not_isNaN (env : Env) (b : Bool) (a : Bits Format.binary32)
    (hn : a.isNaN = false) : bfcvt { env with dn := b } a = bfcvt env a := by
  rw [bfcvt_eq_cases, bfcvt_eq_cases]
  have : ∀ s m, decode a ≠ .nan s m := by
    intro s m h; simp [Bits.isNaN, h, Value.isNaN] at hn
  split
  · rfl
  · cases hd : decode a with
    | nan s m => exact absurd hd (this s m)
    | _ => rfl

/-- A NaN operand: `convertNaN` (`FPConvertNaN`, the top 16 bits of the quieted
NaN, or the default NaN under `DN`), invalid iff it is signalling. -/
theorem bfcvt_nan (env : Env) (a : Bits Format.binary32) (h : a.isNaN = true) :
    bfcvt env a = convertNaN env.dn Format.binary32 Format.bfloat16 a := by
  have hs : a.isSubnormal = false := by
    rw [isSubnormal_of_decode]; simp only [Bits.isNaN] at h
    cases hd : decode a <;> simp_all [Value.isNaN]
  rw [bfcvt_eq_cases, ite_eq_right (by simp [hs])]
  cases hd : decode a <;> simp_all [Bits.isNaN, Value.isNaN]

/-- Under `DN` a NaN operand gives the default NaN `0x7FC0`. -/
theorem bfcvt_nan_dn (env : Env) (a : Bits Format.binary32) (h : a.isNaN = true)
    (hd : env.dn = true) : bfcvt env a = (0x7FC0#16, { invalid := a.isSNaN }) := by
  rw [bfcvt_nan env a h]
  simp only [convertNaN, hd, Bool.cond_true]
  exact Prod.ext (show defaultNaN Format.bfloat16 = (0x7FC0 : Bits Format.bfloat16) by rfl) rfl

/-- A zero operand gives the zero of its sign, exactly. -/
theorem bfcvt_zero (env : Env) (a : Bits Format.binary32) (h : a.isZero = true) :
    bfcvt env a = (encode (Value.zero a.sign), {}) := by
  have hs : a.isSubnormal = false := by
    rw [isSubnormal_of_decode]; simp only [Bits.isZero, Value.isZero] at h
    cases hd : decode a with
    | finite s be m => rw [hd] at h; simp only [Value.cls] at h; split at h <;> (try split at h) <;> simp_all
    | _ => rfl
  rw [bfcvt_eq_cases, ite_eq_right (by simp [hs])]
  simp only [Bits.isZero, Value.isZero] at h
  cases hd : decode a with
  | finite s be m =>
    rw [hd] at h; simp only [Value.cls] at h
    obtain ⟨hs', _, _⟩ := decode_finite_eq hd
    split at h
    · split at h
      · simp_all
      · simp at h
    · simp at h
  | inf s => simp [hd, Value.cls] at h
  | nan s m => simp only [hd, Value.cls] at h; split at h <;> simp at h

/-- An infinite operand gives the infinity of its sign, exactly. -/
theorem bfcvt_inf (env : Env) (a : Bits Format.binary32) {s : Bool} (h : decode a = .inf s) :
    bfcvt env a = (encode (Value.inf s), {}) := by
  have hs : a.isSubnormal = false := by rw [isSubnormal_of_decode, h]
  rw [bfcvt_eq_cases, ite_eq_right (by simp [hs]), h]

end Spec

namespace EnvOps

theorem bfcvt_eq_finish (impl : TrapImpl) (env : Env) (a : Bits Format.binary32) :
    bfcvt impl env a = finish impl env false (Spec.bfcvt env a) := by
  unfold bfcvt flushes
  rw [flushOutput_bf16]
  cases hz : env.fz
  · rfl
  · simp only [Bool.cond_true, Option.isSome_some]
    unfold finish
    rw [enabled_of_underflow_false env _ (Spec.bfcvt_underflow_fz env a hz)]

theorem bfcvt_congr (impl : TrapImpl) {env env' : Env} (hr : env.rmode = env'.rmode)
    (hz : env.fz = env'.fz) (hd : env.dn = env'.dn) (ht : env.traps = env'.traps)
    (a : Bits Format.binary32) : bfcvt impl env a = bfcvt impl env' a := by
  have hu : env.ufe = env'.ufe := congrArg Flags.underflow ht
  rw [bfcvt_eq_finish, bfcvt_eq_finish, finish_congr impl ht,
    Spec.bfcvt_congr hr hz hd hu]

/-- `bfcvt` with traps ignores `FZ16`. -/
theorem bfcvt_fz16 (impl : TrapImpl) (env : Env) (b : Bool) (a : Bits Format.binary32) :
    bfcvt impl { env with fz16 := b } a = bfcvt impl env a :=
  bfcvt_congr impl (env := { env with fz16 := b }) (env' := env) rfl rfl rfl rfl a

/-- `bfcvt` with traps ignores `AHP`. -/
theorem bfcvt_ahp (impl : TrapImpl) (env : Env) (b : Bool) (a : Bits Format.binary32) :
    bfcvt impl { env with ahp := b } a = bfcvt impl env a :=
  bfcvt_congr impl (env := { env with ahp := b }) (env' := env) rfl rfl rfl rfl a

/-- The instruction completes, with the untrapped result and flags, when no
flag it raises is enabled. -/
theorem bfcvt_ok (impl : TrapImpl) (env : Env) (a : Bits Format.binary32)
    (h : FlagSet.first (FlagSet.inter (Spec.bfcvt env a).2 env.traps) = none) :
    bfcvt impl env a = .ok (Spec.bfcvt env a).1 (Spec.bfcvt env a).2 := by
  rw [bfcvt_eq_finish]; unfold finish enabled trappable
  simp only [Bool.cond_false]; rw [h]

end EnvOps

/-! ## Bit examples (docs/SPEC.md, AArch64 `bfcvt`), evaluated by the kernel -/

namespace BFCvt.Examples

/-- Round to nearest, ties to even: `1 + 2^-8` is a tie, kept even. -/
theorem rn_tie : F32.toBF16With .nearestEven (.ofBits 0x3F808000#32) =
    (.ofBits 0x3F80#16, { precision := true }) := by
  decide +kernel
/-- `RMode = RP`: `1 + 2^-23` rounds up. -/
theorem rp_up : F32.toBF16With .up (.ofBits 0x3F800001#32) =
    (.ofBits 0x3F81#16, { precision := true }) := by
  decide +kernel
/-- `RMode = RM`: `-(1 + 2^-23)` rounds down (away from zero). -/
theorem rm_down : F32.toBF16With .down (.ofBits 0xBF800001#32) =
    (.ofBits 0xBF81#16, { precision := true }) := by
  decide +kernel
/-- `RMode = RZ`: truncation. -/
theorem rz_trunc : F32.toBF16With .towardZero (.ofBits 0x3F81FFFF#32) =
    (.ofBits 0x3F81#16, { precision := true }) := by
  decide +kernel
/-- The largest single rounds to infinity in RN, with overflow and inexact. -/
theorem rn_overflow : F32.toBF16With .nearestEven (.ofBits 0x7F7FFFFF#32) =
    (.ofBits 0x7F80#16, { overflow := true, precision := true }) := by
  decide +kernel
/-- In RZ it truncates to the largest bfloat16, without overflow. -/
theorem rz_max : F32.toBF16With .towardZero (.ofBits 0x7F7FFFFF#32) =
    (.ofBits 0x7F7F#16, { precision := true }) := by
  decide +kernel
/-- Tininess before rounding: `0x007F8000` rounds up to `2^-126`, still raising underflow. -/
theorem tiny_before : F32.toBF16With .nearestEven (.ofBits 0x007F8000#32) =
    (.ofBits 0x0080#16, { underflow := true, precision := true }) := by
  decide +kernel
/-- `FZ`: a subnormal operand is flushed, with `IDC` only. -/
theorem fz_flush : F32.toBF16Env { fz := true } (.ofBits 0x807FFFFF#32) =
    .ok (.ofBits 0x8000#16) { denormal := true } := by
  decide +kernel
/-- `FZ16` and `AHP` do not apply. -/
theorem fz16_ahp : F32.toBF16Env { fz16 := true, ahp := true } (.ofBits 0x00010000#32) =
    .ok (.ofBits 0x0001#16) {} := by
  decide +kernel
/-- `DN`: a signalling NaN gives the default NaN, with invalid. -/
theorem dn_snan : F32.toBF16Env { dn := true } (.ofBits 0xFF810000#32) =
    .ok (.ofBits 0x7FC0#16) { invalid := true } := by
  decide +kernel
/-- `UFE`: an exact tiny result traps on underflow. -/
theorem ufe_trap : F32.toBF16Env { ufe := true } (.ofBits 0x00010000#32) =
    .trap { underflow := true } {} := by
  decide +kernel
/-- `FZ` with `IDE`: the input-denormal trap. -/
theorem ide_trap : F32.toBF16Env { fz := true, ide := true } (.ofBits 0x00000001#32) =
    .trap { denormal := true } {} := by
  decide +kernel
/-- `OFE`: the overflow trap; inexact (untrapped) is written. -/
theorem ofe_trap : F32.toBF16Env { ofe := true } (.ofBits 0x7F7FFFFF#32) =
    .trap { overflow := true } { precision := true } := by
  decide +kernel

end BFCvt.Examples

end AArch64Float
