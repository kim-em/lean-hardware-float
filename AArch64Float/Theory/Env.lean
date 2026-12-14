/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.API
public import AArch64Float.Theory
public import AArch64Float.C.Quiet
public import AArch64Float.Consumer
public import AArch64Float.C.NaNRel
public import IEEEFloat.Theory.PolicyBits

@[expose] public section

/-!
# The FPCR/FPSR environment theorems

The AArch64 counterpart of `X86Float.Theory.Env` (PLAN.md, *Theory*,
*Environment*), for the modelled FPCR `Env` and the FPSR cumulative flags.

* **Cumulative flags.**  An outcome adds its flags to FPSR and never clears
  one (`Outcome.fpsr_eq`, `Outcome.fpsr_mono`); along a sequence of
  instructions FPSR only grows and is the starting flags joined with every
  instruction's flags, in any order (`fpsrRun_mono`, `fpsrRun_eq`,
  `fpsrRun_append`, `fpsrRun_swap`); in the FPSR bit layout the update is a
  bitwise OR (`flagsOfFPSR_or_fpsrOfFlags`, `flagsOfFPSR_fpsrOfFlags`).
* **What each instruction reads of FPCR** (`Env.AgreeAt f e₁ e₂`: the same
  `RMode`, `DN`, `UFE` and flush bit for the format, `FZ16` for half and
  `FZ` otherwise).  The arithmetic, fused, min/max instructions at one
  format read nothing else (`fadd_agree`, …, `fmaxnm_agree`), so `AHP` and
  the trap enables other than `UFE` never change their results or flags,
  `FZ16` does not affect single and double, and `FZ` does not affect half
  arithmetic (`Env.agreeAt_ahp`, `agreeAt_traps`, `agreeAt_fz16`,
  `agreeAt_fz_half`); `fcmp`/`fcmpe` and the conversions to integer read
  only the flush bit (`fcmp_flush`, `toFixed_flush`); `scvtf`/`ucvtf` read
  only `RMode` (`scvtf_rmode`, `ucvtf_rmode`); `fcvt` ignores `FZ16`
  (`fcvt_fz16`) and reads `AHP` only with a half side (`fcvt_ahp_irrel`);
  `bfcvt` ignores `FZ16` and `AHP` (`bfcvt_agree`).  The `…Env` outcomes add
  the trap enables (`flushes_eq`).
* **UFE** changes no result bits (`fadd_ufe_bits`, …): only the underflow
  flag of an exact tiny result.
* **DN.**  It changes no result that is not a NaN (`fsub_dn_indep`, …,
  with the existing `fadd_dn_indep`, `fmadd_dn_indep`); with `DN` set every
  NaN result of the arithmetic, fused and min/max instructions, and of
  `fcvt` (with `AHP` clear) and `bfcvt`, is the default NaN
  (`fadd_dn_isNaN`, …, `fcvt_dn_isNaN`, `bfcvt_dn_isNaN`); `fnmul` gives its
  negation (`fnmul_dn_isNaN`).
* **FZ and FZ16.**  Input flushing: under `FZ` a single or double subnormal
  operand is the zero of its sign, raising `IDC`; under `FZ16` a half
  subnormal is, raising nothing (`flushInput_eq`, `unpack1_flush`,
  `unpack2_flush`, `unpack3_flush`, `flushFlags_half`; as instructions
  `fadd_flush`, `fmul_flush`, `fdiv_flush`, `fsqrt_flush`, `fmadd_flush`,
  `compare_flush_operands`, `toFixed_flush_operand`, and `fadd_idc`,
  `fsqrt_idc`, `fmadd_idc`).  Output flushing: a nonzero result tiny before
  rounding is the zero of its sign with `UFC` alone (`round_flush_tiny`);
  otherwise rounding is the unflushed one (`round_flush_not_tiny`,
  `round_noFlush`).
* **AHP** (`fcvt` with a half side only): to half, a NaN gives the zero of
  its sign with `IOC`, under either `DN` (`fcvt_ahp_nan`), an infinity
  `±0x7FFF` with `IOC` (`fcvt_ahp_inf`), a zero the zero (`fcvt_ahp_zero`),
  a finite value whose rounding reaches the `2^17` binade `±0x7FFF` with
  `IOC` alone, no `OFC` or `IXC` (`fcvt_ahp_overflow`);
  `DN` does not affect a conversion to AHP or from exponent field 31
  (`fcvt_ahp_dn_to`, `fcvt_ahp_dn_top`); from half, the exponent field 31
  is the finite `±2^16 · (1 + m/2^10)` (`fcvt_ahp_top`), and no half
  converts to a NaN (`fcvt_ahp_from_not_isNaN`).  The executable integer
  form of the AHP conversions is `AArch64Float.Ref.ahpHookInt`
  (`AArch64Float/RefAHP.lean`), proved equal to `ahpHook`.
* **Trapped exceptions.**  With no trap enabled (`Env.default`, or a
  machine where no enable sticks, `Env.untrapped`) every outcome completes
  (`finish_noTraps`, `finish_untrapped`); a trap happens exactly when an
  enabled trappable exception is raised (`finish_isTrap_iff`), leaves the
  destination unwritten (`finish_result?`), reports the first in the
  pseudocode's priority order (`finish_reported_first`), and the `UFC` of an
  output flush never traps (`finish_flush_underflow`).
* **The default environment**: no flushing, no conversion hook
  (`flushInput_default`, `unpack2_default`, …, `convertHook_default`),
  `Env.ofFPCR 0 = Env.default` (`Env.ofFPCR_zero`).
-/

namespace AArch64Float

open IEEEFloat

variable {f : Format}

/-! ## Flags as sets -/

namespace FlagSet

theorem or_comm (a b : Flags) : (a ||| b) = (b ||| a) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  simp only [HOr.hOr, OrOp.or, Bool.or_comm]

theorem or_assoc (a b c : Flags) : ((a ||| b) ||| c) = (a ||| (b ||| c)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c
  simp only [HOr.hOr, OrOp.or, Bool.or_assoc]

theorem or_empty (a : Flags) : (a ||| {}) = a := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a; simp [HOr.hOr, OrOp.or]

theorem empty_or (a : Flags) : (({} : Flags) ||| a) = a := by
  rw [or_comm]; exact or_empty a

theorem or_self (a : Flags) : (a ||| a) = a := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a; simp [HOr.hOr, OrOp.or]

theorem sub_or_left (a b : Flags) : Sub a (a ||| b) := by
  unfold Sub; rw [← or_assoc, or_self]

theorem sub_or_right (a b : Flags) : Sub b (a ||| b) := by
  rw [or_comm]; exact sub_or_left b a

theorem sub_trans {a b c : Flags} (h₁ : Sub a b) (h₂ : Sub b c) : Sub a c := by
  unfold Sub at *; rw [← h₂, ← or_assoc, h₁]

end FlagSet

/-! ## The cumulative flags -/

namespace Outcome

variable {α : Type}

/-- The flags an outcome writes to FPSR (the flags raised, or for a trap the
flags written). -/
def written : Outcome α → Flags
  | ok _ fl => fl
  | trap _ fl => fl

/-- FPSR after an outcome is the starting flags joined with the flags it
writes: flags accumulate and are never replaced. -/
theorem fpsr_eq (fpsrIn : Flags) (o : Outcome α) : o.fpsr fpsrIn = (fpsrIn ||| o.written) := by
  cases o <;> rfl

/-- No outcome clears a cumulative flag. -/
theorem fpsr_mono (fpsrIn : Flags) (o : Outcome α) : FlagSet.Sub fpsrIn (o.fpsr fpsrIn) := by
  rw [fpsr_eq]; exact FlagSet.sub_or_left _ _

/-- The flags raised by a completed instruction are all in FPSR afterwards. -/
theorem raised_sub (fpsrIn : Flags) (r : α) (fl : Flags) :
    FlagSet.Sub fl ((ok r fl : Outcome α).fpsr fpsrIn) := FlagSet.sub_or_right _ _

end Outcome

/-- FPSR's cumulative flags after a sequence of outcomes, from `fpsrIn`. -/
def fpsrRun {α : Type} (fpsrIn : Flags) (os : List (Outcome α)) : Flags :=
  os.foldl (fun s o => o.fpsr s) fpsrIn

/-- The flags written by a sequence of outcomes. -/
def writtenAll {α : Type} (os : List (Outcome α)) : Flags :=
  os.foldr (fun o s => o.written ||| s) {}

theorem fpsrRun_eq {α : Type} (fpsrIn : Flags) (os : List (Outcome α)) :
    fpsrRun fpsrIn os = (fpsrIn ||| writtenAll os) := by
  induction os generalizing fpsrIn with
  | nil => exact (FlagSet.or_empty _).symm
  | cons o os ih =>
    simp only [fpsrRun, List.foldl_cons, writtenAll, List.foldr_cons] at *
    rw [ih, Outcome.fpsr_eq, FlagSet.or_assoc]

/-- **The cumulative flags are monotone** along a sequence of instructions. -/
theorem fpsrRun_mono {α : Type} (fpsrIn : Flags) (os : List (Outcome α)) :
    FlagSet.Sub fpsrIn (fpsrRun fpsrIn os) := by
  rw [fpsrRun_eq]; exact FlagSet.sub_or_left _ _

theorem fpsrRun_append {α : Type} (fpsrIn : Flags) (os os' : List (Outcome α)) :
    fpsrRun fpsrIn (os ++ os') = fpsrRun (fpsrRun fpsrIn os) os' := by
  simp [fpsrRun, List.foldl_append]

/-- Every flag written by an instruction of the sequence is in FPSR at the end. -/
theorem written_sub_fpsrRun {α : Type} (fpsrIn : Flags) (os : List (Outcome α)) (o : Outcome α)
    (h : o ∈ os) : FlagSet.Sub o.written (fpsrRun fpsrIn os) := by
  rw [fpsrRun_eq]
  refine FlagSet.sub_trans ?_ (FlagSet.sub_or_right _ _)
  induction os with
  | nil => cases h
  | cons p os ih =>
    simp only [writtenAll, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · exact FlagSet.sub_or_left _ _
    · exact FlagSet.sub_trans (ih h) (FlagSet.sub_or_right _ _)

/-- The final flags do not depend on the order of two adjacent instructions. -/
theorem fpsrRun_swap {α : Type} (fpsrIn : Flags) (os os' : List (Outcome α)) (o p : Outcome α) :
    fpsrRun fpsrIn (os ++ o :: p :: os') = fpsrRun fpsrIn (os ++ p :: o :: os') := by
  rw [fpsrRun_append, fpsrRun_append]
  simp only [fpsrRun, List.foldl_cons]
  congr 1
  generalize List.foldl (fun s o => Outcome.fpsr s o) fpsrIn os = s
  rw [Outcome.fpsr_eq, Outcome.fpsr_eq, Outcome.fpsr_eq, Outcome.fpsr_eq,
    FlagSet.or_assoc, FlagSet.or_assoc, FlagSet.or_comm o.written]

/-! ### The FPSR bit layout -/

theorem flagsOfFPSR_fpsrOfFlags (fl : Flags) : flagsOfFPSR (fpsrOfFlags fl) = fl := by
  obtain ⟨a, b, c, d, e, g⟩ := fl
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

theorem flagsOfFPSR_or (x y : BitVec 64) :
    flagsOfFPSR (x ||| y) = (flagsOfFPSR x ||| flagsOfFPSR y) := by
  simp only [flagsOfFPSR, BitVec.getLsbD_or]; rfl

/-- **Accumulation in the FPSR register**: OR-ing an instruction's flags
into FPSR adds exactly those flags to its cumulative flags. -/
theorem flagsOfFPSR_or_fpsrOfFlags (x : BitVec 64) (fl : Flags) :
    flagsOfFPSR (x ||| fpsrOfFlags fl) = (flagsOfFPSR x ||| fl) := by
  rw [flagsOfFPSR_or, flagsOfFPSR_fpsrOfFlags]

/-! ## The default environment -/

theorem Env.ofFPCR_zero : Env.ofFPCR 0 = Env.default := by decide

theorem Env.toFPCR_default : Env.default.toFPCR = 0 := by decide

theorem Env.mode_default : Env.default.mode = .nearestEven := rfl

theorem Env.traps_default : Env.default.traps = {} := rfl

theorem flushInput_default (f : Format) : flushInput Env.default f = none := by
  unfold flushInput; split <;> rfl

theorem flushOutput_default (f : Format) : flushOutput Env.default f = none := by
  unfold flushOutput; split <;> rfl

theorem unpack1_default {α : Type} (a : Bits f) (k : Bits f → α × Flags) :
    (aarch64Policy Env.default).unpack1 a k = k a := by
  unfold Policy.unpack1; rw [show (aarch64Policy Env.default).flushInput f = none from
    flushInput_default f]

theorem unpack2_default {α : Type} (a b : Bits f) (k : Bits f → Bits f → α × Flags) :
    (aarch64Policy Env.default).unpack2 a b k = k a b := by
  unfold Policy.unpack2; rw [show (aarch64Policy Env.default).flushInput f = none from
    flushInput_default f]

theorem unpack3_default {α : Type} (x y z : Bits f) (k : Bits f → Bits f → Bits f → α × Flags) :
    (aarch64Policy Env.default).unpack3 x y z k = k x y z := by
  unfold Policy.unpack3; rw [show (aarch64Policy Env.default).flushInput f = none from
    flushInput_default f]

theorem convertHook_default : (aarch64Policy Env.default).convertHook = fun _ _ _ _ => none := rfl

theorem fcvtPolicy_default : fcvtPolicy Env.default = aarch64Policy Env.default := rfl

/-! ## Trapped exceptions -/

/-- The environment of an implementation without trapping: every trap enable
reads 0 (so `UFE` too). -/
def Env.untrapped (env : Env) : Env :=
  { env with ioe := false, dze := false, ofe := false, ufe := false, ixe := false, ide := false }

theorem Env.traps_untrapped (env : Env) : env.untrapped.traps = {} := rfl

theorem enabled_noTraps {env : Env} (h : env.traps = {}) (flushed : Bool) (fl : Flags) :
    enabled env flushed fl = {} := by
  unfold enabled FlagSet.inter; rw [h]; simp

theorem first_empty : FlagSet.first {} = none := rfl

theorem finish_of_first {α : Type} (impl : TrapImpl) (env : Env) (flushed : Bool) (r : α × Flags)
    (h : FlagSet.first (enabled env flushed r.2) = none) : finish impl env flushed r = .ok r.1 r.2 := by
  unfold finish; rw [h]

/-- **With no trap enabled, every outcome completes**, with the untrapped
result and flags. -/
theorem finish_noTraps {α : Type} (impl : TrapImpl) {env : Env} (h : env.traps = {})
    (flushed : Bool) (r : α × Flags) : finish impl env flushed r = .ok r.1 r.2 :=
  finish_of_first impl env flushed r (by rw [enabled_noTraps h]; rfl)

/-- On an implementation without trapping, every outcome completes. -/
theorem finish_untrapped {α : Type} (impl : TrapImpl) (env : Env) (flushed : Bool) (r : α × Flags) :
    finish impl env.untrapped flushed r = .ok r.1 r.2 :=
  finish_noTraps impl (Env.traps_untrapped env) flushed r

theorem first_eq_none_iff (fl : Flags) : FlagSet.first fl = none ↔ fl = {} := by
  obtain ⟨a, b, c, d, e, g⟩ := fl
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

/-- **A trap is taken exactly when an enabled trappable exception is raised.** -/
theorem finish_isTrap_iff {α : Type} (impl : TrapImpl) (env : Env) (flushed : Bool) (r : α × Flags) :
    (finish impl env flushed r).result? = none ↔ enabled env flushed r.2 ≠ {} := by
  have hf := first_eq_none_iff (enabled env flushed r.2)
  unfold finish
  split
  · rename_i h; simp only [Outcome.result?, reduceCtorEq, false_iff, Classical.not_not]
    exact hf.1 h
  · rename_i e h; simp only [Outcome.result?, true_iff]
    intro h0; rw [hf.2 h0] at h; cases h

/-- A completed outcome is the untrapped one. -/
theorem finish_result? {α : Type} (impl : TrapImpl) (env : Env) (flushed : Bool) (r : α × Flags) :
    (finish impl env flushed r).result? = none ∨ (finish impl env flushed r) = .ok r.1 r.2 := by
  unfold finish; split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A trap reports the first enabled trappable exception, in the
pseudocode's order (input denormal, invalid, divide by zero, underflow,
overflow, inexact), and only enabled trappable exceptions. -/
theorem finish_reported_first {α : Type} (impl : TrapImpl) (env : Env) (flushed : Bool)
    (r : α × Flags) (rep fp : Flags) (h : finish impl env flushed r = .trap rep fp) :
    ∃ e, FlagSet.first (enabled env flushed r.2) = some e ∧ FlagSet.Sub e rep ∧
      FlagSet.Sub rep (enabled env flushed r.2) := by
  have hp := finish_permitted impl env flushed r
  rw [h] at hp
  simp only [Outcome.Permitted] at hp
  cases he : FlagSet.first (enabled env flushed r.2) with
  | none => rw [he] at hp; exact hp.elim
  | some e => rw [he] at hp; exact ⟨e, rfl, hp.1, hp.2.1⟩

/-- **The `UFC` of an output flush never traps**: if the flags raised are
only that underflow, the outcome completes, whatever the trap enables. -/
theorem finish_flush_underflow {α : Type} (impl : TrapImpl) (env : Env) (x : α) :
    finish impl env true (x, { underflow := true }) = .ok x { underflow := true } := by
  apply finish_of_first
  simp [enabled, trappable, FlagSet.inter, FlagSet.first]

/-- Trap enables for exceptions that are not raised are irrelevant. -/
theorem finish_of_disjoint {α : Type} (impl : TrapImpl) (env : Env) (flushed : Bool) (r : α × Flags)
    (h : FlagSet.inter (trappable flushed r.2) env.traps = {}) :
    finish impl env flushed r = .ok r.1 r.2 :=
  finish_of_first impl env flushed r (by unfold enabled; rw [h]; rfl)

/-! ## What each instruction reads of FPCR -/

/-- The flush-to-zero bit of a format: `FZ16` for half, `FZ` otherwise. -/
def Env.flushBit (env : Env) (f : Format) : Bool :=
  if f = Format.binary16 then env.fz16 else env.fz

/-- `e₁` and `e₂` agree on every control a single-format instruction at `f`
reads: `RMode`, `DN`, `UFE` and the flush bit of `f`. -/
structure Env.AgreeAt (f : Format) (e₁ e₂ : Env) : Prop where
  rmode : e₁.rmode = e₂.rmode
  dn : e₁.dn = e₂.dn
  ufe : e₁.ufe = e₂.ufe
  flush : e₁.flushBit f = e₂.flushBit f

namespace Env.AgreeAt

theorem refl (f : Format) (e : Env) : Env.AgreeAt f e e := ⟨rfl, rfl, rfl, rfl⟩

theorem symm {e₁ e₂ : Env} (h : Env.AgreeAt f e₁ e₂) : Env.AgreeAt f e₂ e₁ :=
  ⟨h.rmode.symm, h.dn.symm, h.ufe.symm, h.flush.symm⟩

theorem trans {e₁ e₂ e₃ : Env} (h₁ : Env.AgreeAt f e₁ e₂) (h₂ : Env.AgreeAt f e₂ e₃) :
    Env.AgreeAt f e₁ e₃ :=
  ⟨h₁.rmode.trans h₂.rmode, h₁.dn.trans h₂.dn, h₁.ufe.trans h₂.ufe, h₁.flush.trans h₂.flush⟩

end Env.AgreeAt

/-- `AHP` is not read by single-format instructions. -/
theorem Env.agreeAt_ahp (f : Format) (env : Env) (b : Bool) : Env.AgreeAt f { env with ahp := b } env :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The trap enables other than `UFE` are not read by the untrapped result. -/
theorem Env.agreeAt_traps (f : Format) (env : Env) (ioe dze ofe ixe ide : Bool) :
    Env.AgreeAt f { env with ioe := ioe, dze := dze, ofe := ofe, ixe := ixe, ide := ide } env :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `FZ16` is not read by single- and double-precision instructions. -/
theorem Env.agreeAt_fz16 {f : Format} (hf : f ≠ Format.binary16) (env : Env) (b : Bool) :
    Env.AgreeAt f { env with fz16 := b } env :=
  ⟨rfl, rfl, rfl, by simp [Env.flushBit, hf]⟩

/-- `FZ` is not read by half-precision instructions. -/
theorem Env.agreeAt_fz_half (env : Env) (b : Bool) :
    Env.AgreeAt Format.binary16 { env with fz := b } env :=
  ⟨rfl, rfl, rfl, by simp [Env.flushBit]⟩

/-- The part of a policy that an operation on one format `f` reads (the
conversion hook is not read by such operations). -/
def Policy.forFormat (P : Policy) (f : Format) : Policy :=
  { P with flushInput := fun _ => P.flushInput f, flushOutput := fun _ => P.flushOutput f,
           convertHook := fun _ _ _ _ => none }

theorem forFormat_eq {e₁ e₂ : Env} (h : Env.AgreeAt f e₁ e₂) :
    Policy.forFormat (aarch64Policy e₁) f = Policy.forFormat (aarch64Policy e₂) f := by
  have hfl := h.flush
  unfold Env.flushBit at hfl
  simp only [Policy.forFormat, aarch64Policy, basePolicy, flushInput, flushOutput, h.dn, h.ufe]
  by_cases hf : f = Format.binary16 <;> simp [hf] at hfl ⊢ <;> rw [hfl] <;> exact ⟨rfl, rfl⟩

theorem mode_eq {e₁ e₂ : Env} (h : Env.AgreeAt f e₁ e₂) : e₁.mode = e₂.mode := by
  unfold Env.mode; rw [h.rmode]

section forFormat
variable (P : Policy) (f : Format) (rm : RoundingMode)

theorem add_forFormat (a b : Bits f) :
    IEEEFloat.Spec.add (Policy.forFormat P f) f rm a b = IEEEFloat.Spec.add P f rm a b := rfl
theorem sub_forFormat (a b : Bits f) :
    IEEEFloat.Spec.sub (Policy.forFormat P f) f rm a b = IEEEFloat.Spec.sub P f rm a b := rfl
theorem mul_forFormat (a b : Bits f) :
    IEEEFloat.Spec.mul (Policy.forFormat P f) f rm a b = IEEEFloat.Spec.mul P f rm a b := rfl
theorem div_forFormat (a b : Bits f) :
    IEEEFloat.Spec.div (Policy.forFormat P f) f rm a b = IEEEFloat.Spec.div P f rm a b := rfl
theorem sqrt_forFormat (a : Bits f) :
    IEEEFloat.Spec.sqrt (Policy.forFormat P f) f rm a = IEEEFloat.Spec.sqrt P f rm a := rfl
theorem fma_forFormat (x y z : Bits f) :
    IEEEFloat.Spec.fma (Policy.forFormat P f) f rm x y z = IEEEFloat.Spec.fma P f rm x y z := rfl

end forFormat

section agree
variable {e₁ e₂ : Env} (h : Env.AgreeAt f e₁ e₂)
include h

theorem fadd_agree (a b : Bits f) : Spec.fadd f e₁ a b = Spec.fadd f e₂ a b := by
  unfold Spec.fadd; rw [← add_forFormat, forFormat_eq h, add_forFormat, mode_eq h]
theorem fsub_agree (a b : Bits f) : Spec.fsub f e₁ a b = Spec.fsub f e₂ a b := by
  unfold Spec.fsub; rw [← sub_forFormat, forFormat_eq h, sub_forFormat, mode_eq h]
theorem fmul_agree (a b : Bits f) : Spec.fmul f e₁ a b = Spec.fmul f e₂ a b := by
  unfold Spec.fmul; rw [← mul_forFormat, forFormat_eq h, mul_forFormat, mode_eq h]
theorem fdiv_agree (a b : Bits f) : Spec.fdiv f e₁ a b = Spec.fdiv f e₂ a b := by
  unfold Spec.fdiv; rw [← div_forFormat, forFormat_eq h, div_forFormat, mode_eq h]
theorem fsqrt_agree (a : Bits f) : Spec.fsqrt f e₁ a = Spec.fsqrt f e₂ a := by
  unfold Spec.fsqrt; rw [← sqrt_forFormat, forFormat_eq h, sqrt_forFormat, mode_eq h]
theorem fnmul_agree (a b : Bits f) : Spec.fnmul f e₁ a b = Spec.fnmul f e₂ a b := by
  unfold Spec.fnmul; rw [fmul_agree h]
theorem fmadd_agree (n m a : Bits f) : Spec.fmadd f e₁ n m a = Spec.fmadd f e₂ n m a := by
  unfold Spec.fmadd; rw [← fma_forFormat, forFormat_eq h, fma_forFormat, mode_eq h]
theorem fmsub_agree (n m a : Bits f) : Spec.fmsub f e₁ n m a = Spec.fmsub f e₂ n m a :=
  fmadd_agree h _ _ _
theorem fnmadd_agree (n m a : Bits f) : Spec.fnmadd f e₁ n m a = Spec.fnmadd f e₂ n m a :=
  fmadd_agree h _ _ _
theorem fnmsub_agree (n m a : Bits f) : Spec.fnmsub f e₁ n m a = Spec.fnmsub f e₂ n m a :=
  fmadd_agree h _ _ _

theorem minMax_agree (max : Bool) (a b : Bits f) :
    Spec.minMax f e₁ max a b = Spec.minMax f e₂ max a b := by
  have : ∀ e : Env, Spec.minMax f e max a b =
      (Policy.forFormat (aarch64Policy e) f).unpack2 a b fun a b =>
      match (Policy.forFormat (aarch64Policy e) f).nan.nan2 a b with
      | some r => r
      | none =>
        let c := IEEEFloat.Spec.cmp f a b
        let r := if (bif max then c == .gt else c == .lt) then a else b
        let x := decode r
        if x.isInf then (r, {})
        else if x.isZero then
          (IEEEFloat.Spec.zero f (bif max then a.sign && b.sign else a.sign || b.sign), {})
        else (Policy.forFormat (aarch64Policy e) f).finite f e.mode x.rat x.sign := fun _ => rfl
  rw [this, this, forFormat_eq h, mode_eq h]

theorem fmin_agree (a b : Bits f) : Spec.fmin f e₁ a b = Spec.fmin f e₂ a b := minMax_agree h _ _ _
theorem fmax_agree (a b : Bits f) : Spec.fmax f e₁ a b = Spec.fmax f e₂ a b := minMax_agree h _ _ _
theorem fminnm_agree (a b : Bits f) : Spec.fminnm f e₁ a b = Spec.fminnm f e₂ a b :=
  minMax_agree h _ _ _
theorem fmaxnm_agree (a b : Bits f) : Spec.fmaxnm f e₁ a b = Spec.fmaxnm f e₂ a b :=
  minMax_agree h _ _ _

end agree

/-- The part of a policy that unpacking at `f` reads, with everything else
fixed (the default environment's). -/
def Policy.forUnpack (P : Policy) (f : Format) : Policy :=
  { (basePolicy Env.default) with
      flushInput := (fun _ => P.flushInput f),
      denormalOperand := P.denormalOperand,
      intInvalid := P.intInvalid }

theorem forUnpack_eq {e₁ e₂ : Env} (h : e₁.flushBit f = e₂.flushBit f) :
    Policy.forUnpack (aarch64Policy e₁) f = Policy.forUnpack (aarch64Policy e₂) f := by
  unfold Env.flushBit at h
  simp only [Policy.forUnpack, aarch64Policy, basePolicy, flushInput]
  by_cases hf : f = Format.binary16 <;> simp [hf] at h ⊢ <;> rw [h]

/-- **`fcmp` and `fcmpe` read only the flush bit**: not `RMode`, `DN`, `AHP`
or the trap enables. -/
theorem compare_flush {e₁ e₂ : Env} (h : e₁.flushBit f = e₂.flushBit f) (s : Bool) (a b : Bits f) :
    Spec.compare f e₁ s a b = Spec.compare f e₂ s a b := by
  have : ∀ e : Env, Spec.compare f e s a b =
      (Spec.nzcv (IEEEFloat.Spec.compare (Policy.forUnpack (aarch64Policy e) f) f s a b).1,
        (IEEEFloat.Spec.compare (Policy.forUnpack (aarch64Policy e) f) f s a b).2) := fun _ => rfl
  rw [this, this, forUnpack_eq h]

theorem fcmp_flush {e₁ e₂ : Env} (h : e₁.flushBit f = e₂.flushBit f) (a b : Bits f) :
    Spec.fcmp f e₁ a b = Spec.fcmp f e₂ a b := compare_flush h _ _ _
theorem fcmpe_flush {e₁ e₂ : Env} (h : e₁.flushBit f = e₂.flushBit f) (a b : Bits f) :
    Spec.fcmpe f e₁ a b = Spec.fcmpe f e₂ a b := compare_flush h _ _ _

/-- **The conversions to integer read only the flush bit**: they round in the
instruction's own mode, so not even `RMode` matters. -/
theorem toFixed_flush {e₁ e₂ : Env} (h : e₁.flushBit f = e₂.flushBit f) (rm : RoundingMode)
    (signed : Bool) (w : Nat) (a : Bits f) :
    Spec.toFixed f e₁ rm signed w a = Spec.toFixed f e₂ rm signed w a := by
  have : ∀ e : Env, Spec.toFixed f e rm signed w a =
      IEEEFloat.Spec.toInt (Policy.forUnpack (aarch64Policy e) f) f rm signed w a := fun _ => rfl
  rw [this, this, forUnpack_eq h]

/-- **`scvtf` reads only `RMode`.** -/
theorem scvtf_rmode [hf : f.IsWF] {e₁ e₂ : Env} (h : e₁.rmode = e₂.rmode) {w : Nat} (x : BitVec w) :
    Spec.scvtf f e₁ x = Spec.scvtf f e₂ x := by
  rw [Consumer.scvtf_ref hf.wf, Consumer.scvtf_ref hf.wf]; unfold Env.mode; rw [h]

/-- **`ucvtf` reads only `RMode`.** -/
theorem ucvtf_rmode [hf : f.IsWF] {e₁ e₂ : Env} (h : e₁.rmode = e₂.rmode) {w : Nat} (x : BitVec w) :
    Spec.ucvtf f e₁ x = Spec.ucvtf f e₂ x := by
  rw [Consumer.ucvtf_ref hf.wf, Consumer.ucvtf_ref hf.wf]; unfold Env.mode; rw [h]

/-- `fcvt` reads `RMode`, `FZ`, `DN`, `UFE` and `AHP`. -/
theorem fcvt_agree {e₁ e₂ : Env} (hr : e₁.rmode = e₂.rmode) (hz : e₁.fz = e₂.fz) (hd : e₁.dn = e₂.dn)
    (hu : e₁.ufe = e₂.ufe) (ha : e₁.ahp = e₂.ahp) (src dst : Format) (a : Bits src) :
    Spec.fcvt e₁ src dst a = Spec.fcvt e₂ src dst a := by
  obtain ⟨r₁, fz₁, fz16₁, dn₁, ahp₁, ioe₁, dze₁, ofe₁, ufe₁, ixe₁, ide₁⟩ := e₁
  obtain ⟨r₂, fz₂, fz16₂, dn₂, ahp₂, ioe₂, dze₂, ofe₂, ufe₂, ixe₂, ide₂⟩ := e₂
  simp only at hr hz hd hu ha
  subst hr hz hd hu ha
  rfl

/-- **`fcvt` ignores `FZ16`** (`FPUnpackCV`, `FPRoundCV`). -/
theorem fcvt_fz16 (env : Env) (b : Bool) (src dst : Format) (a : Bits src) :
    Spec.fcvt { env with fz16 := b } src dst a = Spec.fcvt env src dst a :=
  fcvt_agree rfl rfl rfl rfl rfl src dst a

/-- **`fcvt` between single and double ignores `AHP`.** -/
theorem fcvt_ahp_irrel (env : Env) (b : Bool) {src dst : Format} (hs : src ≠ Format.binary16)
    (hd : dst ≠ Format.binary16) (a : Bits src) :
    Spec.fcvt { env with ahp := b } src dst a = Spec.fcvt env src dst a := by
  have hk : ∀ e : Env, (fcvtPolicy e).convertHook e.mode src dst a = none := by
    intro e
    simp [fcvtPolicy, aarch64Policy, ahpHook, hs, hd]
  unfold Spec.fcvt IEEEFloat.Spec.convert
  rw [hk, hk]
  rfl

/-- `bfcvt` reads `RMode`, `FZ`, `DN` and `UFE` (not `FZ16`, not `AHP`). -/
theorem bfcvt_agree {e₁ e₂ : Env} (hr : e₁.rmode = e₂.rmode) (hz : e₁.fz = e₂.fz) (hd : e₁.dn = e₂.dn)
    (hu : e₁.ufe = e₂.ufe) (a : Bits Format.binary32) : Spec.bfcvt e₁ a = Spec.bfcvt e₂ a := by
  have hk : ∀ e : Env, (aarch64Policy e).convertHook e.mode Format.binary32 Format.bfloat16 a = none := by
    intro e
    simp only [aarch64Policy]
    cases e.ahp
    · rfl
    · simp only [ahpHook, Bool.cond_true]
      have h1 : ¬ (Format.bfloat16 = Format.binary16) := by decide
      have h2 : ¬ (Format.binary32 = Format.binary16) := by decide
      simp [h1, h2]
  have : ∀ e : Env, Spec.bfcvt e a =
      IEEEFloat.Spec.convert
        { (aarch64Policy e) with
            convertHook := (fun _ _ _ _ => none),
            flushInput := (fun _ => flushInput e Format.binary32),
            flushOutput := (fun _ => flushOutput e Format.bfloat16) } e.mode Format.binary32 Format.bfloat16 a := by
    intro e
    unfold Spec.bfcvt IEEEFloat.Spec.convert
    rw [hk]
    rfl
  rw [this, this]
  obtain ⟨r₁, fz₁, fz16₁, dn₁, ahp₁, ioe₁, dze₁, ofe₁, ufe₁, ixe₁, ide₁⟩ := e₁
  obtain ⟨r₂, fz₂, fz16₂, dn₂, ahp₂, ioe₂, dze₂, ofe₂, ufe₂, ixe₂, ide₂⟩ := e₂
  simp only at hr hz hd hu
  subst hr hz hd hu
  rfl

/-- Output flushing applies to a format exactly when its flush bit is set,
so the `…Env` outcomes read the trap enables and, through `flushes`, only
the flush bit besides what the untrapped result reads. -/
theorem flushes_eq (env : Env) (f : Format) : EnvOps.flushes (aarch64Policy env) f = env.flushBit f := by
  unfold EnvOps.flushes Env.flushBit
  show (flushOutput env f).isSome = _
  unfold flushOutput
  split <;> cases env.fz16 <;> cases env.fz <;> rfl

/-! ## UFE changes no result bits -/

theorem forFormat_ufe_sameRounding (env : Env) (b : Bool) (f : Format) :
    (Policy.forFormat (aarch64Policy { env with ufe := b }) f).SameRounding
      (Policy.forFormat (aarch64Policy env) f) := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

section ufe
variable (env : Env) (b : Bool)

theorem fadd_ufe_bits (x y : Bits f) : (Spec.fadd f { env with ufe := b } x y).1 = (Spec.fadd f env x y).1 := by
  unfold Spec.fadd; rw [← add_forFormat, ← add_forFormat (aarch64Policy env)]
  exact IEEEFloat.Spec.add_fst (P := Policy.forFormat (aarch64Policy { env with ufe := b }) f)
    (Q := Policy.forFormat (aarch64Policy env) f) rfl (forFormat_ufe_sameRounding env b f) x y
theorem fsub_ufe_bits (x y : Bits f) : (Spec.fsub f { env with ufe := b } x y).1 = (Spec.fsub f env x y).1 := by
  unfold Spec.fsub; rw [← sub_forFormat, ← sub_forFormat (aarch64Policy env)]
  exact IEEEFloat.Spec.sub_fst (P := Policy.forFormat (aarch64Policy { env with ufe := b }) f)
    (Q := Policy.forFormat (aarch64Policy env) f) rfl (forFormat_ufe_sameRounding env b f) x y
theorem fmul_ufe_bits (x y : Bits f) : (Spec.fmul f { env with ufe := b } x y).1 = (Spec.fmul f env x y).1 := by
  unfold Spec.fmul; rw [← mul_forFormat, ← mul_forFormat (aarch64Policy env)]
  exact IEEEFloat.Spec.mul_fst (P := Policy.forFormat (aarch64Policy { env with ufe := b }) f)
    (Q := Policy.forFormat (aarch64Policy env) f) rfl (forFormat_ufe_sameRounding env b f) x y
theorem fdiv_ufe_bits (x y : Bits f) : (Spec.fdiv f { env with ufe := b } x y).1 = (Spec.fdiv f env x y).1 := by
  unfold Spec.fdiv; rw [← div_forFormat, ← div_forFormat (aarch64Policy env)]
  exact IEEEFloat.Spec.div_fst (P := Policy.forFormat (aarch64Policy { env with ufe := b }) f)
    (Q := Policy.forFormat (aarch64Policy env) f) rfl (forFormat_ufe_sameRounding env b f) x y
theorem fsqrt_ufe_bits (x : Bits f) : (Spec.fsqrt f { env with ufe := b } x).1 = (Spec.fsqrt f env x).1 := by
  unfold Spec.fsqrt; rw [← sqrt_forFormat, ← sqrt_forFormat (aarch64Policy env)]
  exact IEEEFloat.Spec.sqrt_fst (P := Policy.forFormat (aarch64Policy { env with ufe := b }) f)
    (Q := Policy.forFormat (aarch64Policy env) f) rfl (forFormat_ufe_sameRounding env b f) x

theorem fma_exactTiny_fst (Q : Policy) (rm : RoundingMode) (x y z : Bits f) :
    (IEEEFloat.Spec.fma { Q with exactTinyUnderflow := b } f rm x y z).1 =
      (IEEEFloat.Spec.fma Q f rm x y z).1 := by
  unfold IEEEFloat.Spec.fma
  refine PolicyBits.unpack3_fst (P := { Q with exactTinyUnderflow := b }) (Q := Q) rfl x y z
    (fun x y z => ?_)
  have hfin := fun q zs => PolicyBits.finite_fst (f := f) (rm := rm)
    (P := { Q with exactTinyUnderflow := b }) (Q := Q) (fun _ => rfl) rfl q zs
  dsimp only
  (repeat' split) <;> simp [Policy.invalid, hfin]

theorem fmadd_ufe_bits (n m a : Bits f) :
    (Spec.fmadd f { env with ufe := b } n m a).1 = (Spec.fmadd f env n m a).1 :=
  fma_exactTiny_fst b (aarch64Policy env) env.mode n m a

theorem minMax_ufe_bits (max : Bool) (x y : Bits f) :
    (Spec.minMax f { env with ufe := b } max x y).1 = (Spec.minMax f env max x y).1 := by
  have e : aarch64Policy { env with ufe := b } =
      { aarch64Policy env with
          exactTinyUnderflow := b
          convertHook := (aarch64Policy { env with ufe := b }).convertHook } := rfl
  unfold Spec.minMax Spec.minMaxCore
  rw [e]
  generalize (aarch64Policy { env with ufe := b }).convertHook = h
  generalize aarch64Policy env = Q
  refine PolicyBits.unpack2_fst (P := { Q with exactTinyUnderflow := b, convertHook := h }) (Q := Q) rfl x y
    (fun x y => ?_)
  have hfin := fun q zs => PolicyBits.finite_fst (f := f) (rm := env.mode)
    (P := { Q with exactTinyUnderflow := b, convertHook := h }) (Q := Q) (fun _ => rfl) rfl q zs
  dsimp only
  (repeat' split) <;> first | rfl | exact hfin _ _

/-- With `AHP` clear, `UFE` does not change `fcvt`'s result bits. -/
theorem fcvt_ufe_bits (hahp : env.ahp = false) (src dst : Format) (a : Bits src) :
    (Spec.fcvt { env with ufe := b } src dst a).1 = (Spec.fcvt env src dst a).1 := by
  unfold Spec.fcvt
  refine IEEEFloat.Spec.convert_fst (P := fcvtPolicy { env with ufe := b }) (Q := fcvtPolicy env)
    rfl ⟨fun _ _ => rfl, rfl, rfl, ?_⟩ a
  funext rm src dst a; simp [fcvtPolicy, aarch64Policy, hahp]

end ufe

/-! ## DN -/

section dn
variable [hf : f.IsWF] (env : Env)

/-- `DN` does not change `fsub` on non-NaN operands with a non-NaN result. -/
theorem fsub_dn_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.fsub f env a b).1.isNaN = false) :
    Spec.fsub f { env with dn := !env.dn } a b = Spec.fsub f env a b :=
  fsub_indep env _ (nanRules_lawful (!env.dn)) a b ha hb hr

/-- `DN` does not change `fmul` on non-NaN operands with a non-NaN result. -/
theorem fmul_dn_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.fmul f env a b).1.isNaN = false) :
    Spec.fmul f { env with dn := !env.dn } a b = Spec.fmul f env a b :=
  fmul_indep env _ (nanRules_lawful (!env.dn)) a b ha hb hr

/-- `DN` does not change `fdiv` on non-NaN operands with a non-NaN result. -/
theorem fdiv_dn_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.fdiv f env a b).1.isNaN = false) :
    Spec.fdiv f { env with dn := !env.dn } a b = Spec.fdiv f env a b :=
  fdiv_indep env _ (nanRules_lawful (!env.dn)) a b ha hb hr

/-- `DN` does not change `fsqrt` of a non-NaN operand with a non-NaN result. -/
theorem fsqrt_dn_indep (a : Bits f) (ha : a.isNaN = false)
    (hr : (Spec.fsqrt f env a).1.isNaN = false) :
    Spec.fsqrt f { env with dn := !env.dn } a = Spec.fsqrt f env a :=
  fsqrt_indep env _ (nanRules_lawful (!env.dn)) a ha hr

end dn

/-- NaN processing under `DN` gives the default NaN. -/
theorem selectNaN_dn {ops : List (Bits f)} {r : Bits f × Flags} (hr : selectNaN true ops = some r) :
    r.1 = defaultNaN f := by
  unfold selectNaN at hr
  split at hr
  · cases hr; rfl
  · split at hr
    · cases hr; rfl
    · cases hr

theorem isNaN_of_decode_isZero {a : Bits f} (h : (decode a).isZero = true) : a.isNaN = false := by
  unfold Bits.isNaN; unfold Value.isZero at h
  generalize decode a = v at *
  cases v with
  | finite s be m => rfl
  | inf _ => rfl
  | nan _ _ => simp only [Value.cls] at h; split at h <;> cases h

theorem zero_isNaN (hf : f.WF) (s : Bool) : (IEEEFloat.Spec.zero f s).isNaN = false :=
  C.isNaN_encode (C.zero_valid hf s) rfl

theorem sqrtPosP_isNaN (hf : f.WF) (P : Policy) (rm : RoundingMode) (x : Rat) :
    (IEEEFloat.Spec.sqrtPosP P f rm x).1.isNaN = false := by
  have hr : ∀ t, (IEEEFloat.Spec.sqrtPosWith t f rm x).1.isNaN = false := fun t => by
    unfold IEEEFloat.Spec.sqrtPosWith
    exact C.isNaN_encode (round_valid hf rm _) (round_not_nan hf rm _)
  unfold IEEEFloat.Spec.sqrtPosP
  split
  · exact C.cond_prop (fun r : Bits f × Flags => r.1.isNaN = false) _ (hr P.tininess) (hr P.tininess)
  · split
    · exact zero_isNaN hf false
    · exact hr _

/-- Close one row of an operation's case split for "a NaN result is the
default NaN": the default NaN itself, or a result that is not a NaN. -/
local macro "dn_row" : tactic => `(tactic| ((try dsimp only); first
  | (intro _; rfl)
  | (intro h; rw [C.inf_isNaN] at h; cases h)
  | (intro h; rw [zero_isNaN ‹_›] at h; cases h)
  | (intro h; rw [(C.policy_finite _ ‹_› _ _ _).1] at h; cases h)
  | (intro h; rw [isNaN_of_decode_isZero ‹_›] at h; cases h)
  | (rename_i heq; have h' := congrArg Prod.fst heq; dsimp only at h'; rw [← h']; intro h;
     first
     | (rw [(C.policy_finite _ ‹_› _ _ _).1] at h; cases h)
     | (rw [sqrtPosP_isNaN ‹_›] at h; cases h))))

section dnNaN
variable (hf : f.WF) (env : Env) (hdn : env.dn = true) (rm : RoundingMode)
include hf hdn

theorem add_dn_isNaN (a b : Bits f) :
    (IEEEFloat.Spec.add (aarch64Policy env) f rm a b).1.isNaN = true →
      (IEEEFloat.Spec.add (aarch64Policy env) f rm a b).1 = defaultNaN f := by
  unfold IEEEFloat.Spec.add
  refine C.unpack2_prop _ (fun r : Bits f => r.isNaN = true → r = defaultNaN f) a b _
    (fun a b _ _ => ?_)
  split
  · rename_i r h; intro _; rw [C.nan2_eq, hdn] at h; exact selectNaN_dn h
  · repeat' split
    all_goals dn_row

theorem sub_dn_isNaN (a b : Bits f) :
    (IEEEFloat.Spec.sub (aarch64Policy env) f rm a b).1.isNaN = true →
      (IEEEFloat.Spec.sub (aarch64Policy env) f rm a b).1 = defaultNaN f := by
  unfold IEEEFloat.Spec.sub
  refine C.unpack2_prop _ (fun r : Bits f => r.isNaN = true → r = defaultNaN f) a b _
    (fun a b _ _ => ?_)
  split
  · rename_i r h; intro _; rw [C.nan2_eq, hdn] at h; exact selectNaN_dn h
  · repeat' split
    all_goals dn_row

theorem mul_dn_isNaN (a b : Bits f) :
    (IEEEFloat.Spec.mul (aarch64Policy env) f rm a b).1.isNaN = true →
      (IEEEFloat.Spec.mul (aarch64Policy env) f rm a b).1 = defaultNaN f := by
  unfold IEEEFloat.Spec.mul
  refine C.unpack2_prop _ (fun r : Bits f => r.isNaN = true → r = defaultNaN f) a b _
    (fun a b _ _ => ?_)
  split
  · rename_i r h; intro _; rw [C.nan2_eq, hdn] at h; exact selectNaN_dn h
  · repeat' split
    all_goals dn_row

theorem div_dn_isNaN (a b : Bits f) :
    (IEEEFloat.Spec.div (aarch64Policy env) f rm a b).1.isNaN = true →
      (IEEEFloat.Spec.div (aarch64Policy env) f rm a b).1 = defaultNaN f := by
  unfold IEEEFloat.Spec.div
  refine C.unpack2_prop _ (fun r : Bits f => r.isNaN = true → r = defaultNaN f) a b _
    (fun a b _ _ => ?_)
  split
  · rename_i r h; intro _; rw [C.nan2_eq, hdn] at h; exact selectNaN_dn h
  · repeat' split
    all_goals dn_row

theorem sqrt_dn_isNaN (a : Bits f) :
    (IEEEFloat.Spec.sqrt (aarch64Policy env) f rm a).1.isNaN = true →
      (IEEEFloat.Spec.sqrt (aarch64Policy env) f rm a).1 = defaultNaN f := by
  unfold IEEEFloat.Spec.sqrt
  refine C.unpack1_prop _ (fun r : Bits f => r.isNaN = true → r = defaultNaN f) a _
    (fun a _ => ?_)
  split
  · rename_i r h; intro _; rw [C.nan1_eq, hdn] at h; exact selectNaN_dn h
  · repeat' split
    all_goals dn_row

theorem fma_dn_isNaN (x y z : Bits f) :
    (IEEEFloat.Spec.fma (aarch64Policy env) f rm x y z).1.isNaN = true →
      (IEEEFloat.Spec.fma (aarch64Policy env) f rm x y z).1 = defaultNaN f := by
  unfold IEEEFloat.Spec.fma
  refine C.unpack3_prop _ (fun r : Bits f => r.isNaN = true → r = defaultNaN f) x y z _
    (fun x y z _ _ _ => ?_)
  dsimp only
  split
  · rename_i r h
    rw [C.nan3_eq, hdn] at h
    exact C.cond_prop (fun r : Bits f × Flags => r.1.isNaN = true → r.1 = defaultNaN f) _
      (fun _ => rfl) (fun _ => selectNaN_dn h)
  · repeat' split
    all_goals dn_row

theorem minMax_dn_isNaN (max : Bool) (a b : Bits f) :
    (Spec.minMax f env max a b).1.isNaN = true → (Spec.minMax f env max a b).1 = defaultNaN f := by
  unfold Spec.minMax
  refine C.unpack2_prop _ (fun r : Bits f => r.isNaN = true → r = defaultNaN f) a b _
    (fun a b _ _ => ?_)
  split
  · rename_i r h; intro _; rw [C.nan2_eq, hdn] at h; exact selectNaN_dn h
  · rename_i h
    have ha := selectNaN_none_isNaN h a (by simp)
    have hb := selectNaN_none_isNaN h b (by simp)
    unfold Spec.minMaxCore
    dsimp only
    obtain ⟨r, hr, hrn⟩ : ∃ r, (if (bif max then IEEEFloat.Spec.cmp f a b == .gt
        else IEEEFloat.Spec.cmp f a b == .lt) = true then a else b) = r ∧ r.isNaN = false :=
      ⟨_, rfl, by split <;> assumption⟩
    rw [hr]
    split
    · intro h; rw [hrn] at h; cases h
    · split
      · intro h; rw [zero_isNaN hf] at h; cases h
      · intro h; rw [(C.policy_finite _ hf _ _ _).1] at h; cases h

/-- With `AHP` clear, a NaN result of a conversion under `DN` is the default
NaN. -/
theorem convert_dn_isNaN (hahp : env.ahp = false) {src : Format} (a : Bits src) :
    (IEEEFloat.Spec.convert (aarch64Policy env) rm src f a).1.isNaN = true →
      (IEEEFloat.Spec.convert (aarch64Policy env) rm src f a).1 = defaultNaN f := by
  unfold IEEEFloat.Spec.convert
  have hh : (aarch64Policy env).convertHook rm src f a = none := by simp [aarch64Policy, hahp]
  rw [hh]
  dsimp only
  refine C.unpack1_prop _ (fun r : Bits f => r.isNaN = true → r = defaultNaN f) a _ (fun a _ => ?_)
  split
  · intro _; show (convertNaN env.dn src f a).1 = _; rw [hdn]; rfl
  · intro h; rw [C.isNaN_encode (v := Value.inf _) trivial rfl] at h; cases h
  · intro h; rw [(C.policy_finite _ hf _ _ _).1] at h; cases h

end dnNaN

section dnSpec
variable [hf : f.IsWF] (env : Env) (hdn : env.dn = true)
include hdn

/-- **Under `DN`, every NaN result of `fadd` is the default NaN** (and
likewise below for the other arithmetic, fused, min/max instructions and
`fcvt`/`bfcvt` with `AHP` clear). -/
theorem fadd_dn_isNaN (a b : Bits f) (h : (Spec.fadd f env a b).1.isNaN = true) :
    (Spec.fadd f env a b).1 = defaultNaN f := add_dn_isNaN hf.wf env hdn _ a b h
theorem fsub_dn_isNaN (a b : Bits f) (h : (Spec.fsub f env a b).1.isNaN = true) :
    (Spec.fsub f env a b).1 = defaultNaN f := sub_dn_isNaN hf.wf env hdn _ a b h
theorem fmul_dn_isNaN (a b : Bits f) (h : (Spec.fmul f env a b).1.isNaN = true) :
    (Spec.fmul f env a b).1 = defaultNaN f := mul_dn_isNaN hf.wf env hdn _ a b h
theorem fdiv_dn_isNaN (a b : Bits f) (h : (Spec.fdiv f env a b).1.isNaN = true) :
    (Spec.fdiv f env a b).1 = defaultNaN f := div_dn_isNaN hf.wf env hdn _ a b h
theorem fsqrt_dn_isNaN (a : Bits f) (h : (Spec.fsqrt f env a).1.isNaN = true) :
    (Spec.fsqrt f env a).1 = defaultNaN f := sqrt_dn_isNaN hf.wf env hdn _ a h
theorem fmadd_dn_isNaN (n m a : Bits f) (h : (Spec.fmadd f env n m a).1.isNaN = true) :
    (Spec.fmadd f env n m a).1 = defaultNaN f := fma_dn_isNaN hf.wf env hdn _ n m a h
theorem fmsub_dn_isNaN (n m a : Bits f) (h : (Spec.fmsub f env n m a).1.isNaN = true) :
    (Spec.fmsub f env n m a).1 = defaultNaN f := fma_dn_isNaN hf.wf env hdn _ _ m a h
theorem fnmadd_dn_isNaN (n m a : Bits f) (h : (Spec.fnmadd f env n m a).1.isNaN = true) :
    (Spec.fnmadd f env n m a).1 = defaultNaN f := fma_dn_isNaN hf.wf env hdn _ _ m _ h
theorem fnmsub_dn_isNaN (n m a : Bits f) (h : (Spec.fnmsub f env n m a).1.isNaN = true) :
    (Spec.fnmsub f env n m a).1 = defaultNaN f := fma_dn_isNaN hf.wf env hdn _ n m _ h
theorem fmin_dn_isNaN (a b : Bits f) (h : (Spec.fmin f env a b).1.isNaN = true) :
    (Spec.fmin f env a b).1 = defaultNaN f := minMax_dn_isNaN hf.wf env hdn _ a b h
theorem fmax_dn_isNaN (a b : Bits f) (h : (Spec.fmax f env a b).1.isNaN = true) :
    (Spec.fmax f env a b).1 = defaultNaN f := minMax_dn_isNaN hf.wf env hdn _ a b h
theorem fminnm_dn_isNaN (a b : Bits f) (h : (Spec.fminnm f env a b).1.isNaN = true) :
    (Spec.fminnm f env a b).1 = defaultNaN f := minMax_dn_isNaN hf.wf env hdn _ _ _ h
theorem fmaxnm_dn_isNaN (a b : Bits f) (h : (Spec.fmaxnm f env a b).1.isNaN = true) :
    (Spec.fmaxnm f env a b).1 = defaultNaN f := minMax_dn_isNaN hf.wf env hdn _ _ _ h

/-- `fnmul` negates after NaN processing: under `DN` its NaN result is the
default NaN with the sign bit set. -/
theorem fnmul_dn_isNaN (a b : Bits f) (h : (Spec.fnmul f env a b).1.isNaN = true) :
    (Spec.fnmul f env a b).1 = Spec.fneg f (defaultNaN f) := by
  have h' : (Spec.fmul f env a b).1.isNaN = true := by
    have := C.isNaN_neg (Spec.fmul f env a b).1; unfold Spec.fnmul Spec.fneg at h
    rw [this] at h; exact h
  show Spec.fneg f (Spec.fmul f env a b).1 = _
  rw [fmul_dn_isNaN env hdn a b h']

end dnSpec

/-- Under `DN` (with `AHP` clear), every NaN result of `fcvt` is the default NaN. -/
theorem fcvt_dn_isNaN {src dst : Format} [hf : dst.IsWF] (env : Env) (hdn : env.dn = true)
    (hahp : env.ahp = false) (a : Bits src) (h : (Spec.fcvt env src dst a).1.isNaN = true) :
    (Spec.fcvt env src dst a).1 = defaultNaN dst :=
  convert_dn_isNaN hf.wf { env with fz16 := false } hdn _ hahp a h

/-- Under `DN`, every NaN result of `bfcvt` is the default NaN. -/
theorem bfcvt_dn_isNaN (env : Env) (hdn : env.dn = true) (a : Bits Format.binary32)
    (h : (Spec.bfcvt env a).1.isNaN = true) : (Spec.bfcvt env a).1 = defaultNaN Format.bfloat16 := by
  have hk : (aarch64Policy env).convertHook env.mode Format.binary32 Format.bfloat16 a =
      (aarch64Policy { env with ahp := false }).convertHook env.mode Format.binary32 Format.bfloat16 a := by
    simp only [aarch64Policy]
    cases env.ahp
    · rfl
    · simp only [ahpHook, Bool.cond_true]
      have h1 : ¬ (Format.bfloat16 = Format.binary16) := by decide
      have h2 : ¬ (Format.binary32 = Format.binary16) := by decide
      simp [h1, h2]
  have e : Spec.bfcvt env a = IEEEFloat.Spec.convert (aarch64Policy { env with ahp := false }) env.mode
      Format.binary32 Format.bfloat16 a := by
    unfold Spec.bfcvt IEEEFloat.Spec.convert; rw [hk]; rfl
  rw [e] at h ⊢
  exact convert_dn_isNaN (by decide) { env with ahp := false } hdn _ rfl a h


/-! ## FZ and FZ16 -/

/-- An operand after input flushing under `fl?` (the policy's `flushInput`
at the operand's format): a subnormal becomes the zero of its sign. -/
def flushOp (fl? : Option Flags) (a : Bits f) : Bits f :=
  match fl? with
  | none => a
  | some _ => if a.isSubnormal then encode (Value.zero a.sign) else a

/-- The flags input flushing of one operand raises under `fl?`. -/
def flushFlags (fl? : Option Flags) (a : Bits f) : Flags :=
  match fl? with
  | none => {}
  | some fl => if a.isSubnormal then fl else {}

/-- **Input flushing** (`FPUnpackBase`): for half, `FZ16`, raising nothing;
for every other format, `FZ`, raising `IDC`. -/
theorem flushInput_eq (env : Env) (f : Format) :
    (aarch64Policy env).flushInput f =
      if f = Format.binary16 then (bif env.fz16 then some {} else none)
      else bif env.fz then some { denormal := true } else none := rfl

/-- **Output flushing** (`FPRoundBase`): `FZ16` for half, `FZ` otherwise,
raising `UFC` only. -/
theorem flushOutput_eq (env : Env) (f : Format) :
    (aarch64Policy env).flushOutput f =
      if f = Format.binary16 then (bif env.fz16 then some { underflow := true } else none)
      else bif env.fz then some { underflow := true } else none := rfl

theorem flushInput_isSome (env : Env) (f : Format) :
    ((aarch64Policy env).flushInput f).isSome = env.flushBit f := by
  rw [flushInput_eq]; unfold Env.flushBit
  split <;> cases env.fz16 <;> cases env.fz <;> rfl

theorem flushOutput_isSome (env : Env) (f : Format) :
    ((aarch64Policy env).flushOutput f).isSome = env.flushBit f := by
  rw [flushOutput_eq]; unfold Env.flushBit
  split <;> cases env.fz16 <;> cases env.fz <;> rfl

theorem flushInput_of_flushBit {env : Env} {f : Format} (h : env.flushBit f = true) :
    ∃ fl, (aarch64Policy env).flushInput f = some fl := by
  have := flushInput_isSome env f; rw [h] at this
  exact Option.isSome_iff_exists.mp this

theorem flushInput_of_not_flushBit {env : Env} {f : Format} (h : env.flushBit f = false) :
    (aarch64Policy env).flushInput f = none := by
  have := flushInput_isSome env f; rw [h] at this
  exact Option.not_isSome_iff_eq_none.mp (by simp [this])

theorem flushInput_not_half {env : Env} {f : Format} (hh : f ≠ Format.binary16)
    (hfz : env.fz = true) : (aarch64Policy env).flushInput f = some { denormal := true } := by
  rw [flushInput_eq, ite_eq_right hh, hfz]; rfl

theorem flushInput_half {env : Env} (hfz : env.fz16 = true) :
    (aarch64Policy env).flushInput Format.binary16 = some {} := by
  rw [flushInput_eq, ite_eq_left rfl, hfz]; rfl

theorem zero_not_subnormal (hf : f.WF) (s : Bool) : (encode (Value.zero s : Value f)).isSubnormal = false := by
  unfold Bits.isSubnormal; rw [decode_encode (C.zero_valid hf s)]; rfl

theorem flushOp_subnormal {fl : Flags} {a : Bits f} (ha : a.isSubnormal = true) :
    flushOp (some fl) a = encode (Value.zero a.sign) := by simp [flushOp, ha]

theorem flushOp_not_subnormal (fl? : Option Flags) {a : Bits f} (ha : a.isSubnormal = false) :
    flushOp fl? a = a := by cases fl? <;> simp [flushOp, ha]

theorem flushFlags_not_subnormal (fl? : Option Flags) {a : Bits f} (ha : a.isSubnormal = false) :
    flushFlags fl? a = {} := by cases fl? <;> simp [flushFlags, ha]

/-- `unpack1` is the continuation on the flushed operand, with the flushing
flags added. -/
theorem unpack1_flush (P : Policy) {α : Type} (a : Bits f) (k : Bits f → α × Flags) :
    P.unpack1 a k = ((k (flushOp (P.flushInput f) a)).1,
      (k (flushOp (P.flushInput f) a)).2 ||| flushFlags (P.flushInput f) a) := by
  unfold Policy.unpack1 flushOp flushFlags flushIn
  cases h : P.flushInput f
  · simp only [FlagSet.or_empty]
  · cases ha : a.isSubnormal <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> rfl

theorem unpack2_flush (P : Policy) {α : Type} (a b : Bits f) (k : Bits f → Bits f → α × Flags) :
    P.unpack2 a b k =
      let a' := flushOp (P.flushInput f) a
      let b' := flushOp (P.flushInput f) b
      ((k a' b').1, (k a' b').2 ||| flushFlags (P.flushInput f) a ||| flushFlags (P.flushInput f) b) := by
  unfold Policy.unpack2 flushOp flushFlags flushIn
  cases h : P.flushInput f
  · simp only [FlagSet.or_empty]
  · cases ha : a.isSubnormal <;> cases hb : b.isSubnormal <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] <;> rfl

theorem unpack3_flush (P : Policy) {α : Type} (x y z : Bits f)
    (k : Bits f → Bits f → Bits f → α × Flags) :
    P.unpack3 x y z k =
      let x' := flushOp (P.flushInput f) x
      let y' := flushOp (P.flushInput f) y
      let z' := flushOp (P.flushInput f) z
      ((k x' y' z').1, (k x' y' z').2 ||| flushFlags (P.flushInput f) x |||
        flushFlags (P.flushInput f) y ||| flushFlags (P.flushInput f) z) := by
  unfold Policy.unpack3 flushOp flushFlags flushIn
  cases h : P.flushInput f
  · simp only [FlagSet.or_empty]
  · cases hx : x.isSubnormal <;> cases hy : y.isSubnormal <;> cases hz : z.isSubnormal <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] <;> rfl

/-- With the flush bit clear, unpacking is the identity. -/
theorem unpack2_noFlush {env : Env} (h : env.flushBit f = false) {α : Type} (a b : Bits f)
    (k : Bits f → Bits f → α × Flags) : (aarch64Policy env).unpack2 a b k = k a b := by
  unfold Policy.unpack2; rw [flushInput_of_not_flushBit h]

theorem or_denormal (a b : Flags) : (a ||| b).denormal = (a.denormal || b.denormal) := rfl

section fz
variable (hf : f.WF) {env : Env} (hfz : env.flushBit f = true)
include hf hfz

theorem flushOp_flushOp (a : Bits f) :
    flushOp ((aarch64Policy env).flushInput f) (flushOp ((aarch64Policy env).flushInput f) a) =
      flushOp ((aarch64Policy env).flushInput f) a := by
  obtain ⟨fl, hfl⟩ := flushInput_of_flushBit hfz
  rw [hfl]
  cases ha : a.isSubnormal
  · rw [flushOp_not_subnormal _ ha, flushOp_not_subnormal _ ha]
  · rw [flushOp_subnormal ha, flushOp_not_subnormal _ (zero_not_subnormal hf _)]

/-- **Under the flush bit, a subnormal operand of a two-operand instruction
behaves as the zero of its sign** (the result bits; `IDC` is
`unpack2_denormal`). -/
theorem unpack2_fst_flushOp {α : Type} (a b : Bits f) (k : Bits f → Bits f → α × Flags) :
    ((aarch64Policy env).unpack2 a b k).1 =
      ((aarch64Policy env).unpack2 (flushOp ((aarch64Policy env).flushInput f) a)
        (flushOp ((aarch64Policy env).flushInput f) b) k).1 := by
  rw [unpack2_flush, unpack2_flush]; dsimp only
  rw [flushOp_flushOp hf hfz, flushOp_flushOp hf hfz]

theorem unpack1_fst_flushOp {α : Type} (a : Bits f) (k : Bits f → α × Flags) :
    ((aarch64Policy env).unpack1 a k).1 =
      ((aarch64Policy env).unpack1 (flushOp ((aarch64Policy env).flushInput f) a) k).1 := by
  rw [unpack1_flush, unpack1_flush]; dsimp only
  rw [flushOp_flushOp hf hfz]

theorem unpack3_fst_flushOp {α : Type} (x y z : Bits f) (k : Bits f → Bits f → Bits f → α × Flags) :
    ((aarch64Policy env).unpack3 x y z k).1 =
      ((aarch64Policy env).unpack3 (flushOp ((aarch64Policy env).flushInput f) x)
        (flushOp ((aarch64Policy env).flushInput f) y)
        (flushOp ((aarch64Policy env).flushInput f) z) k).1 := by
  rw [unpack3_flush, unpack3_flush]; dsimp only
  rw [flushOp_flushOp hf hfz, flushOp_flushOp hf hfz, flushOp_flushOp hf hfz]

/-- `fadd` under the flush bit: a subnormal operand is the zero of its sign. -/
theorem fadd_flush (a b : Bits f) (ha : a.isSubnormal = true) :
    (Spec.fadd f env a b).1 = (Spec.fadd f env (encode (Value.zero a.sign)) b).1 := by
  unfold Spec.fadd IEEEFloat.Spec.add
  rw [unpack2_fst_flushOp hf hfz a, unpack2_fst_flushOp hf hfz (encode _)]
  obtain ⟨fl, hfl⟩ := flushInput_of_flushBit hfz
  rw [hfl, flushOp_subnormal ha, flushOp_not_subnormal _ (zero_not_subnormal hf _)]

theorem fmul_flush (a b : Bits f) (ha : a.isSubnormal = true) :
    (Spec.fmul f env a b).1 = (Spec.fmul f env (encode (Value.zero a.sign)) b).1 := by
  unfold Spec.fmul IEEEFloat.Spec.mul
  rw [unpack2_fst_flushOp hf hfz a, unpack2_fst_flushOp hf hfz (encode _)]
  obtain ⟨fl, hfl⟩ := flushInput_of_flushBit hfz
  rw [hfl, flushOp_subnormal ha, flushOp_not_subnormal _ (zero_not_subnormal hf _)]

theorem fdiv_flush (a b : Bits f) (hb : b.isSubnormal = true) :
    (Spec.fdiv f env a b).1 = (Spec.fdiv f env a (encode (Value.zero b.sign))).1 := by
  unfold Spec.fdiv IEEEFloat.Spec.div
  rw [unpack2_fst_flushOp hf hfz a b, unpack2_fst_flushOp hf hfz a (encode _)]
  obtain ⟨fl, hfl⟩ := flushInput_of_flushBit hfz
  rw [hfl, flushOp_subnormal hb, flushOp_not_subnormal _ (zero_not_subnormal hf _)]

theorem fsqrt_flush (a : Bits f) (ha : a.isSubnormal = true) :
    (Spec.fsqrt f env a).1 = (Spec.fsqrt f env (encode (Value.zero a.sign))).1 := by
  unfold Spec.fsqrt IEEEFloat.Spec.sqrt
  rw [unpack1_fst_flushOp hf hfz a, unpack1_fst_flushOp hf hfz (encode _)]
  obtain ⟨fl, hfl⟩ := flushInput_of_flushBit hfz
  rw [hfl, flushOp_subnormal ha, flushOp_not_subnormal _ (zero_not_subnormal hf _)]

theorem fmadd_flush (n m a : Bits f) (ha : a.isSubnormal = true) :
    (Spec.fmadd f env n m a).1 = (Spec.fmadd f env n m (encode (Value.zero a.sign))).1 := by
  unfold Spec.fmadd IEEEFloat.Spec.fma
  rw [unpack3_fst_flushOp hf hfz n m a, unpack3_fst_flushOp hf hfz n m (encode _)]
  obtain ⟨fl, hfl⟩ := flushInput_of_flushBit hfz
  rw [hfl, flushOp_subnormal ha, flushOp_not_subnormal _ (zero_not_subnormal hf _)]

/-- `fcmp`/`fcmpe` compare the flushed operands: under the flush bit a
subnormal compares as a zero. -/
theorem compare_flush_operands (sig : Bool) (a b : Bits f) (ha : a.isSubnormal = true) :
    (Spec.compare f env sig a b).1 = (Spec.compare f env sig (encode (Value.zero a.sign)) b).1 := by
  unfold Spec.compare IEEEFloat.Spec.compare
  dsimp only
  rw [unpack2_fst_flushOp hf hfz a, unpack2_fst_flushOp hf hfz (encode _)]
  obtain ⟨fl, hfl⟩ := flushInput_of_flushBit hfz
  rw [hfl, flushOp_subnormal ha, flushOp_not_subnormal _ (zero_not_subnormal hf _)]

/-- The conversions to integer convert the flushed operand. -/
theorem toFixed_flush_operand (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f)
    (ha : a.isSubnormal = true) :
    (Spec.toFixed f env rm signed w a).1 =
      (Spec.toFixed f env rm signed w (encode (Value.zero a.sign))).1 := by
  unfold Spec.toFixed IEEEFloat.Spec.toInt
  rw [unpack1_fst_flushOp hf hfz a, unpack1_fst_flushOp hf hfz (encode _)]
  obtain ⟨fl, hfl⟩ := flushInput_of_flushBit hfz
  rw [hfl, flushOp_subnormal ha, flushOp_not_subnormal _ (zero_not_subnormal hf _)]

end fz

/-- **`IDC`**: under `FZ`, a subnormal single or double (non-half) operand of
a two-operand instruction raises the input-denormal flag. -/
theorem unpack2_denormal {env : Env} (hh : f ≠ Format.binary16) (hfz : env.fz = true)
    {α : Type} (a b : Bits f) (k : Bits f → Bits f → α × Flags)
    (hs : a.isSubnormal = true ∨ b.isSubnormal = true) :
    ((aarch64Policy env).unpack2 a b k).2.denormal = true := by
  rw [unpack2_flush, flushInput_not_half hh hfz]
  simp only [or_denormal, flushFlags]
  rcases hs with h | h <;> simp [h]

theorem unpack1_denormal {env : Env} (hh : f ≠ Format.binary16) (hfz : env.fz = true)
    {α : Type} (a : Bits f) (k : Bits f → α × Flags) (ha : a.isSubnormal = true) :
    ((aarch64Policy env).unpack1 a k).2.denormal = true := by
  rw [unpack1_flush, flushInput_not_half hh hfz]
  simp [or_denormal, flushFlags, ha]

theorem unpack3_denormal {env : Env} (hh : f ≠ Format.binary16) (hfz : env.fz = true)
    {α : Type} (x y z : Bits f) (k : Bits f → Bits f → Bits f → α × Flags)
    (hs : x.isSubnormal = true ∨ y.isSubnormal = true ∨ z.isSubnormal = true) :
    ((aarch64Policy env).unpack3 x y z k).2.denormal = true := by
  rw [unpack3_flush, flushInput_not_half hh hfz]
  simp only [or_denormal, flushFlags]
  rcases hs with h | h | h <;> simp [h]

/-- `fadd` under `FZ` raises `IDC` for a subnormal operand (single, double). -/
theorem fadd_idc {env : Env} (hh : f ≠ Format.binary16) (hfz : env.fz = true) (a b : Bits f)
    (hs : a.isSubnormal = true ∨ b.isSubnormal = true) : (Spec.fadd f env a b).2.denormal = true :=
  unpack2_denormal hh hfz a b _ hs

theorem fmadd_idc {env : Env} (hh : f ≠ Format.binary16) (hfz : env.fz = true) (n m a : Bits f)
    (hs : n.isSubnormal = true ∨ m.isSubnormal = true ∨ a.isSubnormal = true) :
    (Spec.fmadd f env n m a).2.denormal = true :=
  unpack3_denormal hh hfz n m a _ hs

theorem fsqrt_idc {env : Env} (hh : f ≠ Format.binary16) (hfz : env.fz = true) (a : Bits f)
    (ha : a.isSubnormal = true) : (Spec.fsqrt f env a).2.denormal = true :=
  unpack1_denormal hh hfz a _ ha

/-- Under `FZ16` a half subnormal operand raises nothing: the flushing flags
are empty. -/
theorem flushFlags_half {env : Env} (hfz : env.fz16 = true) (a : Bits Format.binary16) :
    flushFlags ((aarch64Policy env).flushInput Format.binary16) a = {} := by
  rw [flushInput_half hfz]; simp only [flushFlags, ite_self]

/-- **Output flushing of a tiny result**: with the flush bit set, a nonzero
result tiny before rounding is the zero of its sign, with `UFC` alone. -/
theorem round_flush_tiny {env : Env} (hfz : env.flushBit f = true) (rm : RoundingMode) {q : Rat}
    (hq : q ≠ 0) (ht : isTinyWith .beforeRounding f rm q = true) :
    (aarch64Policy env).round f rm q = (Value.zero (decide (q < 0)), { underflow := true }) := by
  have : (aarch64Policy env).flushOutput f = some { underflow := true } := by
    rw [flushOutput_eq]; unfold Env.flushBit at hfz
    split <;> rename_i h <;> simp only [h, ite_true, ite_false] at hfz <;> rw [hfz] <;> rfl
  unfold Policy.round; rw [this]; dsimp only
  rw [ite_eq_left ⟨hq, ht⟩]

/-- With the flush bit set, a result that is zero or not tiny rounds as
without flushing (and never raises the exact-tiny underflow of `UFE`). -/
theorem round_flush_not_tiny {env : Env} (hfz : env.flushBit f = true) (rm : RoundingMode) {q : Rat}
    (ht : ¬ (q ≠ 0 ∧ isTinyWith .beforeRounding f rm q = true)) :
    (aarch64Policy env).round f rm q = roundWith .beforeRounding f rm q := by
  obtain ⟨fl, hfl⟩ : ∃ fl, (aarch64Policy env).flushOutput f = some fl := by
    have := flushOutput_isSome env f; rw [hfz] at this; exact Option.isSome_iff_exists.mp this
  unfold Policy.round; rw [hfl]; dsimp only
  rw [show (aarch64Policy env).tininess = .beforeRounding from rfl, ite_eq_right ht]

/-- With the flush bit clear, rounding is IEEE rounding with tininess
before rounding, plus the exact-tiny underflow of `UFE`. -/
theorem round_noFlush {env : Env} (hfz : env.flushBit f = false) (rm : RoundingMode) (q : Rat) :
    (aarch64Policy env).round f rm q =
      let r := roundWith .beforeRounding f rm q
      bif env.ufe && (aarch64Policy env).isTiny f rm q then (r.1, { r.2 with underflow := true })
      else r := by
  have : (aarch64Policy env).flushOutput f = none := by
    have := flushOutput_isSome env f; rw [hfz] at this
    exact Option.not_isSome_iff_eq_none.mp (by simp [this])
  unfold Policy.round; rw [this]; rfl


/-! ## AHP -/

theorem isSubnormal_of_decode_nan {a : Bits f} {s : Bool} {m : Nat} (h : decode a = .nan s m) :
    a.isSubnormal = false := by
  unfold Bits.isSubnormal; rw [h]; simp only [Value.isSubnormal, Value.cls]; split <;> rfl

theorem isSubnormal_of_decode_inf {a : Bits f} {s : Bool} (h : decode a = .inf s) :
    a.isSubnormal = false := by
  unfold Bits.isSubnormal; rw [h]; rfl

theorem decode_flushOp_finite (hf : f.WF) (fl? : Option Flags) {a : Bits f}
    (ha : ∃ s e m, decode a = .finite s e m) : ∃ s e m, decode (flushOp fl? a) = .finite s e m := by
  cases fl? with
  | none => exact ha
  | some fl =>
    simp only [flushOp]
    split
    · rw [decode_encode (C.zero_valid hf _)]; exact ⟨_, _, _, rfl⟩
    · exact ha

section ahp
variable (env : Env) (hahp : env.ahp = true)
include hahp

/-- With `AHP` set, `fcvt` to half from another format is `toAHP`. -/
theorem fcvt_ahp_to {src : Format} (hs : src ≠ Format.binary16) (a : Bits src) :
    Spec.fcvt env src Format.binary16 a =
      toAHP { env with fz16 := false } env.mode src Format.binary16 a := by
  unfold Spec.fcvt IEEEFloat.Spec.convert
  have : (fcvtPolicy env).convertHook env.mode src Format.binary16 a =
      some (toAHP { env with fz16 := false } env.mode src Format.binary16 a) := by
    simp [fcvtPolicy, aarch64Policy, hahp, ahpHook, hs]
  rw [this]

/-- With `AHP` set, `fcvt` from a half of exponent field 31 to another format
is `fromAHPTop`: the finite `±2^16 · (1 + m/2^10)`, rounded. -/
theorem fcvt_ahp_top {dst : Format} (hd : dst ≠ Format.binary16) (a : Bits Format.binary16)
    (he : a.bexp = 31) :
    Spec.fcvt env Format.binary16 dst a =
      fromAHPTop { env with fz16 := false } env.mode dst a.sign a.frac := by
  unfold Spec.fcvt IEEEFloat.Spec.convert
  have : (fcvtPolicy env).convertHook env.mode Format.binary16 dst a =
      some (fromAHPTop { env with fz16 := false } env.mode dst a.sign a.frac) := by
    simp [fcvtPolicy, aarch64Policy, hahp, ahpHook, hd, he]
  rw [this]

/-- **AHP, NaN to half**: the zero of the NaN's sign, with `IOC`, whatever
`DN` is. -/
theorem fcvt_ahp_nan {src : Format} (hs : src ≠ Format.binary16) (a : Bits src) {s : Bool} {m : Nat}
    (hn : decode a = .nan s m) :
    Spec.fcvt env src Format.binary16 a =
      (BitVec.ofNat Format.binary16.width (bif s then 0x8000 else 0), { invalid := true }) := by
  rw [fcvt_ahp_to env hahp hs]
  unfold toAHP
  rw [unpack1_flush, flushOp_not_subnormal _ (isSubnormal_of_decode_nan hn),
    flushFlags_not_subnormal _ (isSubnormal_of_decode_nan hn)]
  simp only [hn, FlagSet.or_empty]

/-- **AHP, infinity to half**: `sign : Ones(15)`, with `IOC`. -/
theorem fcvt_ahp_inf {src : Format} (hs : src ≠ Format.binary16) (a : Bits src) {s : Bool}
    (hn : decode a = .inf s) :
    Spec.fcvt env src Format.binary16 a =
      (BitVec.ofNat Format.binary16.width (ahpMax s), { invalid := true }) := by
  rw [fcvt_ahp_to env hahp hs]
  unfold toAHP
  rw [unpack1_flush, flushOp_not_subnormal _ (isSubnormal_of_decode_inf hn),
    flushFlags_not_subnormal _ (isSubnormal_of_decode_inf hn)]
  simp only [hn, FlagSet.or_empty]

/-- **AHP, zero to half**: the zero of its sign, no flags. -/
theorem fcvt_ahp_zero {src : Format} (hs : src ≠ Format.binary16) (a : Bits src) {s : Bool}
    (hz : decode a = .finite s 0 0) :
    Spec.fcvt env src Format.binary16 a =
      (BitVec.ofNat Format.binary16.width (bif s then 0x8000 else 0), {}) := by
  have hsub : a.isSubnormal = false := by unfold Bits.isSubnormal; rw [hz]; rfl
  rw [fcvt_ahp_to env hahp hs]
  unfold toAHP
  rw [unpack1_flush, flushOp_not_subnormal _ hsub, flushFlags_not_subnormal _ hsub]
  simp only [hz, FlagSet.or_empty]
  rfl

/-- **AHP, finite overflow to half**: a finite nonzero source that is not
tiny for half (`2^-14 ≤ |q|`) and whose rounding with the AHP precision and
an unbounded exponent (`roundWith .beforeRounding ahpRoundFmt`, biased
exponent 31 for `[1, 2)`) reaches the `2^17` binade (biased exponent 48 or
more, or beyond `ahpRoundFmt`) gives `sign : Ones(15)`, the AHP largest
magnitude, with `IOC` alone: no `OFC`, no `IXC`. -/
theorem fcvt_ahp_overflow {src : Format} (hs : src ≠ Format.binary16) (a : Bits src)
    (ha : a.isSubnormal = false) (hz : (decode a).isZero = false)
    (hnan : (decode a).isNaN = false) (hinf : ∀ s, decode a ≠ .inf s)
    (hbig : ¬ (if (decode a).rat < 0 then -(decode a).rat else (decode a).rat) <
      (2 : Rat) ^ Format.binary16.emin)
    (hr : ∀ s be m fl, roundWith .beforeRounding ahpRoundFmt env.mode (decode a).rat =
      (.finite s be m, fl) → 48 ≤ be) :
    Spec.fcvt env src Format.binary16 a =
      (BitVec.ofNat Format.binary16.width
        (ahpMax (roundWith .beforeRounding ahpRoundFmt env.mode (decode a).rat).1.sign),
       { invalid := true }) := by
  rw [fcvt_ahp_to env hahp hs]
  unfold toAHP
  rw [unpack1_flush, flushOp_not_subnormal _ ha, flushFlags_not_subnormal _ ha, FlagSet.or_empty]
  obtain ⟨s, e, m, hd⟩ : ∃ s e m, decode a = .finite s e m := by
    revert hnan hinf; cases decode a with
    | finite s e m => intros; exact ⟨s, e, m, rfl⟩
    | inf s => intro _ h; exact absurd rfl (h s)
    | nan s m => intro h; simp [Value.isNaN] at h
  rw [hd] at hz hbig hr ⊢
  simp only [hz, Bool.false_eq_true, ite_false, hbig]
  generalize hR : roundWith .beforeRounding ahpRoundFmt env.mode (Value.finite s e m).rat = R at hr
  obtain ⟨v, fl⟩ := R
  cases v with
  | finite s' be m' =>
    have := hr s' be m' fl rfl
    simp only [this, ite_true]; rfl
  | inf s' => rfl
  | nan s' m' => rfl

/-- **`DN` does not affect a conversion to AHP.** -/
theorem fcvt_ahp_dn_to (d : Bool) {src : Format} (hs : src ≠ Format.binary16) (a : Bits src) :
    Spec.fcvt { env with dn := d } src Format.binary16 a = Spec.fcvt env src Format.binary16 a := by
  rw [fcvt_ahp_to env hahp hs, fcvt_ahp_to { env with dn := d } hahp hs]
  rfl

/-- **`DN` does not affect a conversion from an AHP half of exponent field 31.** -/
theorem fcvt_ahp_dn_top (d : Bool) {dst : Format} (hd : dst ≠ Format.binary16)
    (a : Bits Format.binary16) (he : a.bexp = 31) :
    Spec.fcvt { env with dn := d } Format.binary16 dst a = Spec.fcvt env Format.binary16 dst a := by
  rw [fcvt_ahp_top env hahp hd a he, fcvt_ahp_top { env with dn := d } hahp hd a he]
  rfl

/-- **Under AHP no half converts to a NaN**: exponent field 31 is finite. -/
theorem fcvt_ahp_from_not_isNaN {dst : Format} (hf : dst.WF) (hd : dst ≠ Format.binary16)
    (a : Bits Format.binary16) : (Spec.fcvt env Format.binary16 dst a).1.isNaN = false := by
  by_cases he : a.bexp = 31
  · rw [fcvt_ahp_top env hahp hd a he]; unfold fromAHPTop
    exact (C.policy_finite _ hf _ _ _).1
  · unfold Spec.fcvt IEEEFloat.Spec.convert
    have hk : (fcvtPolicy env).convertHook env.mode Format.binary16 dst a = none := by
      simp [fcvtPolicy, aarch64Policy, hahp, ahpHook, hd, he]
    rw [hk]; dsimp only
    rw [unpack1_flush]; dsimp only
    have ha : ∃ s e m, decode a = .finite s e m := by
      refine ⟨a.sign, a.bexp, a.frac, ?_⟩
      simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
      rw [ite_eq_right (by intro h; exact he (by rw [h]; rfl))]
    obtain ⟨s, e, m, hv⟩ := decode_flushOp_finite (by decide) ((fcvtPolicy env).flushInput _) ha
    rw [hv]
    exact (C.policy_finite _ hf _ _ _).1

end ahp

end AArch64Float
