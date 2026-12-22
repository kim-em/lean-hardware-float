/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Exec.Basic
public import X86Float.X87.Theory.Arith
public import IEEEFloat.Theory.Monotone
public import IEEEFloat.Theory.ErrorBounds
public import IEEEFloat.Theory.Characterisation
public import IEEEFloat.Theory.Tininess

open IEEEFloat

@[expose] public section

/-!
# Theory of the full control word

* **Masked projection** (`exec…_masked`, `…Env_iff`): with every
  exception masked, precision control extended and no fault pending,
  each `exec…` is the masked operation `Masked.…Env`.
* **Sticky status** (`exec…_sticky`): the flags, `ES` and `B` never
  decrease, and the control word is never changed.
* **No write** (`resolve_…`, `execFst32_noWrite` …): an unmasked
  invalid, divide-by-zero or denormal exception leaves an arithmetic or
  store destination unwritten (`fld` excepted for the denormal), and an
  unmasked overflow or underflow leaves a memory destination unwritten.
* **Priority** (`resolve_invalid`, `resolve_divByZero`, `resolve_denormal`,
  `resolve_overflow`, `resolve_underflow`, `resolve_noUnmasked`): the
  raised set is the observed priority closure.
* **`C1`**: `C1 = 0` with an unmasked invalid, divide-by-zero or denormal,
  and with an unmasked overflow or underflow to memory; `fisttp` always
  clears it; the rebiased result's `C1` is that of its rounding.
* **Precision control**: rounding at `PC` is `round` at `⟨15, p⟩`, its
  80-bit encoding is exact (`pcRoundBits_decode`), it is monotone
  (`pcRoundBits_mono`), and at `PC` extended it is the masked rounding
  (`pcFinite_extended`, `arithPC_extended`).
* **Rebias** (`rebias_flags`): for every scaled value in the extended
  normal range the rebiased rounding raises neither overflow nor
  underflow; `arithExact_rebias_overflow` and `arithExact_rebias_underflow`
  show that every exact result that overflows, or is tiny, lands in that
  range after the scaling (through `arithExact_range`), and
  `execArith_rebias_overflow` states it from the flag `execArith` tests
  (`arithPC_overflow`, `arithExact_of_overflow`).
-/

namespace X86Float
namespace X87

/-! ## Masks -/

theorem masks_of_allMasked {cw : BitVec 16} (h : allMasked (masksOf cw) = true) :
    (masksOf cw).invalid = true ∧ (masksOf cw).denormal = true ∧ (masksOf cw).divByZero = true ∧
      (masksOf cw).overflow = true ∧ (masksOf cw).underflow = true ∧ (masksOf cw).precision = true := by
  unfold allMasked at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h; exact ⟨a, b, c, d, e, f⟩

theorem unmaskedOf_allMasked {cw : BitVec 16} (h : allMasked (masksOf cw) = true) (fl : Flags) :
    unmaskedOf cw fl = {} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := masks_of_allMasked h
  unfold unmaskedOf; simp [h1, h2, h3, h4, h5, h6]

theorem anyFlag_empty : anyFlag {} = false := rfl

theorem raise_masked {cw : BitVec 16} (h : allMasked (masksOf cw) = true) (sw : SW) (fl : Flags)
    (c1 : Bool) : sw.raise cw fl c1 = { sw with flags := sw.flags ||| fl, c1 := c1 } := by
  unfold SW.raise; rw [unmaskedOf_allMasked h]; simp [anyFlag_empty]

/-! ## `resolve`: the priority closure -/

section Resolve
variable {α : Type} (cw : BitVec 16) (sw : SW) (r : α × Status) (deWrites tiny : Bool)
  (rebias : Option (Bool → α × Status))

/-- With every exception masked, the masked result. -/
theorem resolve_masked (h : allMasked (masksOf cw) = true) :
    resolve cw sw r deWrites tiny rebias = ⟨some r.1, sw.raise cw r.2.flags r.2.c1, true⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := masks_of_allMasked h
  unfold resolve; simp [h1, h2, h3, h4, h5]

/-- **Invalid, unmasked**: nothing written, `IE` alone, `C1 = 0`. -/
theorem resolve_invalid (h : r.2.flags.invalid = true) (hm : (masksOf cw).invalid = false) :
    resolve cw sw r deWrites tiny rebias = ⟨none, sw.raise cw { invalid := true } false, false⟩ := by
  unfold resolve; simp [h, hm]

/-- **Divide-by-zero, unmasked** (no unmasked invalid): nothing written,
`ZE` alone, `C1 = 0`. -/
theorem resolve_divByZero (hi : (r.2.flags.invalid && !(masksOf cw).invalid) = false)
    (h : r.2.flags.divByZero = true) (hm : (masksOf cw).divByZero = false) :
    resolve cw sw r deWrites tiny rebias = ⟨none, sw.raise cw { divByZero := true } false, false⟩ := by
  unfold resolve; simp only [hi]; simp [h, hm]

/-- **Denormal operand, unmasked** (no higher unmasked condition): `DE`
alone; written only by a load (`deWrites`), with its `C1`, otherwise
`C1 = 0`. -/
theorem resolve_denormal (hi : (r.2.flags.invalid && !(masksOf cw).invalid) = false)
    (hz : (r.2.flags.divByZero && !(masksOf cw).divByZero) = false)
    (h : r.2.flags.denormal = true) (hm : (masksOf cw).denormal = false) :
    resolve cw sw r deWrites tiny rebias =
      if deWrites then ⟨some r.1, sw.raise cw { denormal := true } r.2.c1, true⟩
      else ⟨none, sw.raise cw { denormal := true } false, false⟩ := by
  unfold resolve; simp only [hi, hz]; cases deWrites <;> simp [h, hm]

/-- No higher condition than overflow is unmasked. -/
def NoHigh (cw : BitVec 16) (fl : Flags) : Prop :=
  (fl.invalid && !(masksOf cw).invalid) = false ∧ (fl.divByZero && !(masksOf cw).divByZero) = false ∧
    (fl.denormal && !(masksOf cw).denormal) = false

/-- **Overflow, unmasked**: a register destination gets the rebiased result
with `OE`, the masked `DE` and the rebiased rounding's flags and `C1`; a
memory destination is not written, `OE` alone, `C1 = 0`. -/
theorem resolve_overflow (hh : NoHigh cw r.2.flags) (h : r.2.flags.overflow = true)
    (hm : (masksOf cw).overflow = false) :
    resolve cw sw r deWrites tiny rebias =
      match rebias with
      | some g => ⟨some (g true).1,
          sw.raise cw ({ denormal := r.2.flags.denormal, overflow := true } ||| (g true).2.flags)
            (g true).2.c1, true⟩
      | none => ⟨none, sw.raise cw { overflow := true } false, false⟩ := by
  obtain ⟨hi, hz, hd⟩ := hh
  unfold resolve; simp only [hi, hz, hd]; cases rebias <;> simp [h, hm]

/-- **Underflow, unmasked** (a tiny result, exact or not; no higher
condition, no unmasked overflow): as for overflow, with `UE`. -/
theorem resolve_underflow (hh : NoHigh cw r.2.flags)
    (ho : (r.2.flags.overflow && !(masksOf cw).overflow) = false) (h : tiny = true)
    (hm : (masksOf cw).underflow = false) :
    resolve cw sw r deWrites tiny rebias =
      match rebias with
      | some g => ⟨some (g false).1,
          sw.raise cw ({ denormal := r.2.flags.denormal, underflow := true } ||| (g false).2.flags)
            (g false).2.c1, true⟩
      | none => ⟨none, sw.raise cw { underflow := true } false, false⟩ := by
  obtain ⟨hi, hz, hd⟩ := hh
  unfold resolve; simp only [hi, hz, hd, ho]; cases rebias <;> simp [h, hm]

/-- **Otherwise** (in particular an unmasked precision exception alone):
the masked result, flags and `C1`. -/
theorem resolve_noUnmasked (hh : NoHigh cw r.2.flags)
    (ho : (r.2.flags.overflow && !(masksOf cw).overflow) = false)
    (hu : (tiny && !(masksOf cw).underflow) = false) :
    resolve cw sw r deWrites tiny rebias = ⟨some r.1, sw.raise cw r.2.flags r.2.c1, true⟩ := by
  obtain ⟨hi, hz, hd⟩ := hh
  unfold resolve; simp only [hi, hz, hd, ho, hu]; simp

/-- A memory destination (no rebias, no write on a denormal) is written
only with no unmasked invalid, divide-by-zero, denormal, overflow or
underflow. -/
theorem resolve_mem_dest_some (h : (resolve cw sw r false tiny none).dest.isSome = true) :
    (r.2.flags.invalid && !(masksOf cw).invalid) = false ∧
      (r.2.flags.divByZero && !(masksOf cw).divByZero) = false ∧
      (r.2.flags.denormal && !(masksOf cw).denormal) = false ∧
      (r.2.flags.overflow && !(masksOf cw).overflow) = false ∧
      (tiny && !(masksOf cw).underflow) = false := by
  revert h; unfold resolve; dsimp only
  by_cases hi : (r.2.flags.invalid && !(masksOf cw).invalid) = true
  · simp [hi]
  by_cases hz : (r.2.flags.divByZero && !(masksOf cw).divByZero) = true
  · simp [hi, hz]
  by_cases hd : (r.2.flags.denormal && !(masksOf cw).denormal) = true
  · simp [hi, hz, hd]
  by_cases ho : (r.2.flags.overflow && !(masksOf cw).overflow) = true
  · simp [hi, hz, hd, ho]
  by_cases hu : (tiny && !(masksOf cw).underflow) = true
  · simp [hi, hz, hd, ho, hu]
  simp only [Bool.not_eq_true] at hi hz hd ho hu
  simp [hi, hz, hd, ho, hu]

/-- `pops` is whether the destination is written. -/
theorem resolve_pops : (resolve cw sw r deWrites tiny rebias).pops =
    (resolve cw sw r deWrites tiny rebias).dest.isSome := by
  unfold resolve; dsimp only
  split
  · rfl
  split
  · rfl
  split
  · split <;> rfl
  split
  · split <;> rfl
  split
  · split <;> rfl
  rfl

/-- `C1` is 0 whenever the destination is not written. -/
theorem resolve_c1_of_none (h : (resolve cw sw r deWrites tiny rebias).dest = none) :
    (resolve cw sw r deWrites tiny rebias).sw.c1 = false := by
  revert h; unfold resolve; dsimp only
  split
  · intro; rfl
  split
  · intro; rfl
  split
  · split
    · simp
    · intro; rfl
  split
  · split
    · simp
    · intro; rfl
  split
  · split
    · simp
    · intro; rfl
  simp

end Resolve

/-! ## `SW.raise`: sticky status -/

theorem raise_flags_le (cw : BitVec 16) (sw : SW) (fl : Flags) (c1 : Bool) :
    sw.flags ≤ (sw.raise cw fl c1).flags := Flags.le_or_left _ _

theorem raise_raised_le (cw : BitVec 16) (sw : SW) (fl : Flags) (c1 : Bool) :
    fl ≤ (sw.raise cw fl c1).flags := Flags.le_or_right _ _

theorem raise_es (cw : BitVec 16) (sw : SW) (fl : Flags) (c1 : Bool) :
    (sw.raise cw fl c1).es = (sw.es || anyFlag (unmaskedOf cw fl)) := rfl

theorem raise_b (cw : BitVec 16) (sw : SW) (fl : Flags) (c1 : Bool) :
    (sw.raise cw fl c1).b = (sw.b || anyFlag (unmaskedOf cw fl)) := rfl

/-- The status word only grows: the flags, `ES` and `B`. -/
def SW.Grows (s t : SW) : Prop := s.flags ≤ t.flags ∧ (s.es → t.es) ∧ (s.b → t.b)

theorem raise_grows (cw : BitVec 16) (sw : SW) (fl : Flags) (c1 : Bool) :
    sw.Grows (sw.raise cw fl c1) :=
  ⟨raise_flags_le cw sw fl c1, fun h => by simp [raise_es, h], fun h => by simp [raise_b, h]⟩

theorem resolve_grows {α : Type} (cw : BitVec 16) (sw : SW) (r : α × Status) (deWrites tiny : Bool)
    (rebias : Option (Bool → α × Status)) : sw.Grows (resolve cw sw r deWrites tiny rebias).sw := by
  unfold resolve; dsimp only
  split
  · exact raise_grows ..
  split
  · exact raise_grows ..
  split
  · split <;> exact raise_grows ..
  split
  · split <;> exact raise_grows ..
  split
  · split <;> exact raise_grows ..
  exact raise_grows ..

theorem resolveCmp_grows (cw : BitVec 16) (sw : SW) (cc : Bool) (o : CmpOutcome) :
    sw.Grows (resolveCmp cw sw cc o).sw := by
  unfold resolveCmp; dsimp only
  cases cc <;> rcases o with ⟨_ | ⟨_, _, _⟩, _⟩ <;>
    exact ⟨Flags.le_or_left _ _, fun h => by simp [SW.raise, h], fun h => by simp [SW.raise, h]⟩

/-- `ES` after a step is set exactly when it was, or some raised flag is
unmasked. -/
theorem resolveCmp_es (cw : BitVec 16) (sw : SW) (cc : Bool) (o : CmpOutcome) :
    (resolveCmp cw sw cc o).sw.es = (sw.es || anyFlag (unmaskedOf cw o.status.flags)) := by
  unfold resolveCmp; dsimp only
  cases cc <;> rcases o with ⟨_ | ⟨_, _, _⟩, _⟩ <;> rfl

/-- A comparison writes its codes in every case, also an
invalid one with `IM` clear. -/
theorem resolveCmp_dest (cw : BitVec 16) (sw : SW) (cc : Bool) (o : CmpOutcome) :
    (resolveCmp cw sw cc o).dest = o.codes := rfl

/-- `fcomi`/`fucomi` (`cc = false`) leave `C1` unchanged. -/
theorem resolveCmp_c1_fcomi (cw : BitVec 16) (sw : SW) (o : CmpOutcome) :
    (resolveCmp cw sw false o).sw.c1 = sw.c1 := rfl

/-- The popping comparisons pop exactly when no unmasked exception occurs. -/
theorem resolveCmp_pops (cw : BitVec 16) (sw : SW) (cc : Bool) (o : CmpOutcome) :
    (resolveCmp cw sw cc o).pops = !anyFlag (unmaskedOf cw o.status.flags) := rfl

/-! ## The domain -/

namespace Env

theorem pending_of_inScope {env : Env} (h : env.inScope = true) (hes : env.sw.es = false) :
    env.pending = false := by
  unfold pending
  have hm : allMasked (masksOf env.cw) = true := by
    unfold Env.inScope X87.inScope at h; simp only [Bool.and_eq_true] at h; exact h.2
  rw [unmaskedOf_allMasked hm, hes]; rfl

theorem ready?_of_inScope {env : Env} (h : env.inScope = true) (hes : env.sw.es = false) :
    env.ready? = some .extended := by
  unfold ready?; rw [pending_of_inScope h hes]
  unfold Env.inScope X87.inScope at h; simp only [Bool.and_eq_true] at h
  have hp : pcOf env.cw = some .extended := by
    revert h; split <;> simp_all
  simp [hp]

theorem allMasked_of_inScope {env : Env} (h : env.inScope = true) : allMasked (masksOf env.cw) = true := by
  unfold Env.inScope X87.inScope at h; simp only [Bool.and_eq_true] at h; exact h.2

/-- A pending fault leaves every waiting instruction unspecified here. -/
theorem ready?_of_pending {env : Env} (h : env.pending = true) : env.ready? = none := by
  unfold ready?; simp [h]

/-- The reserved precision control is unspecified. -/
theorem ready?_of_reserved {env : Env} (h : pcOf env.cw = none) : env.ready? = none := by
  unfold ready?; split <;> simp [h]

theorem record_sw_eq_raise {env : Env} (h : allMasked (masksOf env.cw) = true) (st : Status) :
    (env.record st).sw = env.sw.raise env.cw st.flags st.c1 := by
  rw [raise_masked h]; rfl

theorem fnclex_flags (env : Env) : env.fnclex.sw.flags = {} := rfl
theorem fnclex_es (env : Env) : env.fnclex.sw.es = false := rfl
theorem fnclex_not_pending (env : Env) : env.fnclex.pending = false := by
  unfold pending; rfl
theorem fnstsw_eq (env : Env) : env.fnstsw = env.sw.toBits := rfl

theorem unmaskedAny_eq (cw : BitVec 16) (fl : Flags) : unmaskedAny cw fl = anyFlag (unmaskedOf cw fl) := rfl

/-- **After `fldcw`, `ES` is the pending fault**: `ES` reads 1 exactly when a fault is pending under the new control word.  Observed on
the AMD EPYC 9R14 and the Intel Xeon 8488C (`cwseq.txt`, note-3d-fldcw). -/
theorem fldcw_es_eq_pending (env : Env) (cw : BitVec 16) :
    (env.fldcw cw).sw.es = (env.fldcw cw).pending := by
  unfold pending fldcw
  simp only [unmaskedAny_eq]
  cases env.sw.es <;> cases anyFlag (unmaskedOf cw env.sw.flags) <;> simp

/-- With no fault pending before it, `fldcw` sets `ES` and `B` exactly when
the new word unmasks a set sticky flag (`0x8084` without `TOP` after a
masked divide-by-zero and `fldcw 0x037B`). -/
theorem fldcw_es_of_not_pending {env : Env} (h : env.sw.es = false) (cw : BitVec 16) :
    (env.fldcw cw).sw.es = anyFlag (unmaskedOf cw env.sw.flags) := by
  unfold fldcw; simp [h, unmaskedAny_eq]

/-- `fldcw` keeps the sticky flags and never clears `ES` or `B`. -/
theorem fldcw_grows (env : Env) (cw : BitVec 16) : SW.Grows env.sw (env.fldcw cw).sw :=
  ⟨Flags.le_refl _, fun h => by simp [fldcw, h], fun h => by simp [fldcw, h]⟩

end Env

/-! ## Masked projection: `exec…` is `Masked.…Env` -/

section Masked
variable {env : Env} (h : env.inScope = true) (hes : env.sw.es = false)
include h hes

omit hes in
/-- The masked step of an operation in scope. -/
theorem resolve_inScope {α : Type} (r : α × Status) (d t : Bool) (rb : Option (Bool → α × Status)) :
    resolve env.cw env.sw r d t rb = ⟨some r.1, (env.record r.2).sw, true⟩ := by
  rw [resolve_masked _ _ _ _ _ _ (Env.allMasked_of_inScope h), Env.record_sw_eq_raise (Env.allMasked_of_inScope h)]

theorem execArith_masked (op : ArithOp) (dst src : Operand) :
    execArith env op dst src =
      some ⟨some (arith op env.mode dst src).1, (env.record (arith op env.mode dst src).2).sw, true⟩ := by
  unfold execArith; rw [Env.ready?_of_inScope h hes]
  simp only [Option.map_some, arithPC_extended]
  rw [resolve_inScope h]

theorem execArithReg_masked (op : ArithOp) (x y : F80) :
    execArithReg env op x y =
      some ⟨some (arithReg op env.mode x y).1, (env.record (arithReg op env.mode x y).2).sw, true⟩ :=
  execArith_masked h hes op _ _
theorem execArithM32_masked (op : ArithOp) (x : F80) (m : BitVec 32) :
    execArithM32 env op x m =
      some ⟨some (arithM32 op env.mode x m).1, (env.record (arithM32 op env.mode x m).2).sw, true⟩ :=
  execArith_masked h hes op _ _
theorem execArithM64_masked (op : ArithOp) (x : F80) (m : BitVec 64) :
    execArithM64 env op x m =
      some ⟨some (arithM64 op env.mode x m).1, (env.record (arithM64 op env.mode x m).2).sw, true⟩ :=
  execArith_masked h hes op _ _
theorem execArithInt_masked (op : ArithOp) (w : Nat) (x : F80) (n : BitVec w) :
    execArithInt env op w x n =
      some ⟨some (arithInt op env.mode w x n).1, (env.record (arithInt op env.mode w x n).2).sw, true⟩ :=
  execArith_masked h hes op _ _

theorem execFsqrt_masked (x : F80) :
    execFsqrt env x = some ⟨some (fsqrt env.mode x).1, (env.record (fsqrt env.mode x).2).sw, true⟩ := by
  unfold execFsqrt; rw [Env.ready?_of_inScope h hes]
  simp only [Option.map_some, fsqrtPC_extended]
  rw [resolve_inScope h]

theorem execSimple_masked {α : Type} (r : α × Status) (d : Bool) :
    execSimple env r d = some ⟨some r.1, (env.record r.2).sw, true⟩ := by
  unfold execSimple; rw [Env.ready?_of_inScope h hes]
  simp only [Option.map_some]; rw [resolve_inScope h]

theorem execFld32_masked (a : BitVec 32) :
    execFld32 env a = some ⟨some (fld32 a).1, (env.record (fld32 a).2).sw, true⟩ :=
  execSimple_masked h hes _ _
theorem execFld64_masked (a : BitVec 64) :
    execFld64 env a = some ⟨some (fld64 a).1, (env.record (fld64 a).2).sw, true⟩ :=
  execSimple_masked h hes _ _
theorem execFild_masked (w : Nat) (n : BitVec w) :
    execFild env w n = some ⟨some (fild w n).1, (env.record (fild w n).2).sw, true⟩ :=
  execSimple_masked h hes _ _

theorem execFst32_masked (x : F80) :
    execFst32 env x = some ⟨some (fst32 env.mode x).1, (env.record (fst32 env.mode x).2).sw, true⟩ := by
  unfold execFst32; rw [Env.ready?_of_inScope h hes]; simp only [Option.map_some]
  rw [resolve_inScope h]
theorem execFst64_masked (x : F80) :
    execFst64 env x = some ⟨some (fst64 env.mode x).1, (env.record (fst64 env.mode x).2).sw, true⟩ := by
  unfold execFst64; rw [Env.ready?_of_inScope h hes]; simp only [Option.map_some]
  rw [resolve_inScope h]
theorem execFist_masked (w : Nat) (x : F80) :
    execFist env w x = some ⟨some (fist env.mode w x).1, (env.record (fist env.mode w x).2).sw, true⟩ := by
  unfold execFist; rw [Env.ready?_of_inScope h hes]; simp only [Option.map_some]
  rw [resolve_inScope h]
theorem execFisttp_masked (w : Nat) (x : F80) :
    execFisttp env w x = some ⟨some (fisttp w x).1, (env.record (fisttp w x).2).sw, true⟩ := by
  unfold execFisttp; rw [Env.ready?_of_inScope h hes]; simp only [Option.map_some]
  rw [resolve_inScope h]

/-! ### The relation with the masked operations -/

omit hes in
/-- **The masked operations are the masked instances**: on an
environment in scope with no fault pending, `…Env env = some (r, env')`
exactly when `exec… env` writes `r` with the status word of `env'` (and
`env'` is `env` with that status word).  Stated once, generically, for every
`Masked.run` operation whose `exec…` is its masked resolution. -/
theorem run_iff_exec {α : Type} (op : RoundingMode → α × Status) (p : α × Status)
    (hp : op env.mode = p) (e : Option (Step α))
    (he : e = some ⟨some p.1, (env.record p.2).sw, true⟩) (r : α) (env' : Env) :
    Masked.run env op = some (r, env') ↔ env' = env.after ⟨some r, env'.sw, true⟩ ∧ e = some ⟨some r, env'.sw, true⟩ := by
  rw [Masked.run_of_inScope h, he, hp]
  unfold Env.ok Env.after Env.record
  obtain ⟨p1, p2⟩ := p
  rcases env' with ⟨cw', sw'⟩
  simp only [Option.some.injEq, Prod.mk.injEq, Step.mk.injEq, Env.mk.injEq, and_true]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2.symm, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1.symm, h3⟩

theorem arithRegEnv_iff (op : ArithOp) (x y : F80) (r : F80) (env' : Env) :
    Masked.arithRegEnv env op x y = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execArithReg env op x y = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun rm => arithReg op rm x y) (arithReg op env.mode x y) rfl _ (execArithReg_masked h hes op x y) r env'

theorem fsqrtEnv_iff (x r : F80) (env' : Env) :
    Masked.fsqrtEnv env x = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execFsqrt env x = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun rm => fsqrt rm x) (fsqrt env.mode x) rfl _ (execFsqrt_masked h hes x) r env'
theorem arithM32Env_iff (op : ArithOp) (x : F80) (m : BitVec 32) (r : F80) (env' : Env) :
    Masked.arithM32Env env op x m = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execArithM32 env op x m = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun rm => arithM32 op rm x m) (arithM32 op env.mode x m) rfl _ (execArithM32_masked h hes op x m) r env'
theorem arithM64Env_iff (op : ArithOp) (x : F80) (m : BitVec 64) (r : F80) (env' : Env) :
    Masked.arithM64Env env op x m = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execArithM64 env op x m = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun rm => arithM64 op rm x m) (arithM64 op env.mode x m) rfl _ (execArithM64_masked h hes op x m) r env'
theorem arithIntEnv_iff (op : ArithOp) (w : Nat) (x : F80) (n : BitVec w) (r : F80) (env' : Env) :
    Masked.arithIntEnv env op w x n = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execArithInt env op w x n = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun rm => arithInt op rm w x n) (arithInt op env.mode w x n) rfl _ (execArithInt_masked h hes op w x n) r env'
theorem fld32Env_iff (a : BitVec 32) (r : F80) (env' : Env) :
    Masked.fld32Env env a = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execFld32 env a = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun _ => fld32 a) (fld32 a) rfl _ (execFld32_masked h hes a) r env'
theorem fld64Env_iff (a : BitVec 64) (r : F80) (env' : Env) :
    Masked.fld64Env env a = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execFld64 env a = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun _ => fld64 a) (fld64 a) rfl _ (execFld64_masked h hes a) r env'
theorem fildEnv_iff (w : Nat) (n : BitVec w) (r : F80) (env' : Env) :
    Masked.fildEnv env w n = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execFild env w n = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun _ => fild w n) (fild w n) rfl _ (execFild_masked h hes w n) r env'
theorem fst32Env_iff (x : F80) (r : BitVec 32) (env' : Env) :
    Masked.fst32Env env x = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execFst32 env x = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun rm => fst32 rm x) (fst32 env.mode x) rfl _ (execFst32_masked h hes x) r env'
theorem fst64Env_iff (x : F80) (r : BitVec 64) (env' : Env) :
    Masked.fst64Env env x = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execFst64 env x = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun rm => fst64 rm x) (fst64 env.mode x) rfl _ (execFst64_masked h hes x) r env'
theorem fistEnv_iff (w : Nat) (x : F80) (r : BitVec w) (env' : Env) :
    Masked.fistEnv env w x = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execFist env w x = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun rm => fist rm w x) (fist env.mode w x) rfl _ (execFist_masked h hes w x) r env'
theorem fisttpEnv_iff (w : Nat) (x : F80) (r : BitVec w) (env' : Env) :
    Masked.fisttpEnv env w x = some (r, env') ↔
      env' = env.after ⟨some r, env'.sw, true⟩ ∧ execFisttp env w x = some ⟨some r, env'.sw, true⟩ :=
  run_iff_exec h (fun _ => fisttp w x) (fisttp w x) rfl _ (execFisttp_masked h hes w x) r env'

/-- The masked comparisons: the `fcom` family is `recordCmp`. -/
theorem execCmp_masked_cc (o : CmpOutcome) (hw : o.writesC1 = true) :
    execCmp env true o = some ⟨o.codes, (env.recordCmp true o).sw, true⟩ := by
  unfold execCmp; rw [Env.ready?_of_inScope h hes]
  simp only [Option.map_some, Option.some.injEq]
  unfold resolveCmp Env.recordCmp; dsimp only
  rw [raise_masked (Env.allMasked_of_inScope h), unmaskedOf_allMasked (Env.allMasked_of_inScope h)]
  rcases o with ⟨_ | ⟨_, _, _⟩, _, w⟩ <;> (simp only at hw; subst hw; rfl)

/-- The `fcom` family in scope: `…Env` and `exec…` agree. -/
theorem cmpEnv_iff (o : CmpOutcome) (hw : o.writesC1 = true) (env' : Env) :
    (Masked.runCmp env true o).map Prod.snd = some env' ↔
      env' = env.after ⟨o.codes, env'.sw, true⟩ ∧ execCmp env true o = some ⟨o.codes, env'.sw, true⟩ := by
  rw [execCmp_masked_cc h hes o hw]; simp only [Masked.runCmp, h, ite_true, Option.map_some, Option.some.injEq,
    Step.mk.injEq, true_and, and_true]
  unfold Env.after
  constructor
  · rintro rfl; refine ⟨?_, rfl⟩; unfold Env.recordCmp Env.record
    rcases o with ⟨_ | ⟨_, _, _⟩, _, w⟩ <;> (simp only at hw; subst hw; rfl)
  · rintro ⟨e1, e2⟩; rw [e1, ← e2]; unfold Env.recordCmp Env.record
    rcases o with ⟨_ | ⟨_, _, _⟩, _, w⟩ <;> (simp only at hw; subst hw; rfl)

theorem fcomEnv_iff (st0 sti : F80) (env' : Env) :
    Masked.fcomEnv env st0 sti = some env' ↔ env' = env.after ⟨(fcom st0 sti).codes, env'.sw, true⟩ ∧
      execFcom env st0 sti = some ⟨(fcom st0 sti).codes, env'.sw, true⟩ :=
  cmpEnv_iff h hes (fcom st0 sti) rfl env'
theorem fucomEnv_iff (st0 sti : F80) (env' : Env) :
    Masked.fucomEnv env st0 sti = some env' ↔ env' = env.after ⟨(fucom st0 sti).codes, env'.sw, true⟩ ∧
      execFucom env st0 sti = some ⟨(fucom st0 sti).codes, env'.sw, true⟩ :=
  cmpEnv_iff h hes (fucom st0 sti) rfl env'
theorem ftstEnv_iff (st0 : F80) (env' : Env) :
    Masked.ftstEnv env st0 = some env' ↔ env' = env.after ⟨(ftst st0).codes, env'.sw, true⟩ ∧
      execFtst env st0 = some ⟨(ftst st0).codes, env'.sw, true⟩ :=
  cmpEnv_iff h hes (ftst st0) rfl env'
theorem fcomM32Env_iff (st0 : F80) (m : BitVec 32) (env' : Env) :
    Masked.fcomM32Env env st0 m = some env' ↔ env' = env.after ⟨(fcomM32 st0 m).codes, env'.sw, true⟩ ∧
      execFcomM32 env st0 m = some ⟨(fcomM32 st0 m).codes, env'.sw, true⟩ :=
  cmpEnv_iff h hes (fcomM32 st0 m) rfl env'
theorem fcomM64Env_iff (st0 : F80) (m : BitVec 64) (env' : Env) :
    Masked.fcomM64Env env st0 m = some env' ↔ env' = env.after ⟨(fcomM64 st0 m).codes, env'.sw, true⟩ ∧
      execFcomM64 env st0 m = some ⟨(fcomM64 st0 m).codes, env'.sw, true⟩ :=
  cmpEnv_iff h hes (fcomM64 st0 m) rfl env'

/-- The masked `fcomi`/`fucomi`: `recordCmp`, which leaves `C1` unchanged
for them. -/
theorem execCmp_masked_zpc (o : CmpOutcome) (hw : o.writesC1 = false) :
    execCmp env false o = some ⟨o.codes, (env.recordCmp false o).sw, true⟩ := by
  unfold execCmp; rw [Env.ready?_of_inScope h hes]
  simp only [Option.map_some, Option.some.injEq]
  unfold resolveCmp Env.recordCmp; dsimp only
  rw [raise_masked (Env.allMasked_of_inScope h), unmaskedOf_allMasked (Env.allMasked_of_inScope h)]
  rcases o with ⟨_ | ⟨_, _, _⟩, _, w⟩ <;> (simp only at hw; subst hw; rfl)

end Masked

/-! ## Sticky status along `exec…` -/

/-- A step grows the status word and leaves the control word. -/
def StepGrows {α : Type} (g : Env → Option (Step α)) : Prop :=
  ∀ env s, g env = some s → env.sw.Grows s.sw

theorem execSimple_grows {α : Type} (r : α × Status) (d : Bool) : StepGrows (execSimple · r d) := by
  intro env s e; unfold execSimple at e; dsimp only at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; exact resolve_grows ..

theorem execArith_grows (op : ArithOp) (x y : Operand) : StepGrows (execArith · op x y) := by
  intro env s e; unfold execArith at e; dsimp only at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; exact resolve_grows ..

theorem execFsqrt_grows (x : F80) : StepGrows (execFsqrt · x) := by
  intro env s e; unfold execFsqrt at e; dsimp only at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; exact resolve_grows ..

theorem execFst32_grows (x : F80) : StepGrows (execFst32 · x) := by
  intro env s e; unfold execFst32 at e; dsimp only at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; exact resolve_grows ..

theorem execFst64_grows (x : F80) : StepGrows (execFst64 · x) := by
  intro env s e; unfold execFst64 at e; dsimp only at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; exact resolve_grows ..

theorem execFist_grows (w : Nat) (x : F80) : StepGrows (execFist · w x) := by
  intro env s e; unfold execFist at e; dsimp only at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; exact resolve_grows ..

theorem execFisttp_grows (w : Nat) (x : F80) : StepGrows (execFisttp · w x) := by
  intro env s e; unfold execFisttp at e; dsimp only at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; exact resolve_grows ..

theorem execCmp_grows (cc : Bool) (o : CmpOutcome) : StepGrows (execCmp · cc o) := by
  intro env s e; unfold execCmp at e; dsimp only at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; exact resolveCmp_grows ..

private theorem fxamStep_grows (env : Env) (q : FxamClass × Bool) : env.sw.Grows (fxamStep env q).sw :=
  ⟨Flags.le_refl _, id, id⟩

theorem execFxam_grows (x : F80) : StepGrows (execFxam · x) := by
  intro env s e
  change execFxam env x = some s at e
  unfold execFxam at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e
  exact fxamStep_grows env (fxam x)

/-- **Sticky status along a sequence**: a sequence of growing steps grows
the status word. -/
theorem SW.Grows.trans {s t u : SW} (h1 : s.Grows t) (h2 : t.Grows u) : s.Grows u :=
  ⟨Flags.le_trans h1.1 h2.1, fun h => h2.2.1 (h1.2.1 h), fun h => h2.2.2 (h1.2.2 h)⟩

theorem SW.Grows.refl (s : SW) : s.Grows s := ⟨Flags.le_refl _, id, id⟩

/-- A sequence of steps (`Env → Option Env`), stopping at the first `none`. -/
theorem runSeq_grows {ss : List (Env → Option Env)}
    (hs : ∀ s ∈ ss, ∀ env env', s env = some env' → env.sw.Grows env'.sw)
    {env env' : Env} (h : Masked.runSeq ss env = some env') : env.sw.Grows env'.sw := by
  induction ss generalizing env with
  | nil => cases h; exact SW.Grows.refl _
  | cons s ss ih =>
    unfold Masked.runSeq at h
    cases hse : s env with
    | none => rw [hse] at h; cases h
    | some e1 =>
      rw [hse] at h
      exact SW.Grows.trans (hs s (List.mem_cons_self) env e1 hse)
        (ih (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs')) h)

/-! ## No write to memory, `C1` -/

/-- A store or integer store whose masked operation raises an unmasked
invalid, overflow or underflow (`tiny`) does not write its destination. -/
theorem resolve_mem_noWrite {α : Type} (cw : BitVec 16) (sw : SW) (r : α × Status) (tiny : Bool)
    (h : (r.2.flags.invalid && !(masksOf cw).invalid) = true ∨
      (r.2.flags.divByZero && !(masksOf cw).divByZero) = true ∨
      (r.2.flags.denormal && !(masksOf cw).denormal) = true ∨
      (r.2.flags.overflow && !(masksOf cw).overflow) = true ∨ (tiny && !(masksOf cw).underflow) = true) :
    (resolve cw sw r false tiny none).dest = none := by
  cases hd : (resolve cw sw r false tiny none).dest with
  | none => rfl
  | some _ =>
    have := resolve_mem_dest_some cw sw r tiny (by simp [hd])
    rcases h with h | h | h | h | h <;> simp_all

theorem execFst32_noWrite {env : Env} {x : F80} {s : Step (BitVec 32)} (e : execFst32 env x = some s)
    (h : ((fst32 env.mode x).2.flags.invalid && !(masksOf env.cw).invalid) = true ∨
      ((fst32 env.mode x).2.flags.overflow && !(masksOf env.cw).overflow) = true ∨
      (storeTiny Format.binary32 env.mode x && !(masksOf env.cw).underflow) = true) : s.dest = none := by
  unfold execFst32 at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; apply resolve_mem_noWrite; rcases h with h | h | h <;> simp [h]

theorem execFst64_noWrite {env : Env} {x : F80} {s : Step (BitVec 64)} (e : execFst64 env x = some s)
    (h : ((fst64 env.mode x).2.flags.invalid && !(masksOf env.cw).invalid) = true ∨
      ((fst64 env.mode x).2.flags.overflow && !(masksOf env.cw).overflow) = true ∨
      (storeTiny Format.binary64 env.mode x && !(masksOf env.cw).underflow) = true) : s.dest = none := by
  unfold execFst64 at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; apply resolve_mem_noWrite; rcases h with h | h | h <;> simp [h]

theorem execFist_noWrite {env : Env} {w : Nat} {x : F80} {s : Step (BitVec w)} (e : execFist env w x = some s)
    (h : ((fist env.mode w x).2.flags.invalid && !(masksOf env.cw).invalid) = true) : s.dest = none := by
  unfold execFist at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; apply resolve_mem_noWrite; simp [h]

theorem execFisttp_noWrite {env : Env} {w : Nat} {x : F80} {s : Step (BitVec w)}
    (e : execFisttp env w x = some s)
    (h : ((fisttp w x).2.flags.invalid && !(masksOf env.cw).invalid) = true) : s.dest = none := by
  unfold execFisttp at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e; apply resolve_mem_noWrite; simp [h]

/-- An arithmetic instruction with an unmasked invalid, divide-by-zero or
denormal exception does not write its destination. -/
theorem execArith_noWrite {env : Env} {op : ArithOp} {x y : Operand} {s : Step F80} {pc : Precision}
    (hpc : env.ready? = some pc) (e : execArith env op x y = some s)
    (h : ((arithPC op pc env.mode x y).2.flags.invalid && !(masksOf env.cw).invalid) = true ∨
      ((arithPC op pc env.mode x y).2.flags.divByZero && !(masksOf env.cw).divByZero) = true ∨
      ((arithPC op pc env.mode x y).2.flags.denormal && !(masksOf env.cw).denormal) = true) :
    s.dest = none := by
  unfold execArith at e; rw [hpc] at e
  simp only [Option.map_some, Option.some.injEq] at e
  subst e
  cases hd : (resolve env.cw env.sw (arithPC op pc env.mode x y) false _ _).dest with
  | none => rfl
  | some _ =>
    exfalso
    revert hd; unfold resolve
    rcases h with h | h | h
    · simp [h]
    · by_cases hi : ((arithPC op pc env.mode x y).2.flags.invalid && !(masksOf env.cw).invalid) = true
      · simp [hi]
      · simp only [Bool.not_eq_true] at hi; simp [hi, h]
    · by_cases hi : ((arithPC op pc env.mode x y).2.flags.invalid && !(masksOf env.cw).invalid) = true
      · simp [hi]
      · by_cases hz : ((arithPC op pc env.mode x y).2.flags.divByZero && !(masksOf env.cw).divByZero) = true
        · simp only [Bool.not_eq_true] at hi; simp [hi, hz]
        · simp only [Bool.not_eq_true] at hi hz; simp [hi, hz, h]

/-- `fisttp` always clears `C1`. -/
theorem execFisttp_c1 {env : Env} {w : Nat} {x : F80} {s : Step (BitVec w)}
    (e : execFisttp env w x = some s) : s.sw.c1 = false := by
  unfold execFisttp at e
  cases hr : env.ready? <;> rw [hr] at e <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at e
  subst e
  have hc : (fisttp w x).2.c1 = false := rfl
  unfold resolve; simp only [hc]
  repeat (first | split | rfl)
  all_goals rfl

/-! ## Precision control -/

theorem widenValue_valid (pc : Precision) {v : Value pc.fmt} (h : v.Valid) : (widenValue pc v).Valid := by
  cases pc <;> cases v <;> simp_all [widenValue, Value.Valid, Precision.fmt, Precision.bits, X87.fmt,
    Format.x87, Format.maxBExp, Format.fracBits] <;> lia


open Grid in
/-- Widening keeps the value. -/
theorem widenValue_toRat? (pc : Precision) (v : Value pc.fmt) : (widenValue pc v).toRat? = v.toRat? := by
  cases v with
  | inf s => rfl
  | nan s m => rfl
  | finite s be m =>
    have hF : (X87.fmt).fracBits = pc.fmt.fracBits + (64 - pc.bits) := by cases pc <;> rfl
    have hB : (X87.fmt).bias = pc.fmt.bias := by cases pc <;> rfl
    simp only [widenValue, Value.toRat?, Value.sig, Value.qexp, Option.some.injEq]
    rw [hF, hB]
    generalize pc.fmt.fracBits = F
    generalize 64 - pc.bits = k
    generalize pc.fmt.bias = B
    have e : (2 : Rat) ^ (((max be 1 : Nat) : Int) - B - F) =
        ((2 ^ k : Nat) : Rat) * 2 ^ (((max be 1 : Nat) : Int) - B - ((F + k : Nat) : Int)) := by
      rw [← Grid.pow_add_nat]; congr 1; push_cast; lia
    rw [e]
    split <;> push_cast <;> grind

/-- **Rounding under precision control is `round` at `⟨15, p⟩`, and its
80-bit encoding is exact**: the encoding decodes to the widened rounded
value, which has the same rational value. -/
theorem pcRoundBits_decode (pc : Precision) (rm : RoundingMode) (q : Rat) :
    decode (pcRoundBits pc rm q).1 = widenValue pc (round pc.fmt rm q).1 :=
  decode_encode (widenValue_valid pc (round_valid pc.fmt_wf rm q))

theorem pcRoundBits_toRat? (pc : Precision) (rm : RoundingMode) (q : Rat) :
    (decode (pcRoundBits pc rm q).1).toRat? = (round pc.fmt rm q).1.toRat? := by
  rw [pcRoundBits_decode, widenValue_toRat?]

theorem pcRoundBits_flags (pc : Precision) (rm : RoundingMode) (q : Rat) :
    (pcRoundBits pc rm q).2 = (round pc.fmt rm q).2 := rfl

/-- **Monotonicity** of rounding under precision control. -/
theorem pcRoundBits_mono (pc : Precision) (rm : RoundingMode) {q₁ q₂ r₁ r₂ : Rat} (h : q₁ ≤ q₂)
    (h1 : (decode (pcRoundBits pc rm q₁).1).toRat? = some r₁)
    (h2 : (decode (pcRoundBits pc rm q₂).1).toRat? = some r₂) : r₁ ≤ r₂ := by
  rw [pcRoundBits_toRat?] at h1 h2
  exact round_toRat?_mono pc.fmt_wf rm h h1 h2

/-- At precision control extended the rounding is the masked rounding
(`x87Policy`'s, at `Format.x87`). -/
theorem pcRoundBits_extended (rm : RoundingMode) (q : Rat) :
    pcRoundBits .extended rm q = x87Policy.roundBits fmt rm q := by
  unfold pcRoundBits Policy.roundBits Policy.round
  simp only [widenValue_extended]
  rfl

/-! ## Rebias -/

open Grid in
/-- A value below `2^emax` in magnitude does not overflow. -/
theorem round_noOverflow {f : Format} (hf : f.WF) (rm : RoundingMode) {q : Rat}
    (h : q.abs < 2 ^ f.emax) : (round f rm q).2.overflow = false := by
  by_cases hq : q = 0
  · subst hq; rw [round_zero]
  have ha := abs_pos_of_ne hq
  have h1 := rmag_le_hi (f := f) rm (decide (q < 0)) (x := q.abs)
  have h2 := hi_le hf ha (pow_onGrid hf (emin_le_emax hf)) h
  have h3 := pow_emax_le_maxFiniteRat hf
  exact ((round_cases hf rm hq).2 (Rat.le_trans h1 (Rat.le_trans h2 h3))).choose_spec.choose_spec.2.2.2.2.1

open Grid in
/-- A value of magnitude at least `2^emin` is not tiny. -/
theorem isTiny_false_of_ge {f : Format} (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (h : 2 ^ f.emin ≤ q.abs) : isTiny f rm q = false := by
  have ha := abs_pos_of_ne hq
  have hE : f.emin ≤ floorLog2 q.abs := le_floorLog2_of_pow_le ha h
  unfold isTiny
  simp only [abs_eq_ite]
  have hQ : floorLog2 q.abs - (f.fracBits : Int) = cellQ f q.abs := by
    unfold cellQ; rw [quantumExp_of_le hE]
  rw [hQ]
  change decide (rmag f rm (decide (q < 0)) q.abs < 2 ^ f.emin) = false
  simp only [decide_eq_false_iff_not]
  have h1 := lo_le_rmag (f := f) rm (decide (q < 0)) (x := q.abs)
  have h2 := cellT_ge (f := f) ha hE
  have h3 : (2 : Rat) ^ (cellQ f q.abs + f.fracBits) ≤ lo f q.abs := by
    unfold lo; exact (pow_le_natMul _).mpr (by exact_mod_cast h2)
  have h4 : (2 : Rat) ^ f.emin ≤ 2 ^ (cellQ f q.abs + f.fracBits) :=
    RatPow.two_zpow_le_iff.mpr (by rw [← hQ]; lia)
  intro h5
  exact Rat.lt_irrefl (Std.lt_of_lt_of_le h5 (Rat.le_trans h4 (Rat.le_trans h3 h1)))

/-- A value of magnitude at least `2^emin` does not underflow. -/
theorem round_noUnderflow {f : Format} (rm : RoundingMode) {q : Rat}
    (h : 2 ^ f.emin ≤ q.abs) : (round f rm q).2.underflow = false := by
  by_cases hq : q = 0
  · subst hq; rw [round_zero]
  rw [round_underflow, isTiny_false_of_ge rm hq h]; simp

theorem Precision.emin_eq (pc : Precision) : pc.fmt.emin = -16382 := by cases pc <;> rfl
theorem Precision.emax_eq (pc : Precision) : pc.fmt.emax = 16383 := by cases pc <;> rfl

/-- **The rebiased result is in range**: when the scaled value
`q · 2^∓24576` lies in the extended normal range `[2^−16382, 2^16383)`,
its rounding under precision control raises neither overflow nor
underflow: the result written is a finite normal value with the extended
exponent range, and only its precision flag can be set. -/
theorem rebias_flags (pc : Precision) (rm : RoundingMode) (q : Rat) (ovf : Bool)
    (hlo : (2 : Rat) ^ (-16382 : Int) ≤
      (q * (2 : Rat) ^ (if ovf then -(rebiasExp : Int) else (rebiasExp : Int))).abs)
    (hhi : (q * (2 : Rat) ^ (if ovf then -(rebiasExp : Int) else (rebiasExp : Int))).abs <
      (2 : Rat) ^ (16383 : Int)) :
    (rebiasResult pc rm q ovf).2.flags.overflow = false ∧
      (rebiasResult pc rm q ovf).2.flags.underflow = false := by
  refine ⟨?_, ?_⟩
  · exact round_noOverflow pc.fmt_wf rm (by rw [Precision.emax_eq]; exact hhi)
  · exact round_noUnderflow rm (by rw [Precision.emin_eq]; exact hlo)

/-- A masked overflow at precision control means `|q| ≥ 2^16383`. -/
theorem le_abs_of_overflow (pc : Precision) (rm : RoundingMode) {q : Rat}
    (h : (round pc.fmt rm q).2.overflow = true) : (2 : Rat) ^ (16383 : Int) ≤ q.abs := by
  false_or_by_contra
  rename_i hn
  rw [round_noOverflow pc.fmt_wf rm (by rw [Precision.emax_eq]; exact Rat.not_le.mp hn)] at h
  cases h

/-- A tiny result at precision control has `|q| < 2^−16382`. -/
theorem abs_lt_of_tiny (pc : Precision) (rm : RoundingMode) {q : Rat}
    (h : pcTiny pc rm q = true) : q.abs < (2 : Rat) ^ (-16382 : Int) := by
  unfold pcTiny at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  false_or_by_contra
  rename_i hn
  rw [isTiny_false_of_ge rm h.1 (by rw [Precision.emin_eq]; exact Rat.not_lt.mp hn)] at h
  cases h.2

/-! ## `fld m80fp` and `fstp m80fp` -/

/-- `fld m80fp` copies its operand under every control word in the domain:
written, nothing raised, `C1` cleared, `ES` and `B` unchanged. -/
theorem execFld80_eq {env : Env} {pc : Precision} (h : env.ready? = some pc) (x : F80) :
    execFld80 env x = some ⟨some x, { env.sw with c1 := false }, true⟩ := by
  unfold execFld80 execSimple; rw [h]
  simp only [Option.map_some, Option.some.injEq]
  have hu : unmaskedOf env.cw {} = {} := by unfold unmaskedOf; simp
  have hf : env.sw.flags ||| ({} : Flags) = env.sw.flags := by
    rcases env.sw.flags with ⟨_, _, _, _, _, _⟩; simp [HOr.hOr, OrOp.or]
  unfold resolve SW.raise; simp [hu, hf, anyFlag_empty]

/-- `fstp m80fp` likewise stores its operand and pops. -/
theorem execFstp80_eq {env : Env} {pc : Precision} (h : env.ready? = some pc) (x : F80) :
    execFstp80 env x = some ⟨some x, { env.sw with c1 := false }, true⟩ := by
  unfold execFstp80 execSimple; rw [h]
  simp only [Option.map_some, Option.some.injEq]
  have hu : unmaskedOf env.cw {} = {} := by unfold unmaskedOf; simp
  have hf : env.sw.flags ||| ({} : Flags) = env.sw.flags := by
    rcases env.sw.flags with ⟨_, _, _, _, _, _⟩; simp [HOr.hOr, OrOp.or]
  unfold resolve SW.raise; simp [hu, hf, anyFlag_empty]

section RebiasRange
open Grid

set_option exponentiation.threshold 33000 in
/-- A finite x87 value is an integer multiple of `2^−16445` (the smallest
subnormal), with `|A| < 2^32829`, and the integer is nonzero for a nonzero
value. -/
theorem decode_int (b : Bits fmt) (hfin : (decode b).isFinite = true) :
    ∃ A : Int, (decode b).rat = (A : Rat) * 2 ^ (-16445 : Int) ∧ A.natAbs < 2 ^ 32829 ∧
      ((decode b).isZero = false → A ≠ 0) := by
  have hv := decode_valid b
  generalize decode b = v at hv hfin ⊢
  cases v with
  | inf _ => simp [Value.isFinite] at hfin
  | nan _ _ => simp [Value.isFinite] at hfin
  | finite s be m =>
    have F := Value.finite_facts (f := fmt) Precision.extended.fmt_wf hv
    have hmin : fmt.minQuantumExp = -16445 := by decide
    have hmax : fmt.maxQuantumExp = 16320 := by decide
    have hp : fmt.p = 64 := rfl
    rw [hmin] at F; rw [hmax] at F; rw [hp] at F
    obtain ⟨hs, hq1, hq2, -, -⟩ := F
    generalize hS : (Value.finite s be m : Value fmt).sig = S at hs
    generalize hQ : (Value.finite s be m : Value fmt).qexp = Q at hq1 hq2
    obtain ⟨d, hd⟩ : ∃ d : Nat, Q = -16445 + d := ⟨(Q + 16445).toNat, by lia⟩
    subst hd
    refine ⟨(if s then -1 else 1) * ((S * 2 ^ d : Nat) : Int), ?_, ?_, ?_⟩
    · simp only [Value.rat, Value.toRat?, hS, hQ, Option.getD_some]
      rw [pow_add_nat]
      generalize (2 : Rat) ^ (-16445 : Int) = c
      cases s <;> simp only [Value.signRat] <;> push_cast <;> grind
    · have hd' : d ≤ 32765 := by lia
      have : S * 2 ^ d < 2 ^ 64 * 2 ^ 32765 :=
        Nat.mul_lt_mul_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) hd') (Nat.two_pow_pos _)
      have e : 2 ^ 64 * 2 ^ 32765 = 2 ^ 32829 := (Nat.pow_add 2 64 32765).symm
      cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, Int.one_mul, Int.neg_mul,
        Int.natAbs_neg, Int.natAbs_natCast] <;> lia
    · intro hz
      have hS0 : S ≠ 0 := by
        intro h0; subst h0
        simp only [Value.sig] at hS
        split at hS
        · subst hS; simp_all [Value.isZero, Value.cls]
        · have := Nat.two_pow_pos fmt.fracBits; lia
      have := Nat.two_pow_pos d
      cases s <;> simp <;> lia

theorem abs_mul_rat (x y : Rat) : (x*y).abs = x.abs * y.abs := by
  have h2 : ∀ a b : Rat, a < 0 → 0 < b → a * b < 0 := fun a b ha hb => by
    have := Rat.mul_lt_mul_of_pos_right ha hb; simpa using this
  have h3 : ∀ a b : Rat, a < 0 → b < 0 → 0 < a * b := fun a b ha hb => by
    have := h2 a (-b) ha (by grind); grind
  unfold Rat.abs
  rcases (Std.lt_trichotomy (a := x) (b := 0)) with hx | hx | hx <;>
  rcases (Std.lt_trichotomy (a := y) (b := 0)) with hy | hy | hy
  all_goals first
    | (subst hx; simp)
    | (subst hy; simp)
    | (have := h3 x y hx hy; grind)
    | (have := h2 x y hx hy; grind)
    | (have := h2 y x hy hx; grind)
    | (have := Rat.mul_pos hx hy; grind)

theorem abs_two_zpow (E : Int) : ((2 : Rat) ^ E).abs = 2 ^ E := by
  unfold Rat.abs; simp [Rat.le_of_lt (RatPow.two_zpow_pos E)]

/-- `N · 2^E` with `0 < |N| < 2^K` lies in `[2^E, 2^(E+K))`. -/
theorem int_mul_pow_range {N : Int} {E : Int} {K : Nat} (h0 : N ≠ 0) (hK : N.natAbs < 2 ^ K) :
    (2 : Rat) ^ E ≤ ((N : Rat) * 2 ^ E).abs ∧ ((N : Rat) * 2 ^ E).abs < 2 ^ (E + K) := by
  rw [abs_mul_rat, abs_two_zpow, abs_intCast]
  refine ⟨?_, (natMul_lt_pow E).mpr hK⟩
  have := (pow_le_natMul (m := N.natAbs) (n := 0) E).mpr (by have := Int.natAbs_pos.mpr h0; simp only [Nat.pow_zero]; lia)
  simpa using this


/-- The quotient of two such integers lies in `[2^−32890, 2^32829)`. -/
theorem div_range {A B : Int} (hA : A ≠ 0) (hB : B ≠ 0) (hAb : A.natAbs < 2 ^ 32829)
    (hBb : B.natAbs < 2 ^ 32829) {q : Rat} (e : q * B = A) :
    (2 : Rat) ^ (-32890 : Int) ≤ q.abs ∧ q.abs < 2 ^ (32829 : Int) := by
  have e' := congrArg Rat.abs e
  rw [abs_mul_rat, abs_intCast, abs_intCast] at e'
  have ha1 : (1 : Rat) ≤ (A.natAbs : Rat) := by
    have := Int.natAbs_pos.mpr hA; exact_mod_cast this
  have hb1 : (1 : Rat) ≤ (B.natAbs : Rat) := by
    have := Int.natAbs_pos.mpr hB; exact_mod_cast this
  have haM : (A.natAbs : Rat) < 2 ^ (32829 : Int) := by
    have := (natMul_lt_pow (m := A.natAbs) (n := 32829) 0).mpr hAb
    rwa [Rat.zpow_zero, Rat.mul_one, Int.zero_add] at this
  have hbM : (B.natAbs : Rat) < 2 ^ (32829 : Int) := by
    have := (natMul_lt_pow (m := B.natAbs) (n := 32829) 0).mpr hBb
    rwa [Rat.zpow_zero, Rat.mul_one, Int.zero_add] at this
  have hq0 : (0 : Rat) ≤ q.abs := Rat.abs_nonneg
  have h1 := Rat.mul_le_mul_of_nonneg_left hb1 hq0
  refine ⟨?_, ?_⟩
  · have hM : (2 : Rat) ^ (-32829 : Int) * 2 ^ (32829 : Int) = 1 := by
      rw [← Rat.zpow_add (by decide)]; rfl
    have hle : (2 : Rat) ^ (-32890 : Int) ≤ 2 ^ (-32829 : Int) := RatPow.two_zpow_le_iff.mpr (by decide)
    refine Rat.le_trans hle ?_
    false_or_by_contra
    rename_i hn
    have hlt : q.abs < 2 ^ (-32829 : Int) := Rat.not_le.mp hn
    have h2 := Rat.mul_lt_mul_of_pos_right hlt (RatPow.two_zpow_pos (32829 : Int))
    have h3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hbM) hq0
    rw [hM] at h2
    grind
  · grind

set_option exponentiation.threshold 66000 in
/-- **Every exact result is in a bounded range**: a nonzero exact result of
one of the six operations on finite x87 operands has magnitude in
`[2^−32890, 2^32829)`. -/
theorem arithExact_range {op : ArithOp} {dst src : Operand} {q : Rat}
    (h : arithExact op dst src = some q) (hq : q ≠ 0) :
    (2 : Rat) ^ (-32890 : Int) ≤ q.abs ∧ q.abs < 2 ^ (32829 : Int) := by
  unfold arithExact at h
  rcases dst with _ | ⟨a, _⟩ <;> rcases src with _ | ⟨b, _⟩ <;> simp only [reduceCtorEq] at h
  split at h
  case isFalse => cases h
  rename_i hfin
  simp only [Bool.and_eq_true] at hfin
  obtain ⟨A, hA, hAb, hA0⟩ := decode_int a hfin.1
  obtain ⟨B, hB, hBb, hB0⟩ := decode_int b hfin.2
  rw [hA, hB] at h
  have hle : ∀ {E : Int} {K : Nat}, (-32890 : Int) ≤ E → E + K ≤ 32829 → ∀ N : Int, N ≠ 0 →
      N.natAbs < 2 ^ K → (2 : Rat) ^ (-32890 : Int) ≤ ((N : Rat) * 2 ^ E).abs ∧
        ((N : Rat) * 2 ^ E).abs < 2 ^ (32829 : Int) := by
    intro E K h1 h2 N h0 hN
    have := int_mul_pow_range (E := E) h0 hN
    exact ⟨Rat.le_trans (RatPow.two_zpow_le_iff.mpr h1) this.1,
      Std.lt_of_lt_of_le this.2 (RatPow.two_zpow_le_iff.mpr h2)⟩
  have hadd : ∀ N : Int, N.natAbs < 2 ^ 32830 → q = (N : Rat) * 2 ^ (-16445 : Int) →
      (2 : Rat) ^ (-32890 : Int) ≤ q.abs ∧ q.abs < 2 ^ (32829 : Int) := by
    intro N hN e; subst e
    have h0 : N ≠ 0 := by intro h0; subst h0; apply hq; rw [Rat.intCast_zero, Rat.zero_mul]
    exact hle (by decide) (by decide) N h0 hN
  have hsum : (A + B).natAbs < 2 ^ 32830 := by have := Int.natAbs_add_le A B; lia
  have hdif : (A - B).natAbs < 2 ^ 32830 := by have := Int.natAbs_sub_le A B; lia
  have hdif' : (B - A).natAbs < 2 ^ 32830 := by have := Int.natAbs_sub_le B A; lia
  cases op <;> simp only [Option.some.injEq] at h
  · exact hadd (A + B) hsum (by rw [← h]; push_cast; grind)
  · exact hadd (A - B) hdif (by rw [← h]; push_cast; grind)
  · exact hadd (B - A) hdif' (by rw [← h]; push_cast; grind)
  · have e : q = ((A * B : Int) : Rat) * 2 ^ (-32890 : Int) := by
      rw [← h, show (-32890 : Int) = -16445 + -16445 by decide, Rat.zpow_add (by decide)]; push_cast; grind
    have h0 : A * B ≠ 0 := by intro h0; rw [h0] at e; simp at e; exact hq e
    have hm : (A * B).natAbs < 2 ^ 65658 := by
      rw [Int.natAbs_mul, show 65658 = 32829 + 32829 by rfl, Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hAb hBb
    rw [e]; exact hle (by decide) (by decide) _ h0 hm
  all_goals
    split at h
    · cases h
    rename_i hz
    simp only [Option.some.injEq] at h
  · have hB' := hB0 (by simpa using hz)
    have hc : (2 : Rat) ^ (-16445 : Int) ≠ 0 := Rat.ne_of_gt (RatPow.two_zpow_pos _)
    have hBr : (B : Rat) ≠ 0 := by exact_mod_cast hB'
    have hA' : A ≠ 0 := by intro h0; subst h0; apply hq; rw [← h]; simp [Rat.div_def]
    refine div_range hA' hB' hAb hBb ?_
    rw [← h]; grind
  · have hA' := hA0 (by simpa using hz)
    have hc : (2 : Rat) ^ (-16445 : Int) ≠ 0 := Rat.ne_of_gt (RatPow.two_zpow_pos _)
    have hAr : (A : Rat) ≠ 0 := by exact_mod_cast hA'
    have hB' : B ≠ 0 := by intro h0; subst h0; apply hq; rw [← h]; simp [Rat.div_def]
    refine div_range hB' hA' hBb hAb ?_
    rw [← h]; grind

/-- **The rebiased overflow result is in range**: for every exact result
that overflows at the precision control, the value scaled by `2^−24576`
rounds without overflow or underflow, so the register gets a finite
normal value with an exponent in the extended range. -/
theorem arithExact_rebias_overflow {op : ArithOp} {dst src : Operand} {q : Rat} (pc : Precision)
    (rm : RoundingMode) (h : arithExact op dst src = some q) (ho : (round pc.fmt rm q).2.overflow = true) :
    (rebiasResult pc rm q true).2.flags.overflow = false ∧
      (rebiasResult pc rm q true).2.flags.underflow = false := by
  have hlo := le_abs_of_overflow pc rm ho
  have hq : q ≠ 0 := by intro h0; subst h0; rw [round_zero] at ho; cases ho
  have R := arithExact_range h hq
  have hP := RatPow.two_zpow_pos (-(rebiasExp : Int))
  apply rebias_flags
  · simp only [ite_true]; rw [abs_mul_rat, abs_two_zpow]
    have := Rat.mul_le_mul_of_nonneg_right hlo (Rat.le_of_lt hP)
    rw [← Rat.zpow_add (by decide)] at this
    exact Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by decide)) this
  · simp only [ite_true]; rw [abs_mul_rat, abs_two_zpow]
    have := Rat.mul_lt_mul_of_pos_right R.2 hP
    rw [← Rat.zpow_add (by decide)] at this
    exact Std.lt_of_lt_of_le this (RatPow.two_zpow_le_iff.mpr (by decide))

/-- **The rebiased underflow result is in range**: likewise for every tiny
exact result (`pcTiny`, the condition `execArith` uses) scaled by
`2^24576`. -/
theorem arithExact_rebias_underflow {op : ArithOp} {dst src : Operand} {q : Rat} (pc : Precision)
    (rm : RoundingMode) (h : arithExact op dst src = some q) (ht : pcTiny pc rm q = true) :
    (rebiasResult pc rm q false).2.flags.overflow = false ∧
      (rebiasResult pc rm q false).2.flags.underflow = false := by
  have hhi := abs_lt_of_tiny pc rm ht
  have hq : q ≠ 0 := by intro h0; subst h0; simp [pcTiny] at ht
  have R := arithExact_range h hq
  have hP := RatPow.two_zpow_pos (rebiasExp : Int)
  apply rebias_flags
  · simp only [Bool.false_eq_true, ite_false]; rw [abs_mul_rat, abs_two_zpow]
    have := Rat.mul_le_mul_of_nonneg_right R.1 (Rat.le_of_lt hP)
    rw [← Rat.zpow_add (by decide)] at this
    exact Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by decide)) this
  · simp only [Bool.false_eq_true, ite_false]; rw [abs_mul_rat, abs_two_zpow]
    have := Rat.mul_lt_mul_of_pos_right hhi hP
    rw [← Rat.zpow_add (by decide)] at this
    exact Std.lt_of_lt_of_le this (RatPow.two_zpow_le_iff.mpr (by decide))


/-! ### The overflow test of `execArith`

On the finite branch the overflow flag of `arithPC` is that of `round` at
`⟨15, p⟩`, at every precision control, and the flag is only ever set on the
finite branch. -/

theorem propagate2_none {a b : Bits fmt} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    X87.propagate [a, b] = none := by
  simp [X87.propagate, List.filter, ha, hb]

theorem denormalFlag_overflow (l : List (Bits fmt)) : (x87Policy.denormalFlag fmt l).overflow = false := by
  unfold Policy.denormalFlag; cases x87Policy.denormalOperand <;> rfl

theorem markDE_overflow (m : Bool) (ops : List (Bits fmt)) (fl : Flags) :
    (markDE m ops fl).overflow = fl.overflow := by
  unfold markDE; split <;> rfl

theorem pcFinite_overflow (pc : Precision) (rm : RoundingMode) (q : Rat) (zs : Bool) :
    (pcFinite pc rm q zs).2.overflow = (round pc.fmt rm q).2.overflow := by
  unfold pcFinite; split
  · rename_i h; subst h; rw [round_zero]
  · rfl

theorem addBitsPC_overflow (pc : Precision) (rm : RoundingMode) {a b : Bits fmt}
    (ha : (decode a).isFinite = true) (hb : (decode b).isFinite = true) :
    (addBitsPC pc rm a b).2.overflow = (round pc.fmt rm ((decode a).rat + (decode b).rat)).2.overflow := by
  have hna : a.isNaN = false := Bits.isNaN_eq_false_of_isFinite ha
  have hnb : b.isNaN = false := Bits.isNaN_eq_false_of_isFinite hb
  generalize hA : decode a = A at ha
  generalize hB : decode b = B at hb
  cases A with
  | inf _ => cases ha
  | nan _ _ => cases ha
  | finite s be m =>
  cases B with
  | inf _ => cases hb
  | nan _ _ => cases hb
  | finite t be' m' =>
  have hfl : x87Policy.flushInput fmt = none := rfl
  have hn2 : x87Policy.nan.nan2 a b = none := propagate2_none hna hnb
  rw [← hA, ← hB]
  cases pc
  all_goals
    simp only [addBitsPC, addBitsP, IEEEFloat.Spec.add, Policy.unpack2, hfl, hn2, hA, hB, Flags.or_overflow,
      denormalFlag_overflow, Bool.or_false]
  · exact pcFinite_overflow _ _ _ _
  · exact pcFinite_overflow _ _ _ _
  · rw [← pcFinite_extended]; exact pcFinite_overflow _ _ _ _

theorem subBitsPC_overflow (pc : Precision) (rm : RoundingMode) {a b : Bits fmt}
    (ha : (decode a).isFinite = true) (hb : (decode b).isFinite = true) :
    (subBitsPC pc rm a b).2.overflow = (round pc.fmt rm ((decode a).rat - (decode b).rat)).2.overflow := by
  have hna : a.isNaN = false := Bits.isNaN_eq_false_of_isFinite ha
  have hnb : b.isNaN = false := Bits.isNaN_eq_false_of_isFinite hb
  generalize hA : decode a = A at ha
  generalize hB : decode b = B at hb
  cases A with
  | inf _ => cases ha
  | nan _ _ => cases ha
  | finite s be m =>
  cases B with
  | inf _ => cases hb
  | nan _ _ => cases hb
  | finite t be' m' =>
  have hfl : x87Policy.flushInput fmt = none := rfl
  have hn2 : x87Policy.nan.nan2 a b = none := propagate2_none hna hnb
  rw [← hA, ← hB]
  cases pc
  all_goals
    simp only [subBitsPC, subBitsP, IEEEFloat.Spec.sub, Policy.unpack2, hfl, hn2, hA, hB, Flags.or_overflow,
      denormalFlag_overflow, Bool.or_false]
  · exact pcFinite_overflow _ _ _ _
  · exact pcFinite_overflow _ _ _ _
  · rw [← pcFinite_extended]; exact pcFinite_overflow _ _ _ _

theorem mulBitsPC_overflow (pc : Precision) (rm : RoundingMode) {a b : Bits fmt}
    (ha : (decode a).isFinite = true) (hb : (decode b).isFinite = true) :
    (mulBitsPC pc rm a b).2.overflow = (round pc.fmt rm ((decode a).rat * (decode b).rat)).2.overflow := by
  have hna : a.isNaN = false := Bits.isNaN_eq_false_of_isFinite ha
  have hnb : b.isNaN = false := Bits.isNaN_eq_false_of_isFinite hb
  generalize hA : decode a = A at ha
  generalize hB : decode b = B at hb
  cases A with
  | inf _ => cases ha
  | nan _ _ => cases ha
  | finite s be m =>
  cases B with
  | inf _ => cases hb
  | nan _ _ => cases hb
  | finite t be' m' =>
  have hfl : x87Policy.flushInput fmt = none := rfl
  have hn2 : x87Policy.nan.nan2 a b = none := propagate2_none hna hnb
  rw [← hA, ← hB]
  cases pc
  all_goals
    simp only [mulBitsPC, mulBitsP, IEEEFloat.Spec.mul, Policy.unpack2, hfl, hn2, hA, hB, Flags.or_overflow,
      denormalFlag_overflow, Bool.or_false]
  · exact pcFinite_overflow _ _ _ _
  · exact pcFinite_overflow _ _ _ _
  · rw [← pcFinite_extended]; exact pcFinite_overflow _ _ _ _

theorem divBitsPC_overflow (pc : Precision) (rm : RoundingMode) {a b : Bits fmt}
    (ha : (decode a).isFinite = true) (hb : (decode b).isFinite = true) (hb0 : (decode b).isZero = false) :
    (divBitsPC pc rm a b).2.overflow = (round pc.fmt rm ((decode a).rat / (decode b).rat)).2.overflow := by
  have hna : a.isNaN = false := Bits.isNaN_eq_false_of_isFinite ha
  have hnb : b.isNaN = false := Bits.isNaN_eq_false_of_isFinite hb
  generalize hA : decode a = A at ha
  generalize hB : decode b = B at hb hb0
  cases A with
  | inf _ => cases ha
  | nan _ _ => cases ha
  | finite s be m =>
  cases B with
  | inf _ => cases hb
  | nan _ _ => cases hb
  | finite t be' m' =>
  have hfl : x87Policy.flushInput fmt = none := rfl
  have hn2 : x87Policy.nan.nan2 a b = none := propagate2_none hna hnb
  rw [← hA, ← hB]
  cases pc
  all_goals
    simp only [divBitsPC, divBitsP, IEEEFloat.Spec.div, Policy.unpack2, hfl, hn2, hA, hB, hb0, Flags.or_overflow,
      denormalFlag_overflow, Bool.or_false, Bool.false_eq_true, ite_false]
  · exact pcFinite_overflow _ _ _ _
  · exact pcFinite_overflow _ _ _ _
  · rw [← pcFinite_extended]; exact pcFinite_overflow _ _ _ _

/-- **The overflow flag `execArith` tests is `round`'s**: on the finite
branch (`arithExact = some q`) the overflow flag of `arithPC` is that of
`round pc.fmt rm q`, at every precision control. -/
theorem arithPC_overflow {op : ArithOp} {dst src : Operand} {q : Rat} (pc : Precision)
    (rm : RoundingMode) (h : arithExact op dst src = some q) :
    (arithPC op pc rm dst src).2.flags.overflow = (round pc.fmt rm q).2.overflow := by
  unfold arithExact at h
  rcases dst with _ | ⟨a, da⟩ <;> rcases src with _ | ⟨b, db⟩ <;> simp only [reduceCtorEq] at h
  split at h
  case isFalse => cases h
  rename_i hfin
  simp only [Bool.and_eq_true] at hfin
  obtain ⟨ha, hb⟩ := hfin
  cases op <;>
    simp only [arithPC, addPC, subPC, mulPC, divPC, arith2, markDE_overflow] <;>
    simp only [Option.some.injEq] at h
  · rw [← h]; exact addBitsPC_overflow pc rm ha hb
  · rw [← h]; exact subBitsPC_overflow pc rm ha hb
  · rw [← h]; exact subBitsPC_overflow pc rm hb ha
  · rw [← h]; exact mulBitsPC_overflow pc rm ha hb
  all_goals
    split at h
    · cases h
    rename_i hz
    simp only [Option.some.injEq] at h
  · rw [← h]; exact divBitsPC_overflow pc rm ha hb (by simpa using hz)
  · rw [← h]; exact divBitsPC_overflow pc rm hb ha (by simpa using hz)

theorem propagate_overflow (l : List (Bits fmt)) (r : Bits fmt × Flags) (h : X87.propagate l = some r) :
    r.2.overflow = false := by
  unfold X87.propagate at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h; subst h; rfl

theorem invalid_overflow : (x87Policy.invalid fmt).2.overflow = false := rfl

theorem propagate2_eq_none {a b : Bits fmt} (h : X87.propagate [a, b] = none) :
    (decode a).isNaN = false ∧ (decode b).isNaN = false := by
  unfold X87.propagate at h
  split at h
  · rename_i hf
    have ha : a ∉ [a, b].filter Bits.isNaN := by rw [hf]; simp
    have hb : b ∉ [a, b].filter Bits.isNaN := by rw [hf]; simp
    simp only [List.mem_filter, List.mem_cons, true_or, or_true, true_and, Bool.not_eq_true] at ha hb
    exact ⟨ha, hb⟩
  · cases h

theorem addBitsPC_finite_of_overflow (pc : Precision) (rm : RoundingMode) {a b : Bits fmt}
    (h : (addBitsPC pc rm a b).2.overflow = true) :
    (decode a).isFinite = true ∧ (decode b).isFinite = true := by
  have hfl : x87Policy.flushInput fmt = none := rfl
  revert h
  cases pc
  all_goals
    simp only [addBitsPC, addBitsP, IEEEFloat.Spec.add, Policy.unpack2, hfl]
    cases hn : x87Policy.nan.nan2 a b with
    | some r => intro h; simp only at h; rw [propagate_overflow _ r hn] at h; cases h
    | none =>
      obtain ⟨hna, hnb⟩ := propagate2_eq_none hn
      simp only
      revert hna hnb
      cases decode a <;> cases decode b <;>
        simp [Value.isFinite, Value.isNaN, Flags.or_overflow, denormalFlag_overflow] <;> split <;> rfl

theorem subBitsPC_finite_of_overflow (pc : Precision) (rm : RoundingMode) {a b : Bits fmt}
    (h : (subBitsPC pc rm a b).2.overflow = true) :
    (decode a).isFinite = true ∧ (decode b).isFinite = true := by
  have hfl : x87Policy.flushInput fmt = none := rfl
  revert h
  cases pc
  all_goals
    simp only [subBitsPC, subBitsP, IEEEFloat.Spec.sub, Policy.unpack2, hfl]
    cases hn : x87Policy.nan.nan2 a b with
    | some r => intro h; simp only at h; rw [propagate_overflow _ r hn] at h; cases h
    | none =>
      obtain ⟨hna, hnb⟩ := propagate2_eq_none hn
      simp only
      revert hna hnb
      cases decode a <;> cases decode b <;>
        simp [Value.isFinite, Value.isNaN, Flags.or_overflow, denormalFlag_overflow] <;> split <;> rfl

theorem mulBitsPC_finite_of_overflow (pc : Precision) (rm : RoundingMode) {a b : Bits fmt}
    (h : (mulBitsPC pc rm a b).2.overflow = true) :
    (decode a).isFinite = true ∧ (decode b).isFinite = true := by
  have hfl : x87Policy.flushInput fmt = none := rfl
  revert h
  cases pc
  all_goals
    simp only [mulBitsPC, mulBitsP, IEEEFloat.Spec.mul, Policy.unpack2, hfl]
    cases hn : x87Policy.nan.nan2 a b with
    | some r => intro h; simp only at h; rw [propagate_overflow _ r hn] at h; cases h
    | none =>
      obtain ⟨hna, hnb⟩ := propagate2_eq_none hn
      simp only
      revert hna hnb
      cases decode a <;> cases decode b <;>
        simp [Value.isFinite, Value.isNaN, Flags.or_overflow, denormalFlag_overflow] <;> split <;> rfl

theorem divBitsPC_finite_of_overflow (pc : Precision) (rm : RoundingMode) {a b : Bits fmt}
    (h : (divBitsPC pc rm a b).2.overflow = true) :
    (decode a).isFinite = true ∧ (decode b).isFinite = true ∧ (decode b).isZero = false := by
  have hfl : x87Policy.flushInput fmt = none := rfl
  revert h
  cases pc
  all_goals
    simp only [divBitsPC, divBitsP, IEEEFloat.Spec.div, Policy.unpack2, hfl]
    cases hn : x87Policy.nan.nan2 a b with
    | some r => intro h; simp only at h; rw [propagate_overflow _ r hn] at h; cases h
    | none =>
      obtain ⟨hna, hnb⟩ := propagate2_eq_none hn
      simp only
      revert hna hnb
      cases decode a <;> cases decode b <;>
        simp [Value.isFinite, Value.isNaN, denormalFlag_overflow] <;>
        (repeat' split) <;> (try simp_all) <;> rfl

/-- The overflow flag of `arithPC` is set only on the finite branch. -/
theorem arithExact_of_overflow {op : ArithOp} {dst src : Operand} {pc : Precision} {rm : RoundingMode}
    (h : (arithPC op pc rm dst src).2.flags.overflow = true) : ∃ q, arithExact op dst src = some q := by
  rcases dst with _ | ⟨a, da⟩ <;> rcases src with _ | ⟨b, db⟩
  all_goals try (cases op <;> cases h)
  cases op <;> simp only [arithPC, addPC, subPC, mulPC, divPC, arith2, markDE_overflow] at h <;>
    simp only [arithExact]
  · obtain ⟨ha, hb⟩ := addBitsPC_finite_of_overflow pc rm h; simp [ha, hb]
  · obtain ⟨ha, hb⟩ := subBitsPC_finite_of_overflow pc rm h; simp [ha, hb]
  · obtain ⟨hb, ha⟩ := subBitsPC_finite_of_overflow pc rm h; simp [ha, hb]
  · obtain ⟨ha, hb⟩ := mulBitsPC_finite_of_overflow pc rm h; simp [ha, hb]
  · obtain ⟨ha, hb, hz⟩ := divBitsPC_finite_of_overflow pc rm h; simp [ha, hb, hz]
  · obtain ⟨hb, ha, hz⟩ := divBitsPC_finite_of_overflow pc rm h; simp [ha, hb, hz]

/-- **The rebias range, from what `execArith` tests**: whenever the
overflow flag of `arithPC` is set, the exact result exists and its
rebiased rounding raises neither overflow nor underflow. -/
theorem execArith_rebias_overflow {op : ArithOp} {dst src : Operand} (pc : Precision)
    (rm : RoundingMode) (ho : (arithPC op pc rm dst src).2.flags.overflow = true) :
    ∃ q, arithExact op dst src = some q ∧
      (rebiasResult pc rm q true).2.flags.overflow = false ∧
      (rebiasResult pc rm q true).2.flags.underflow = false := by
  obtain ⟨q, hq⟩ := arithExact_of_overflow ho
  exact ⟨q, hq, arithExact_rebias_overflow pc rm hq (by rw [← arithPC_overflow pc rm hq]; exact ho)⟩

end RebiasRange

end X87
end X86Float
