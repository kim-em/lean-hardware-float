/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Arith
public import X86Float.Theory.Env
-- the `@[csimp]` hooks, so that the wrappers below compile to the fast operations
public import X86Float.X87.Csimp
public import X86Float.X87.CsimpArith

open IEEEFloat

@[expose] public section

/-!
# The x87 environment (milestone 20c)

The x87 control word and the parts of the status word the value-level API
needs, and the x87 operations threaded through them (Intel SDM Vol. 1
§8.1.5 for the control word, §8.1.3 for the status word, §4.9 and §8.4–8.5
for the exceptions).

* **The control word** is the 16-bit word itself (`Env.cw`): `fldcw` and
  `fnstcw` copy it, so saving and restoring it is exact.  Its fields are
  read off it: the rounding control `RC` (bits 10–11, `rcMode`), the
  precision control `PC` (bits 8–9, `pcOf`) and the six exception masks
  `IM DM ZM OM UM PM` (bits 0–5, `masksOf`, `true` = masked).  The other
  bits (6, 7 and the infinity-control bit 12) have no effect on the
  operations modelled here.
* **The status word** (`SW`): the six sticky flags `IE DE ZE OE UE PE` and
  the condition codes `C0 C1 C2 C3`.  `C1` and the codes are written by
  each instruction that defines them, the flags accumulate.  `TOP`, the
  stack-fault flag `SF` and the stack meaning of `C1` are out of scope
  (PLAN.md, *Out of scope*).  `ES` and `B` (part 20d) record a pending
  unmasked exception; with every exception masked they stay 0.
* **Scope.** Part 20c specifies the operations at precision control
  extended with every exception masked (`inScope`), which includes the
  `FNINIT` and Linux default `0x037F` (`defaultCW`).  What the other
  settings do is part 20d's: with an exception unmasked, an exception that
  occurs is deferred and the destination may or may not be written, and
  with `PC` single or double some instructions round to 24 or 53 bits.
  Neither is stated here.  Outside the scope every environment-threaded
  operation returns `none`, which means *not specified by this part*, not
  that the instruction has no effect.  The sign-bit operations `fchs` and
  `fabs` and `fxam` raise no floating-point exception and do not round, so
  they are defined under every control word.
* **Operations.** `Env.run` runs a masked operation of `X86Float.X87` in
  the control word's rounding mode, accumulates its flags into the sticky
  flags and writes its `C1`.  The comparisons write `C3 C2 C0` (`fcom`,
  `fucom`, `ftst`) or return the `ZF PF CF` update (`fcomi`, `fucomi`,
  which leave `C3 C2 C0` alone), and clear `C1`.

The theorems: under the default control word every operation is its
masked specification in round to nearest (`run_of_default` and the
per-operation `…Env_default`), and in scope every operation is its masked
specification in the control word's rounding mode (`run_of_inScope`); the
sticky flags never decrease along a sequence of operations
(`Env.runSeq_flags_le`, with `…Env_sticky` for each operation).
-/

namespace X86Float
namespace X87

/-! ## The control word -/

/-- The precision-control field `PC` (bits 8–9): `00` single, `01`
reserved, `10` double, `11` extended. -/
inductive PrecisionControl where
  | single | reserved | double | extended
deriving DecidableEq, Repr, Inhabited

/-- `PC` of a control word. -/
def pcOf (cw : BitVec 16) : PrecisionControl :=
  match cw.getLsbD 9, cw.getLsbD 8 with
  | false, false => .single
  | false, true => .reserved
  | true, false => .double
  | true, true => .extended

/-- The exception masks `IM DM ZM OM UM PM` (bits 0–5) of a control word,
`true` meaning masked. -/
def masksOf (cw : BitVec 16) : Flags where
  invalid := cw.getLsbD 0
  denormal := cw.getLsbD 1
  divByZero := cw.getLsbD 2
  overflow := cw.getLsbD 3
  underflow := cw.getLsbD 4
  precision := cw.getLsbD 5

/-- Is a flag of `fl` set whose exception the control word `cw` leaves
unmasked?  Then a fault is pending, and `ES` and `B` read 1. -/
def unmaskedAny (cw : BitVec 16) (fl : Flags) : Bool :=
  let m := masksOf cw
  fl.invalid && !m.invalid || fl.denormal && !m.denormal || fl.divByZero && !m.divByZero ||
    fl.overflow && !m.overflow || fl.underflow && !m.underflow || fl.precision && !m.precision

/-- Are all six exceptions masked? -/
def allMasked (m : Flags) : Bool :=
  m.invalid && m.denormal && m.divByZero && m.overflow && m.underflow && m.precision

/-- The control words part 20c specifies: precision control extended and
every exception masked. -/
@[inline] def inScope (cw : BitVec 16) : Bool := pcOf cw == .extended && allMasked (masksOf cw)

/-- The rounding control as two bits: `RC = 11` is bit 10 and bit 11. -/
def rcOfBits (b10 b11 : Bool) : RoundingMode :=
  match b11, b10 with
  | false, false => .nearestEven
  | false, true => .down
  | true, false => .up
  | true, true => .towardZero

/-! ## The status word -/

/-- The status-word fields of the value-level API: the sticky flags and the
condition codes. -/
structure SW where
  flags : Flags := {}
  c0 : Bool := false
  c1 : Bool := false
  c2 : Bool := false
  c3 : Bool := false
  /-- The exception summary status `ES` (bit 7): an unmasked exception is
  pending (part 20d).  Always 0 with every exception masked. -/
  es : Bool := false
  /-- The FPU busy bit `B` (bit 15), which mirrors `ES`. -/
  b : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- The 16-bit status word of an `SW` (`fnstsw`): the flags in bits 0–5,
`ES` bit 7, `C0` bit 8, `C1` bit 9, `C2` bit 10, `C3` bit 14, `B` bit 15;
`SF` and `TOP` zero. -/
def SW.toBits (s : SW) : BitVec 16 :=
  BitVec.ofNat 16 (Flags.toNat s.flags + (if s.es then 2 ^ 7 else 0) + (if s.c0 then 2 ^ 8 else 0) +
    (if s.c1 then 2 ^ 9 else 0) + (if s.c2 then 2 ^ 10 else 0) + (if s.c3 then 2 ^ 14 else 0) +
    (if s.b then 2 ^ 15 else 0))

/-- The `SW` fields of a 16-bit status word. -/
def SW.ofBits (w : BitVec 16) : SW where
  flags := Flags.ofNat w.toNat
  c0 := w.getLsbD 8
  c1 := w.getLsbD 9
  c2 := w.getLsbD 10
  c3 := w.getLsbD 14
  es := w.getLsbD 7
  b := w.getLsbD 15

/-! ## The environment -/

/-- The x87 environment: the control word and the status word. -/
structure Env where
  cw : BitVec 16 := defaultCW
  sw : SW := {}
deriving DecidableEq, Repr, Inhabited

namespace Env

/-- `FNINIT`: control word `0x037F`, status word clear. -/
def default : Env := {}

/-- The rounding mode of the control word. -/
@[inline] def mode (env : Env) : RoundingMode := rcMode env.cw

/-- Is the control word in part 20c's scope (`inScope`)? -/
@[inline] def inScope (env : Env) : Bool := X87.inScope env.cw

/-- `fldcw`: load a control word.  A sticky flag that the new word
unmasks makes the exception pending, and `ES` and `B` read 1 at once
(`fnstsw` after the `fldcw`; the fault itself arrives at the next waiting
instruction).  Observed on the AMD EPYC 9R14 and the Intel Xeon 8488C
for each of the six flags: `cwseq.txt` under
`tests/hw/x87/observations/AuthenticAMD-0x19-0x11/` and
`.../GenuineIntel-0x6-0x8f/`, note-3d-fldcw.txt.  `ES` and `B` already set stay set: with a fault
already pending, `fldcw` is itself a waiting instruction and delivers the
fault without loading the word (the same report), so no re-masking
`fldcw` ever runs with `ES` set. -/
def fldcw (env : Env) (cw : BitVec 16) : Env :=
  let p := unmaskedAny cw env.sw.flags
  { env with cw := cw, sw := { env.sw with es := env.sw.es || p, b := env.sw.b || p } }

/-- `fnstcw`: the control word. -/
def fnstcw (env : Env) : BitVec 16 := env.cw

/-- Record an operation's status: accumulate the flags, write `C1`. -/
@[inline] def record (env : Env) (st : Status) : Env :=
  { env with sw := { env.sw with flags := env.sw.flags ||| st.flags, c1 := st.c1 } }

/-- Record a comparison's outcome: accumulate the flags, write `C1` when
the instruction writes it (not `fcomi`/`fucomi`), and write `C3 C2 C0` from
the update when `cc` (the `fcom` family) and the update is `some`. -/
def recordCmp (env : Env) (cc : Bool) (o : CmpOutcome) : Env :=
  let env' := if o.writesC1 then env.record o.status
    else { env with sw := { env.sw with flags := env.sw.flags ||| o.status.flags } }
  match cc, o.codes with
  | true, some (c3, c2, c0) => { env' with sw := { env'.sw with c3 := c3, c2 := c2, c0 := c0 } }
  | _, _ => env'

/-- The outcome of an operation in scope: its result, and its status
recorded. -/
def ok {α : Type} (p : α × Status) (env : Env) : Option (α × Env) := some (p.1, env.record p.2)

/-- Write the outcome of `fxam`: the class in `C3 C2 C0`, the sign in
`C1`. -/
def writeFxam (env : Env) (r : FxamClass × Bool) : Env :=
  { env with sw := { env.sw with c3 := r.1.codes.1, c2 := r.1.codes.2.1, c0 := r.1.codes.2.2,
                                 c1 := r.2 } }

/-- Run a masked operation (given its rounding mode) in the environment:
in scope, its result in the control word's rounding mode, with its status
recorded; `none` (part 20d) otherwise. -/
@[inline] def run {α : Type} (env : Env) (op : RoundingMode → α × Status) : Option (α × Env) :=
  if env.inScope then
    let r := op env.mode
    some (r.1, env.record r.2)
  else none

/-- Run a comparison: in scope, its codes update (for `fcomi`/`fucomi`) and
the recorded outcome. -/
@[inline] def runCmp (env : Env) (cc : Bool) (o : CmpOutcome) :
    Option (Option (Bool × Bool × Bool) × Env) :=
  if env.inScope then some (o.codes, env.recordCmp cc o) else none

/-- A sequence of environment steps, stopping at the first `none`. -/
def runSeq : List (Env → Option Env) → Env → Option Env
  | [], env => some env
  | s :: ss, env => (s env).bind (runSeq ss)

end Env

/-! ## The operations in an environment -/

section Ops
variable (env : Env)

/-- `fld m32fp`. -/
def fld32Env (a : BitVec 32) : Option (F80 × Env) := env.run fun _ => fld32 a
/-- `fld m64fp`. -/
def fld64Env (a : BitVec 64) : Option (F80 × Env) := env.run fun _ => fld64 a
/-- `fst`/`fstp m32fp`, rounding in `RC`. -/
def fst32Env (x : F80) : Option (BitVec 32 × Env) := env.run fun rm => fst32 rm x
/-- `fst`/`fstp m64fp`, rounding in `RC`. -/
def fst64Env (x : F80) : Option (BitVec 64 × Env) := env.run fun rm => fst64 rm x
/-- `fild` (`w` = 16, 32, 64). -/
def fildEnv (w : Nat) (n : BitVec w) : Option (F80 × Env) := env.run fun _ => fild w n
/-- `fist`/`fistp` (`w` = 16, 32, 64), rounding in `RC`. -/
def fistEnv (w : Nat) (x : F80) : Option (BitVec w × Env) := env.run fun rm => fist rm w x
/-- `fisttp` (`w` = 16, 32, 64): truncation whatever `RC`. -/
def fisttpEnv (w : Nat) (x : F80) : Option (BitVec w × Env) := env.run fun _ => fisttp w x

/-- An arithmetic instruction on its destination and source operands,
rounding in `RC`. -/
def arithEnv (op : ArithOp) (dst src : Operand) : Option (F80 × Env) :=
  env.run fun rm => arith op rm dst src
/-- A register form (`arithReg`). -/
def arithRegEnv (op : ArithOp) (dst src : F80) : Option (F80 × Env) :=
  env.run fun rm => arithReg op rm dst src
/-- `op m32fp`. -/
def arithM32Env (op : ArithOp) (st0 : F80) (m : BitVec 32) : Option (F80 × Env) :=
  env.run fun rm => arithM32 op rm st0 m
/-- `op m64fp`. -/
def arithM64Env (op : ArithOp) (st0 : F80) (m : BitVec 64) : Option (F80 × Env) :=
  env.run fun rm => arithM64 op rm st0 m
/-- `fiop m16int`, `m32int`. -/
def arithIntEnv (op : ArithOp) (w : Nat) (st0 : F80) (n : BitVec w) : Option (F80 × Env) :=
  env.run fun rm => arithInt op rm w st0 n
/-- `fsqrt`, rounding in `RC`. -/
def fsqrtEnv (x : F80) : Option (F80 × Env) := env.run fun rm => fsqrt rm x
/-- The library's `fma` (no instruction), rounding in `RC`. -/
def fmaEnv (x y z : F80) : Option (F80 × Env) := env.run fun rm => fma rm x y z

/-- `fchs`, under every control word: no flags, `C1` cleared. -/
def fchsEnv (x : F80) : F80 × Env := let r := fchs x; (r.1, env.record r.2)
/-- `fabs`, under every control word: no flags, `C1` cleared. -/
def fabsEnv (x : F80) : F80 × Env := let r := fabs x; (r.1, env.record r.2)
/-- `fxam`, under every control word: the class in `C3 C2 C0`, the sign in
`C1`; no flags. -/
def fxamEnv (x : F80) : Env := env.writeFxam (fxam x)

/-- `fcom`/`fcomp`/`fcompp ST(i)`: writes `C3 C2 C0`. -/
def fcomEnv (st0 sti : F80) : Option Env := (env.runCmp true (fcom st0 sti)).map Prod.snd
/-- `fcom`/`fcomp m32fp`. -/
def fcomM32Env (st0 : F80) (m : BitVec 32) : Option Env :=
  (env.runCmp true (fcomM32 st0 m)).map Prod.snd
/-- `fcom`/`fcomp m64fp`. -/
def fcomM64Env (st0 : F80) (m : BitVec 64) : Option Env :=
  (env.runCmp true (fcomM64 st0 m)).map Prod.snd
/-- `fucom`/`fucomp`/`fucompp ST(i)`. -/
def fucomEnv (st0 sti : F80) : Option Env := (env.runCmp true (fucom st0 sti)).map Prod.snd
/-- `ftst`. -/
def ftstEnv (st0 : F80) : Option Env := (env.runCmp true (ftst st0)).map Prod.snd
/-- `fcomi`/`fcomip`: the `ZF PF CF` update; `C3 C2 C0` unchanged. -/
def fcomiEnv (st0 sti : F80) : Option (Option (Bool × Bool × Bool) × Env) :=
  env.runCmp false (fcomi st0 sti)
/-- `fucomi`/`fucomip`: the `ZF PF CF` update; `C3 C2 C0` unchanged. -/
def fucomiEnv (st0 sti : F80) : Option (Option (Bool × Bool × Bool) × Env) :=
  env.runCmp false (fucomi st0 sti)

end Ops

/-! ## The default control word -/

theorem inScope_default : inScope defaultCW = true := by decide
theorem rcMode_default : rcMode defaultCW = .nearestEven := by decide
theorem pcOf_default : pcOf defaultCW = .extended := by decide
theorem masksOf_default : masksOf defaultCW = ⟨true, true, true, true, true, true⟩ := by decide

/-- The rounding control read bit by bit. -/
theorem rcMode_eq (cw : BitVec 16) : rcMode cw = rcOfBits (cw.getLsbD 10) (cw.getLsbD 11) := by
  unfold rcMode
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize cw.toNat = n
  have : n / 1024 % 4 = 0 ∨ n / 1024 % 4 = 1 ∨ n / 1024 % 4 = 2 ∨ n / 1024 % 4 = 3 := by lia
  rcases this with h | h | h | h <;> rw [h] <;> simp only [rcOfBits] <;>
    (have e10 : n / 2 ^ 10 % 2 = n / 1024 % 4 % 2 := by lia
     have e11 : n / 2 ^ 11 % 2 = n / 1024 % 4 / 2 := by lia
     rw [h] at e10 e11; simp [e10, e11])

/-- Setting `RC` to `11` (`or ah, 0x0C`) gives round toward zero. -/
theorem rcMode_or_0C00 (cw : BitVec 16) : rcMode (cw ||| 0x0C00#16) = .towardZero := by
  rw [rcMode_eq]; simp; rfl

/-- ... and leaves `PC` and the masks alone. -/
theorem pcOf_or_0C00 (cw : BitVec 16) : pcOf (cw ||| 0x0C00#16) = pcOf cw := by
  unfold pcOf; simp

theorem masksOf_or_0C00 (cw : BitVec 16) : masksOf (cw ||| 0x0C00#16) = masksOf cw := by
  unfold masksOf; simp

theorem inScope_or_0C00 (cw : BitVec 16) : inScope (cw ||| 0x0C00#16) = inScope cw := by
  unfold inScope; rw [pcOf_or_0C00, masksOf_or_0C00]

namespace Env

theorem mode_default : Env.default.mode = .nearestEven := rcMode_default

/-! ## Projection to the default control word -/

/-- In scope, an operation is its masked specification in the control
word's rounding mode. -/
theorem run_of_inScope {α : Type} {env : Env} (h : env.inScope = true) (op : RoundingMode → α × Status) :
    env.run op = ok (op env.mode) env := by
  unfold run; rw [ite_eq_left h]; rfl

theorem run_of_not_inScope {α : Type} {env : Env} (h : env.inScope = false)
    (op : RoundingMode → α × Status) : env.run op = none := by
  unfold run; rw [ite_eq_right (by simp [h])]

/-- **Projection to the default.**  Under the control word `0x037F` an
operation is its masked specification in round to nearest. -/
theorem run_of_default {α : Type} {env : Env} (h : env.cw = defaultCW) (op : RoundingMode → α × Status) :
    env.run op = ok (op .nearestEven) env := by
  have hs : env.inScope = true := by unfold inScope; rw [h]; exact inScope_default
  have hm : env.mode = .nearestEven := by unfold mode; rw [h]; exact rcMode_default
  rw [run_of_inScope hs, hm]

theorem runCmp_of_default {env : Env} (h : env.cw = defaultCW) (cc : Bool) (o : CmpOutcome) :
    env.runCmp cc o = some (o.codes, env.recordCmp cc o) := by
  have hs : env.inScope = true := by unfold inScope; rw [h]; exact inScope_default
  unfold runCmp; rw [ite_eq_left hs]

theorem runCmp_of_not_inScope {env : Env} (h : env.inScope = false) (cc : Bool) (o : CmpOutcome) :
    env.runCmp cc o = none := by
  unfold runCmp; rw [ite_eq_right (by simp [h])]

/-! ## Sticky flags -/

theorem record_flags (env : Env) (st : Status) :
    (env.record st).sw.flags = env.sw.flags ||| st.flags := rfl

theorem record_flags_le (env : Env) (st : Status) : env.sw.flags ≤ (env.record st).sw.flags :=
  Flags.le_or_left _ _

theorem record_raised_le (env : Env) (st : Status) : st.flags ≤ (env.record st).sw.flags :=
  Flags.le_or_right _ _

theorem record_cw (env : Env) (st : Status) : (env.record st).cw = env.cw := rfl

theorem recordCmp_flags (env : Env) (cc : Bool) (o : CmpOutcome) :
    (env.recordCmp cc o).sw.flags = env.sw.flags ||| o.status.flags := by
  unfold recordCmp
  split <;> (split <;> rfl)

theorem recordCmp_cw (env : Env) (cc : Bool) (o : CmpOutcome) : (env.recordCmp cc o).cw = env.cw := by
  unfold recordCmp
  split <;> (split <;> rfl)

/-- A comparison that writes `C1` (the `fcom` family, `ftst`) records its
`C1`. -/
theorem recordCmp_c1 (env : Env) (cc : Bool) (o : CmpOutcome) (h : o.writesC1 = true) :
    (env.recordCmp cc o).sw.c1 = o.status.c1 := by
  unfold recordCmp
  simp only [h, ↓reduceIte]; split <;> rfl

/-- `fcomi` and `fucomi` leave `C1` unchanged. -/
theorem recordCmp_c1_keep (env : Env) (cc : Bool) (o : CmpOutcome) (h : o.writesC1 = false) :
    (env.recordCmp cc o).sw.c1 = env.sw.c1 := by
  unfold recordCmp
  simp only [h, Bool.false_eq_true, ↓reduceIte]; split <;> rfl

/-- An environment step whose sticky flags never decrease. -/
def Sticky {α : Type} (g : Env → Option (α × Env)) : Prop :=
  ∀ env r env', g env = some (r, env') → env.sw.flags ≤ env'.sw.flags

theorem run_sticky {α : Type} (op : RoundingMode → α × Status) : Sticky (fun env => env.run op) := by
  intro env r env' h
  simp only [run] at h
  split at h
  · cases h; exact record_flags_le _ _
  · cases h

theorem runCmp_sticky (cc : Bool) (o : CmpOutcome) : Sticky (fun env => env.runCmp cc o) := by
  intro env r env' h
  simp only [runCmp] at h
  split at h
  · cases h; rw [recordCmp_flags]; exact Flags.le_or_left _ _
  · cases h

/-- The `Env → Option Env` step of an operation. -/
def Sticky.step {α : Type} (g : Env → Option (α × Env)) : Env → Option Env := fun env => (g env).map Prod.snd

theorem step_flags_le {α : Type} {g : Env → Option (α × Env)} (hg : Sticky g) {env env' : Env}
    (h : Sticky.step g env = some env') : env.sw.flags ≤ env'.sw.flags := by
  unfold Sticky.step at h
  cases hge : g env with
  | none => rw [hge] at h; cases h
  | some p =>
    rw [hge] at h; cases h
    exact hg env p.1 p.2 hge

/-- **Sticky flags are monotone along a sequence of operations**: if every
step keeps the flags it is given, so does the sequence. -/
theorem runSeq_flags_le {ss : List (Env → Option Env)}
    (hs : ∀ s ∈ ss, ∀ env env', s env = some env' → env.sw.flags ≤ env'.sw.flags)
    {env env' : Env} (h : runSeq ss env = some env') : env.sw.flags ≤ env'.sw.flags := by
  induction ss generalizing env with
  | nil => cases h; exact Flags.le_refl _
  | cons s ss ih =>
    unfold runSeq at h
    cases hse : s env with
    | none => rw [hse] at h; cases h
    | some e1 =>
      rw [hse] at h
      exact Flags.le_trans (hs s (List.mem_cons_self) env e1 hse)
        (ih (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs')) h)

theorem unmaskedAny_of_allMasked {cw : BitVec 16} (h : allMasked (masksOf cw) = true) (fl : Flags) :
    unmaskedAny cw fl = false := by
  unfold allMasked at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  simp [unmaskedAny, h1, h2, h3, h4, h5, h6]

/-- **`fldcw` under an all-masked word** only loads it: nothing can be
pending, and `ES` and `B` are unchanged (the 20c `fldcw`). -/
theorem fldcw_of_allMasked {cw : BitVec 16} (h : allMasked (masksOf cw) = true) (env : Env) :
    env.fldcw cw = { env with cw := cw } := by
  unfold fldcw
  simp only [unmaskedAny_of_allMasked h, Bool.or_false]

theorem fldcw_of_inScope {cw : BitVec 16} (h : X87.inScope cw = true) (env : Env) :
    env.fldcw cw = { env with cw := cw } := by
  unfold X87.inScope at h; simp only [Bool.and_eq_true] at h
  exact fldcw_of_allMasked h.2 env

@[simp] theorem fldcw_cw (env : Env) (cw : BitVec 16) : (env.fldcw cw).cw = cw := rfl

@[simp] theorem fldcw_flags (env : Env) (cw : BitVec 16) : (env.fldcw cw).sw.flags = env.sw.flags := rfl

/-- **`ES` and `B` after `fldcw`**: set exactly when they were set or a
sticky flag is set that the new word unmasks. -/
theorem fldcw_es (env : Env) (cw : BitVec 16) :
    (env.fldcw cw).sw.es = (env.sw.es || unmaskedAny cw env.sw.flags) ∧
      (env.fldcw cw).sw.b = (env.sw.b || unmaskedAny cw env.sw.flags) := ⟨rfl, rfl⟩

/-- The control word is changed only by `fldcw`. -/
theorem run_cw {α : Type} {op : RoundingMode → α × Status} {env : Env} {r : α} {env' : Env}
    (h : env.run op = some (r, env')) : env'.cw = env.cw := by
  unfold run at h
  split at h
  · cases h; rfl
  · cases h

end Env

/-! ## Each operation -/

section
variable {env : Env}

theorem fld32Env_default (h : env.cw = defaultCW) (a : BitVec 32) :
    fld32Env env a = Env.ok (fld32 a) env := by unfold fld32Env; exact Env.run_of_default h _
theorem fld64Env_default (h : env.cw = defaultCW) (a : BitVec 64) :
    fld64Env env a = Env.ok (fld64 a) env := by unfold fld64Env; exact Env.run_of_default h _
theorem fst32Env_default (h : env.cw = defaultCW) (x : F80) :
    fst32Env env x = Env.ok (fst32 .nearestEven x) env :=
  by unfold fst32Env; exact Env.run_of_default h _
theorem fst64Env_default (h : env.cw = defaultCW) (x : F80) :
    fst64Env env x = Env.ok (fst64 .nearestEven x) env :=
  by unfold fst64Env; exact Env.run_of_default h _
theorem fildEnv_default (h : env.cw = defaultCW) (w : Nat) (n : BitVec w) :
    fildEnv env w n = Env.ok (fild w n) env := by unfold fildEnv; exact Env.run_of_default h _
theorem fistEnv_default (h : env.cw = defaultCW) (w : Nat) (x : F80) :
    fistEnv env w x = Env.ok (fist .nearestEven w x) env :=
  by unfold fistEnv; exact Env.run_of_default h _
theorem fisttpEnv_default (h : env.cw = defaultCW) (w : Nat) (x : F80) :
    fisttpEnv env w x = Env.ok (fisttp w x) env := by unfold fisttpEnv; exact Env.run_of_default h _
theorem arithEnv_default (h : env.cw = defaultCW) (op : ArithOp) (dst src : Operand) :
    arithEnv env op dst src =
      Env.ok (arith op .nearestEven dst src) env :=
  by unfold arithEnv; exact Env.run_of_default h _
theorem arithRegEnv_default (h : env.cw = defaultCW) (op : ArithOp) (dst src : F80) :
    arithRegEnv env op dst src =
      Env.ok (arithReg op .nearestEven dst src) env :=
  by unfold arithRegEnv; exact Env.run_of_default h _
theorem arithM32Env_default (h : env.cw = defaultCW) (op : ArithOp) (st0 : F80) (m : BitVec 32) :
    arithM32Env env op st0 m =
      Env.ok (arithM32 op .nearestEven st0 m) env :=
  by unfold arithM32Env; exact Env.run_of_default h _
theorem arithM64Env_default (h : env.cw = defaultCW) (op : ArithOp) (st0 : F80) (m : BitVec 64) :
    arithM64Env env op st0 m =
      Env.ok (arithM64 op .nearestEven st0 m) env :=
  by unfold arithM64Env; exact Env.run_of_default h _
theorem arithIntEnv_default (h : env.cw = defaultCW) (op : ArithOp) (w : Nat) (st0 : F80)
    (n : BitVec w) :
    arithIntEnv env op w st0 n =
      Env.ok (arithInt op .nearestEven w st0 n) env :=
  by unfold arithIntEnv; exact Env.run_of_default h _
theorem fsqrtEnv_default (h : env.cw = defaultCW) (x : F80) :
    fsqrtEnv env x = Env.ok (fsqrt .nearestEven x) env :=
  by unfold fsqrtEnv; exact Env.run_of_default h _
theorem fmaEnv_default (h : env.cw = defaultCW) (x y z : F80) :
    fmaEnv env x y z = Env.ok (fma .nearestEven x y z) env :=
  by unfold fmaEnv; exact Env.run_of_default h _
theorem fcomEnv_default (h : env.cw = defaultCW) (st0 sti : F80) :
    fcomEnv env st0 sti = some (env.recordCmp true (fcom st0 sti)) := by
  unfold fcomEnv; rw [Env.runCmp_of_default h]; rfl
theorem fucomEnv_default (h : env.cw = defaultCW) (st0 sti : F80) :
    fucomEnv env st0 sti = some (env.recordCmp true (fucom st0 sti)) := by
  unfold fucomEnv; rw [Env.runCmp_of_default h]; rfl
theorem ftstEnv_default (h : env.cw = defaultCW) (st0 : F80) :
    ftstEnv env st0 = some (env.recordCmp true (ftst st0)) := by
  unfold ftstEnv; rw [Env.runCmp_of_default h]; rfl
theorem fcomM32Env_default (h : env.cw = defaultCW) (st0 : F80) (m : BitVec 32) :
    fcomM32Env env st0 m = some (env.recordCmp true (fcomM32 st0 m)) := by
  unfold fcomM32Env; rw [Env.runCmp_of_default h]; rfl
theorem fcomM64Env_default (h : env.cw = defaultCW) (st0 : F80) (m : BitVec 64) :
    fcomM64Env env st0 m = some (env.recordCmp true (fcomM64 st0 m)) := by
  unfold fcomM64Env; rw [Env.runCmp_of_default h]; rfl
theorem fcomiEnv_default (h : env.cw = defaultCW) (st0 sti : F80) :
    fcomiEnv env st0 sti = some ((fcomi st0 sti).codes, env.recordCmp false (fcomi st0 sti)) :=
  by unfold fcomiEnv; exact Env.runCmp_of_default h _ _
theorem fucomiEnv_default (h : env.cw = defaultCW) (st0 sti : F80) :
    fucomiEnv env st0 sti = some ((fucomi st0 sti).codes, env.recordCmp false (fucomi st0 sti)) :=
  by unfold fucomiEnv; exact Env.runCmp_of_default h _ _

end

/-! ### Every operation keeps the sticky flags -/

theorem fld32Env_sticky (a : BitVec 32) : Env.Sticky (fld32Env · a) := by unfold fld32Env; exact Env.run_sticky _
theorem fld64Env_sticky (a : BitVec 64) : Env.Sticky (fld64Env · a) := by unfold fld64Env; exact Env.run_sticky _
theorem fst32Env_sticky (x : F80) : Env.Sticky (fst32Env · x) := by unfold fst32Env; exact Env.run_sticky _
theorem fst64Env_sticky (x : F80) : Env.Sticky (fst64Env · x) := by unfold fst64Env; exact Env.run_sticky _
theorem fildEnv_sticky (w : Nat) (n : BitVec w) : Env.Sticky (fildEnv · w n) := by unfold fildEnv; exact Env.run_sticky _
theorem fistEnv_sticky (w : Nat) (x : F80) : Env.Sticky (fistEnv · w x) := by unfold fistEnv; exact Env.run_sticky _
theorem fisttpEnv_sticky (w : Nat) (x : F80) : Env.Sticky (fisttpEnv · w x) := by unfold fisttpEnv; exact Env.run_sticky _
theorem arithEnv_sticky (op : ArithOp) (dst src : Operand) : Env.Sticky (arithEnv · op dst src) :=
  by unfold arithEnv; exact Env.run_sticky _
theorem arithRegEnv_sticky (op : ArithOp) (dst src : F80) : Env.Sticky (arithRegEnv · op dst src) :=
  by unfold arithRegEnv; exact Env.run_sticky _
theorem arithM32Env_sticky (op : ArithOp) (st0 : F80) (m : BitVec 32) :
    Env.Sticky (arithM32Env · op st0 m) := by unfold arithM32Env; exact Env.run_sticky _
theorem arithM64Env_sticky (op : ArithOp) (st0 : F80) (m : BitVec 64) :
    Env.Sticky (arithM64Env · op st0 m) := by unfold arithM64Env; exact Env.run_sticky _
theorem arithIntEnv_sticky (op : ArithOp) (w : Nat) (st0 : F80) (n : BitVec w) :
    Env.Sticky (arithIntEnv · op w st0 n) := by unfold arithIntEnv; exact Env.run_sticky _
theorem fsqrtEnv_sticky (x : F80) : Env.Sticky (fsqrtEnv · x) := by unfold fsqrtEnv; exact Env.run_sticky _
theorem fmaEnv_sticky (x y z : F80) : Env.Sticky (fmaEnv · x y z) := by unfold fmaEnv; exact Env.run_sticky _
theorem fcomiEnv_sticky (st0 sti : F80) : Env.Sticky (fcomiEnv · st0 sti) := by unfold fcomiEnv; exact Env.runCmp_sticky _ _
theorem fucomiEnv_sticky (st0 sti : F80) : Env.Sticky (fucomiEnv · st0 sti) := by unfold fucomiEnv; exact Env.runCmp_sticky _ _

private theorem map_snd_flags_le {g : Env → Option (Option (Bool × Bool × Bool) × Env)} (hg : Env.Sticky g)
    {env env' : Env} (h : (g env).map Prod.snd = some env') : env.sw.flags ≤ env'.sw.flags :=
  Env.step_flags_le hg h

theorem fcomEnv_flags_le {env env' : Env} {st0 sti : F80} (h : fcomEnv env st0 sti = some env') :
    env.sw.flags ≤ env'.sw.flags := map_snd_flags_le (Env.runCmp_sticky _ _) h
theorem fucomEnv_flags_le {env env' : Env} {st0 sti : F80} (h : fucomEnv env st0 sti = some env') :
    env.sw.flags ≤ env'.sw.flags := map_snd_flags_le (Env.runCmp_sticky _ _) h
theorem ftstEnv_flags_le {env env' : Env} {st0 : F80} (h : ftstEnv env st0 = some env') :
    env.sw.flags ≤ env'.sw.flags := map_snd_flags_le (Env.runCmp_sticky _ _) h
theorem fcomM32Env_flags_le {env env' : Env} {st0 : F80} {m : BitVec 32}
    (h : fcomM32Env env st0 m = some env') : env.sw.flags ≤ env'.sw.flags :=
  map_snd_flags_le (Env.runCmp_sticky _ _) h
theorem fcomM64Env_flags_le {env env' : Env} {st0 : F80} {m : BitVec 64}
    (h : fcomM64Env env st0 m = some env') : env.sw.flags ≤ env'.sw.flags :=
  map_snd_flags_le (Env.runCmp_sticky _ _) h

theorem fchsEnv_flags (env : Env) (x : F80) : (fchsEnv env x).2.sw.flags = env.sw.flags := by
  show env.sw.flags ||| {} = env.sw.flags; exact Flags.or_empty _
theorem fabsEnv_flags (env : Env) (x : F80) : (fabsEnv env x).2.sw.flags = env.sw.flags := by
  show env.sw.flags ||| {} = env.sw.flags; exact Flags.or_empty _
theorem Env.writeFxam_flags (env : Env) (r : FxamClass × Bool) :
    (env.writeFxam r).sw.flags = env.sw.flags := rfl

theorem Env.writeFxam_c1 (env : Env) (r : FxamClass × Bool) : (env.writeFxam r).sw.c1 = r.2 := rfl

theorem fxamEnv_eq (env : Env) (x : F80) : fxamEnv env x = env.writeFxam (fxam x) := rfl

theorem fxamEnv_flags (env : Env) (x : F80) : (fxamEnv env x).sw.flags = env.sw.flags := by
  rw [fxamEnv_eq]; exact Env.writeFxam_flags _ _

/-- `C1` after `fxam` is the sign. -/
theorem fxamEnv_c1 (env : Env) (x : F80) : (fxamEnv env x).sw.c1 = x.sign := by
  rw [fxamEnv_eq]; exact Env.writeFxam_c1 _ _

/-- Outside part 20c's scope every rounding operation is unspecified here
(part 20d). -/
theorem fsqrtEnv_not_inScope {env : Env} (h : env.inScope = false) (x : F80) : fsqrtEnv env x = none :=
  Env.run_of_not_inScope h _

end X87
end X86Float
