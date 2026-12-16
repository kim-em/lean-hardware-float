/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Env
public import X86Float.X87.PC

open IEEEFloat

@[expose] public section

/-!
# The x87 instructions under the full control word (milestone 20d)

Each instruction of the value-level API under every control word with a
specified precision control (`PC` single, double or extended) and any
exception masks, following the Intel SDM (Vol. 1 §4.9, §8.1.3, §8.4–8.7)
where it is explicit and the two test machines where it is not
(tests/hw/x87/observations/note-3a-pc.txt, note-3b-unmasked.txt,
note-3c-c1.txt; AMD and Intel agree line for line).

* **The outcome** of an instruction is a `Step`: the value written to its
  destination (`none`: not written), the new status word, and whether a
  popping form pops.  `exec…` returns `none` (*not specified*) for the
  reserved `PC = 01`, and for an environment in which an unmasked
  exception is already pending (`Env.pending`): the instruction is a
  waiting one, so the pending fault is delivered before it runs.
* **Deferred faults.**  An unmasked exception that occurs sets its flag,
  `ES` and `B`; the fault is delivered at the next waiting instruction,
  outside the value-level API.
* **Priority** (`resolve`), from the operation's masked result and flags:
  1. invalid with `IM` clear: the destination is not written, only `IE`
     is raised, `C1 = 0`;
  2. divide-by-zero with `ZM` clear: likewise with `ZE`;
  3. denormal operand with `DM` clear: only `DE` is raised and `C1 = 0`;
     the arithmetic and `fsqrt` do not write their destination, `fld
     m32fp`/`m64fp` writes the widened value;
  4. overflow with `OM` clear, or a tiny result (exact or not) with `UM`
     clear: a register destination is written with the exact result
     scaled by `2^∓24576` and rounded at the precision control
     (`rebiasResult`), raising `OE` or `UE`, `PE` if that rounding is
     inexact, the denormal flag of a masked `DE`, and `C1` of that
     rounding; a memory destination (`fst m32fp`/`m64fp`) is not written,
     only `OE` or `UE` is raised and `C1 = 0`;
  5. otherwise the masked result is written with the masked flags and
     `C1`, including an unmasked precision exception.
  The masked flags already follow the masked priority (20c), so a
  higher condition suppresses the lower ones.
* **Popping.**  The popping forms pop exactly when the destination is
  written; the comparisons pop exactly when no unmasked exception occurs.
* **Comparisons** (decision 49) write their codes in every case: an
  invalid comparison writes unordered whether `IM` is set or not.  The
  `fcom` family writes `C3 C2 C0` and clears `C1`; `fcomi`/`fucomi` return
  `ZF PF CF` and leave `C1` unchanged (decision 48).
* **Non-waiting instructions**: `fnstsw`, `fnstcw` and `fnclex` are total.
-/

namespace X86Float
namespace X87

/-! ## Flags and masks -/

/-- Is some flag set? -/
def anyFlag (f : Flags) : Bool :=
  f.invalid || f.denormal || f.divByZero || f.overflow || f.underflow || f.precision

/-- The flags of `fl` whose exception is unmasked in the control word `cw`. -/
def unmaskedOf (cw : BitVec 16) (fl : Flags) : Flags :=
  let m := masksOf cw
  ⟨fl.invalid && !m.invalid, fl.denormal && !m.denormal, fl.divByZero && !m.divByZero,
    fl.overflow && !m.overflow, fl.underflow && !m.underflow, fl.precision && !m.precision⟩

/-- The specified precision control of a control word; `none` for the
reserved `PC = 01`. -/
def precisionOf (cw : BitVec 16) : Option Precision :=
  match pcOf cw with
  | .single => some .single
  | .double => some .double
  | .extended => some .extended
  | .reserved => none

/-! ## Outcomes -/

/-- The outcome of an instruction: the value written to its destination
(`none` when it is not written), the status word after it, and whether a
popping form of it pops. -/
structure Step (α : Type) where
  dest : Option α
  sw : SW
  pops : Bool
deriving DecidableEq, Repr

/-- Raise `raised` with `C1` = `c1`: accumulate the flags, write `C1`, and
set `ES` and `B` when one of them is unmasked. -/
def SW.raise (cw : BitVec 16) (sw : SW) (raised : Flags) (c1 : Bool) : SW :=
  let f := anyFlag (unmaskedOf cw raised)
  { sw with flags := sw.flags ||| raised, c1 := c1, es := sw.es || f, b := sw.b || f }

/-- The outcome of a computing instruction from its masked result `r`:
`deWrites` says whether an unmasked denormal operand still writes (`fld`),
`tiny` whether the exact result is tiny at the result precision, and
`rebias`, for a register destination, its result under an unmasked
overflow (`true`) or underflow (`false`).  See the module documentation. -/
def resolve {α : Type} (cw : BitVec 16) (sw : SW) (r : α × Status) (deWrites tiny : Bool)
    (rebias : Option (Bool → α × Status)) : Step α :=
  let m := masksOf cw
  let fl := r.2.flags
  let out (d : Option α) (raised : Flags) (c1 : Bool) : Step α := ⟨d, sw.raise cw raised c1, d.isSome⟩
  if fl.invalid && !m.invalid then out none { invalid := true } false
  else if fl.divByZero && !m.divByZero then out none { divByZero := true } false
  else if fl.denormal && !m.denormal then
    if deWrites then out (some r.1) { denormal := true } r.2.c1 else out none { denormal := true } false
  else if fl.overflow && !m.overflow then
    match rebias with
    | some g =>
      let r' := g true
      out (some r'.1) ({ denormal := fl.denormal, overflow := true } ||| r'.2.flags) r'.2.c1
    | none => out none { overflow := true } false
  else if tiny && !m.underflow then
    match rebias with
    | some g =>
      let r' := g false
      out (some r'.1) ({ denormal := fl.denormal, underflow := true } ||| r'.2.flags) r'.2.c1
    | none => out none { underflow := true } false
  else out (some r.1) fl r.2.c1

/-- The outcome of a comparison: the masked outcome's codes are written
(`C3 C2 C0` when `cc`, else returned as `ZF PF CF`) and its flags raised;
`C1` is cleared by the `fcom` family and left unchanged by `fcomi` and
`fucomi` (decision 48); the popping forms pop when no unmasked exception
occurs. -/
def resolveCmp (cw : BitVec 16) (sw : SW) (cc : Bool) (o : CmpOutcome) :
    Step (Bool × Bool × Bool) :=
  let raised := o.status.flags
  let sw1 := sw.raise cw raised (if cc then o.status.c1 else sw.c1)
  let sw2 : SW :=
    match cc, o.codes with
    | true, some (c3, c2, c0) => { sw1 with c3 := c3, c2 := c2, c0 := c0 }
    | _, _ => sw1
  ⟨o.codes, sw2, !anyFlag (unmaskedOf cw raised)⟩

namespace Env

/-- Is an unmasked exception pending: `ES` set, or a sticky flag set whose
exception is unmasked?  A waiting instruction then delivers the fault
before it runs. -/
def pending (env : Env) : Bool := env.sw.es || anyFlag (unmaskedOf env.cw env.sw.flags)

/-- The precision control of the environment, when it is specified and no
fault is pending: the domain of `exec…`. -/
def ready? (env : Env) : Option Precision :=
  if env.pending then none else precisionOf env.cw

/-- `fnstsw`: the status word (non-waiting). -/
def fnstsw (env : Env) : BitVec 16 := env.sw.toBits

/-- `fnclex`: clear the six flags, `ES` and `B` (non-waiting).  The SDM
leaves `C0`–`C3` undefined; this specification keeps them. -/
def fnclex (env : Env) : Env :=
  { env with sw := { env.sw with flags := {}, es := false, b := false } }

end Env

/-! ## The instructions -/

section Exec
variable (env : Env)

/-- An instruction with a register destination that precision control does
not affect and that cannot overflow or underflow. -/
def execSimple {α : Type} (r : α × Status) (deWrites : Bool) : Option (Step α) :=
  (env.ready?).map fun _ => resolve env.cw env.sw r deWrites false none

/-- `fld m32fp`: an unmasked denormal operand still loads. -/
def execFld32 (a : BitVec 32) : Option (Step F80) := execSimple env (fld32 a) true
/-- `fld m64fp`. -/
def execFld64 (a : BitVec 64) : Option (Step F80) := execSimple env (fld64 a) true
/-- `fild` (`w` = 16, 32, 64): exact, raises nothing. -/
def execFild (w : Nat) (n : BitVec w) : Option (Step F80) := execSimple env (fild w n) false
/-- `fchs`. -/
def execFchs (x : F80) : Option (Step F80) := execSimple env (fchs x) false
/-- `fabs`. -/
def execFabs (x : F80) : Option (Step F80) := execSimple env (fabs x) false
/-- `fld m80fp`: the 80 bits are copied unchanged, nothing is raised and
`C1` is cleared (milestone 20a's load, which does not round or classify).
No exception can be unmasked into a different outcome. -/
def execFld80 (x : F80) : Option (Step F80) := execSimple env (x, {}) false
/-- `fstp m80fp`: the 80 bits are copied unchanged, nothing is raised,
`C1` is cleared and the stack pops. -/
def execFstp80 (x : F80) : Option (Step F80) := execSimple env (x, {}) false
/-- `fist`/`fistp` (`w` = 16, 32, 64), rounding in `RC`. -/
def execFist (w : Nat) (x : F80) : Option (Step (BitVec w)) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (fist env.mode w x) false false none
/-- `fisttp` (`w` = 16, 32, 64). -/
def execFisttp (w : Nat) (x : F80) : Option (Step (BitVec w)) :=
  (env.ready?).map fun _ => resolve env.cw env.sw (fisttp w x) false false none

/-- Is a store's operand, once read, a nonzero finite value that is tiny at
the format `dst` (tininess after rounding)? -/
def storeTiny (dst : Format) (rm : RoundingMode) (x : F80) : Bool :=
  match x.operand with
  | some (b, _) => (decode b).isFinite && decide ((decode b).rat ≠ 0) && isTiny dst rm (decode b).rat
  | none => false

/-- `fst`/`fstp m32fp`, rounding in `RC`: a memory destination. -/
def execFst32 (x : F80) : Option (Step (BitVec 32)) :=
  (env.ready?).map fun _ =>
    resolve env.cw env.sw (fst32 env.mode x) false (storeTiny Format.binary32 env.mode x) none
/-- `fst`/`fstp m64fp`, rounding in `RC`. -/
def execFst64 (x : F80) : Option (Step (BitVec 64)) :=
  (env.ready?).map fun _ =>
    resolve env.cw env.sw (fst64 env.mode x) false (storeTiny Format.binary64 env.mode x) none

/-- An arithmetic instruction on its destination and source operands,
under the precision control and rounding control. -/
def execArith (op : ArithOp) (dst src : Operand) : Option (Step F80) :=
  (env.ready?).map fun pc =>
    let rm := env.mode
    let q := arithExact op dst src
    let tiny := match q with | some q => pcTiny pc rm q | none => false
    resolve env.cw env.sw (arithPC op pc rm dst src) false tiny (q.map (rebiasResult pc rm))
/-- A register form (`arithReg`). -/
def execArithReg (op : ArithOp) (dst src : F80) : Option (Step F80) :=
  execArith env op (reg dst) (reg src)
/-- `op m32fp`. -/
def execArithM32 (op : ArithOp) (st0 : F80) (m : BitVec 32) : Option (Step F80) :=
  execArith env op (reg st0) (mem32 m)
/-- `op m64fp`. -/
def execArithM64 (op : ArithOp) (st0 : F80) (m : BitVec 64) : Option (Step F80) :=
  execArith env op (reg st0) (mem64 m)
/-- `fiop m16int`, `m32int`. -/
def execArithInt (op : ArithOp) (w : Nat) (st0 : F80) (n : BitVec w) : Option (Step F80) :=
  execArith env op (reg st0) (memInt w n)
/-- `fsqrt`, under the precision control and rounding control (a square
root never overflows or underflows). -/
def execFsqrt (x : F80) : Option (Step F80) :=
  (env.ready?).map fun pc => resolve env.cw env.sw (fsqrtPC pc env.mode x) false false none

/-- The step of `fxam` with result `r`: the class written to `C3 C2 C0`, the
sign to `C1`. -/
def fxamStep (r : FxamClass × Bool) : Step FxamClass := ⟨some r.1, (env.writeFxam r).sw, true⟩

/-- `fxam`: the class in `C3 C2 C0` and the sign in `C1`; raises nothing. -/
def execFxam (x : F80) : Option (Step FxamClass) := (env.ready?).map fun _ => fxamStep env (fxam x)

/-- A comparison (`cc`: the `fcom` family, writing `C3 C2 C0`). -/
def execCmp (cc : Bool) (o : CmpOutcome) : Option (Step (Bool × Bool × Bool)) :=
  (env.ready?).map fun _ => resolveCmp env.cw env.sw cc o

/-- `fcom`/`fcomp`/`fcompp ST(i)`. -/
def execFcom (st0 sti : F80) : Option (Step (Bool × Bool × Bool)) := execCmp env true (fcom st0 sti)
/-- `fcom`/`fcomp m32fp`. -/
def execFcomM32 (st0 : F80) (m : BitVec 32) : Option (Step (Bool × Bool × Bool)) :=
  execCmp env true (fcomM32 st0 m)
/-- `fcom`/`fcomp m64fp`. -/
def execFcomM64 (st0 : F80) (m : BitVec 64) : Option (Step (Bool × Bool × Bool)) :=
  execCmp env true (fcomM64 st0 m)
/-- `fucom`/`fucomp`/`fucompp ST(i)`. -/
def execFucom (st0 sti : F80) : Option (Step (Bool × Bool × Bool)) := execCmp env true (fucom st0 sti)
/-- `ftst`. -/
def execFtst (st0 : F80) : Option (Step (Bool × Bool × Bool)) := execCmp env true (ftst st0)
/-- `fcomi`/`fcomip`: the `ZF PF CF` update. -/
def execFcomi (st0 sti : F80) : Option (Step (Bool × Bool × Bool)) := execCmp env false (fcomi st0 sti)
/-- `fucomi`/`fucomip`: the `ZF PF CF` update. -/
def execFucomi (st0 sti : F80) : Option (Step (Bool × Bool × Bool)) :=
  execCmp env false (fucomi st0 sti)

end Exec

/-- The environment after a step. -/
def Env.after {α : Type} (env : Env) (s : Step α) : Env := { env with sw := s.sw }

end X87
end X86Float
