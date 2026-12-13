/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Spec

@[expose] public section

/-!
# Trapped exceptions and the cumulative flags

The FPCR trap enables (`IOE DZE OFE UFE IXE IDE`) on an implementation that
supports trapping (DDI 0487 §§A1.5.9.8–9; `FPProcessException`,
`FPTrappedException`).  Trapping is optional: an implementation without it
reads every enable bit as 0, so an `Env` with an enable set describes only
implementations that support it.

An instruction first gives its untrapped outcome `(r, fl)` (`AArch64Float.Spec`).
Its *trappable* exceptions are the flags in `fl`, except an underflow raised
by output flushing (`FPRoundBase` sets `UFC` directly when it flushes and
never traps).  If no trappable exception is enabled the outcome is
`ok r fl`: the destination is written and `fl` is added to FPSR.
Otherwise a trapped exception is taken: the destination (and, for
`fcmp`/`fcmpe`, `NZCV`) keeps its old value.  The architecture leaves part
of that outcome to the implementation, so the specification is the set of
permitted outcomes `Outcome.Permitted`:

* the trap reports a set of exceptions (the ESR syndrome) that contains the
  **first enabled exception in pseudocode order** and is contained in `fl`.
  The pseudocode raises exceptions in the order input denormal (unpacking),
  invalid or divide by zero (special cases and NaN processing), underflow or
  overflow (rounding), inexact (rounding), and takes the trap at the first
  enabled one; whether later ones are accumulated and reported is
  IMPLEMENTATION DEFINED;
* FPSR receives some subset of the untrapped exceptions raised (whether the
  ones raised before the trap are written, and how FPSR is restored, is
  IMPLEMENTATION DEFINED).

`TrapImpl` names those choices, and `finish impl` computes the outcome of
one implementation; `finish_permitted` shows it is permitted.
-/

namespace AArch64Float

open IEEEFloat

/-- The outcome of an instruction under an environment with traps. -/
inductive Outcome (α : Type) where
  /-- Completed: the result was written, raising `raised` (added to FPSR). -/
  | ok (result : α) (raised : Flags)
  /-- A trapped exception was taken: the destination is unchanged;
  `reported` are the exceptions the trap reports, `fpsr` the untrapped
  flags written to FPSR. -/
  | trap (reported : Flags) (fpsr : Flags)
deriving DecidableEq, Repr, Inhabited

namespace Outcome

variable {α : Type}

/-- The FPSR cumulative flags after the outcome, from `fpsrIn` before it. -/
def fpsr (fpsrIn : Flags) : Outcome α → Flags
  | ok _ fl => fpsrIn ||| fl
  | trap _ fl => fpsrIn ||| fl

def result? : Outcome α → Option α
  | ok r _ => some r
  | trap _ _ => none

end Outcome

namespace FlagSet

/-- `a` is contained in `b`. -/
def Sub (a b : Flags) : Prop := (a ||| b) = b

instance (a b : Flags) : Decidable (Sub a b) := inferInstanceAs (Decidable (_ = _))

/-- Intersection. -/
def inter (a b : Flags) : Flags :=
  ⟨a.invalid && b.invalid, a.denormal && b.denormal, a.divByZero && b.divByZero,
    a.overflow && b.overflow, a.underflow && b.underflow, a.precision && b.precision⟩

/-- Difference `a \ b`. -/
def diff (a b : Flags) : Flags :=
  ⟨a.invalid && !b.invalid, a.denormal && !b.denormal, a.divByZero && !b.divByZero,
    a.overflow && !b.overflow, a.underflow && !b.underflow, a.precision && !b.precision⟩

/-- The first exception of `fl` in the pseudocode's order: input denormal,
invalid, divide by zero, underflow, overflow, inexact (`none` if empty). -/
def first (fl : Flags) : Option Flags :=
  if fl.denormal then some { denormal := true }
  else if fl.invalid then some { invalid := true }
  else if fl.divByZero then some { divByZero := true }
  else if fl.underflow then some { underflow := true }
  else if fl.overflow then some { overflow := true }
  else if fl.precision then some { precision := true }
  else none

end FlagSet

/-- The trappable exceptions of an untrapped outcome's flags `fl`: all of
them, except an underflow raised by output flushing (`flushed`). -/
def trappable (flushed : Bool) (fl : Flags) : Flags :=
  bif flushed then { fl with underflow := false } else fl

/-- The enabled trappable exceptions. -/
def enabled (env : Env) (flushed : Bool) (fl : Flags) : Flags :=
  FlagSet.inter (trappable flushed fl) env.traps

/-- **The permitted outcomes** of an instruction whose untrapped outcome is
`r`, under `env`; `flushed` says whether output flushing applies to the
destination format (so that a `UFC` comes from flushing). -/
def Outcome.Permitted {α : Type} (env : Env) (flushed : Bool) (r : α × Flags) : Outcome α → Prop
  | .ok x fl => FlagSet.first (enabled env flushed r.2) = none ∧ x = r.1 ∧ fl = r.2
  | .trap rep fpsr =>
    ∃ e, FlagSet.first (enabled env flushed r.2) = some e ∧ FlagSet.Sub e rep ∧ FlagSet.Sub rep r.2 ∧
      FlagSet.Sub fpsr (FlagSet.diff r.2 env.traps)

/-- An implementation's choices for trapped exceptions. -/
structure TrapImpl where
  /-- Report every enabled exception raised (`true`), or only the first. -/
  reportAll : Bool := false
  /-- Write the untrapped exceptions raised to FPSR (`true`), or none. -/
  writeUntrapped : Bool := true
deriving DecidableEq, Repr, Inhabited

/-- The outcome under implementation `impl`. -/
def finish {α : Type} (impl : TrapImpl) (env : Env) (flushed : Bool) (r : α × Flags) : Outcome α :=
  match FlagSet.first (enabled env flushed r.2) with
  | none => .ok r.1 r.2
  | some e =>
    .trap (bif impl.reportAll then enabled env flushed r.2 else e)
      (bif impl.writeUntrapped then FlagSet.diff r.2 env.traps else {})

namespace EnvOps

variable (impl : TrapImpl) (f : Format) (env : Env)

/-- Does output flushing apply to results of format `f`? -/
def flushes (P : Policy) (f : Format) : Bool := (P.flushOutput f).isSome

def fadd (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fadd f env a b)
def fsub (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fsub f env a b)
def fmul (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fmul f env a b)
def fdiv (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fdiv f env a b)
def fsqrt (a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fsqrt f env a)
def fnmul (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fnmul f env a b)
def fmadd (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fmadd f env n m a)
def fmsub (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fmsub f env n m a)
def fnmadd (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fnmadd f env n m a)
def fnmsub (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fnmsub f env n m a)
def fmin (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fmin f env a b)
def fmax (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fmax f env a b)
def fminnm (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fminnm f env a b)
def fmaxnm (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Spec.fmaxnm f env a b)
/-- `fneg` and `fabs` raise nothing and never trap. -/
def fneg (a : Bits f) : Outcome (Bits f) := .ok (Spec.fneg f a) {}
def fabs (a : Bits f) : Outcome (Bits f) := .ok (Spec.fabs f a) {}
/-- `fcmp`/`fcmpe`: the result is `NZCV`. -/
def fcmp (a b : Bits f) : Outcome (BitVec 4) := finish impl env false (Spec.fcmp f env a b)
def fcmpe (a b : Bits f) : Outcome (BitVec 4) := finish impl env false (Spec.fcmpe f env a b)
def fcvt (src dst : Format) (a : Bits src) : Outcome (Bits dst) :=
  finish impl env (flushes (fcvtPolicy env) dst) (Spec.fcvt env src dst a)
def bfcvt (a : Bits Format.binary32) : Outcome (Bits Format.bfloat16) :=
  finish impl env (flushes (aarch64Policy env) Format.bfloat16) (Spec.bfcvt env a)
def scvtf {w : Nat} (x : BitVec w) : Outcome (Bits f) := finish impl env false (Spec.scvtf f env x)
def ucvtf {w : Nat} (x : BitVec w) : Outcome (Bits f) := finish impl env false (Spec.ucvtf f env x)
def toFixed (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) : Outcome (BitVec w) :=
  finish impl env false (Spec.toFixed f env rm signed w a)

end EnvOps

end AArch64Float
