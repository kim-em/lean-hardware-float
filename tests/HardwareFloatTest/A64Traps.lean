/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float

open IEEEFloat

/-!
# The permitted trap outcomes (block `a64-traps`)

Positive and negative cases of `AArch64Float.Outcome.Permitted` (DDI 0487
§A1.5.9.9), each worked out by hand:

* the syndrome reports only enabled trappable exceptions: an overflow
  trapped under `OFE` alone may not report the untrapped inexact, and the
  `UFC` of an output flush under `FZ` with `UFE` is never trapped or
  reported;
* FPSR need not be restored: a trapped divide by zero may leave `DZC` set
  (and `TrapImpl.restoreFPSR := false` gives that outcome), but FPSR may
  not gain a flag that was not raised;
* the untrapped flags written to FPSR exclude only the enabled trappable
  exceptions: under `FZ`, `IDE` and `UFE`, an `fmadd` with a flushed addend
  and a flushed result traps on input denormal and still writes the
  flush's `UFC`.
-/

namespace HardwareFloatTest.A64

open IEEEFloat AArch64Float

def b32 : Format := Format.binary32

/-- `(name, computed, expected)`. -/
def trapCases : List (String × Bool × Bool) :=
  let ovf := Spec.fmul b32 { ofe := true } 0x7f000000#32 0x40000000#32
  let ovfEnv : Env := { ofe := true }
  let ovfIx : Env := { ofe := true, ixe := true }
  let flushEnv : Env := { fz := true, ufe := true }
  let fl := Spec.fmul b32 flushEnv 0x0d800001#32 0x30800000#32
  let dz := Spec.fdiv b32 { dze := true } 0x3f800000#32 0#32
  let dzEnv : Env := { dze := true }
  let fzEnv : Env := { fz := true, ide := true, ufe := true }
  let fz := Spec.fmadd b32 fzEnv 0x00800000#32 0x3f000000#32 0x00000001#32
  let p {α : Type} [DecidableEq α] (env : Env) (flushed : Bool) (r : α × Flags) (o : Outcome α) : Bool :=
    decide (o.Permitted env flushed r)
  [("overflow under OFE: the flags are OFC IXC", ovf.2 == { overflow := true, precision := true }, true),
   ("overflow under OFE: trap reporting overflow", p ovfEnv false ovf (.trap { overflow := true } {}), true),
   ("overflow under OFE: trap may not report the untrapped inexact",
     p ovfEnv false ovf (.trap { overflow := true, precision := true } {}), false),
   ("overflow under OFE: trap must report the overflow", p ovfEnv false ovf (.trap {} {}), false),
   ("overflow under OFE: completing is not permitted", p ovfEnv false ovf (.ok ovf.1 ovf.2), false),
   ("overflow under OFE and IXE: trap reporting both",
     p ovfIx false ovf (.trap { overflow := true, precision := true } {}), true),
   ("overflow under OFE and IXE: trap reporting inexact only (not the first)",
     p ovfIx false ovf (.trap { precision := true } {}), false),
   ("FZ with UFE: the flush raises UFC only", fl == (0#32, { underflow := true }), true),
   ("FZ with UFE: the flush completes", p flushEnv true fl (.ok fl.1 fl.2), true),
   ("FZ with UFE: no trap reporting the flush underflow",
     p flushEnv true fl (.trap { underflow := true } {}), false),
   ("FZ with UFE: finish completes", finish {} flushEnv true fl == .ok fl.1 fl.2, true),
   ("DZE: trap with FPSR restored", p dzEnv false dz (.trap { divByZero := true } {}), true),
   ("DZE: trap with FPSR not restored (DZC set)",
     p dzEnv false dz (.trap { divByZero := true } { divByZero := true }), true),
   ("DZE: FPSR may not gain a flag that was not raised",
     p dzEnv false dz (.trap { divByZero := true } { invalid := true }), false),
   ("DZE: restoreFPSR := false leaves DZC set",
     finish { restoreFPSR := false } dzEnv false dz == .trap { divByZero := true } { divByZero := true },
     true),
   ("DZE: the default implementation restores FPSR",
     finish {} dzEnv false dz == .trap { divByZero := true } {}, true),
   ("FZ+IDE+UFE fmadd: flushed addend and result raise IDC UFC",
     fz == (0#32, { denormal := true, underflow := true }), true),
   ("FZ+IDE+UFE fmadd: finish traps IDC and writes the untrapped flush UFC",
     finish {} fzEnv true fz == .trap { denormal := true } { underflow := true }, true),
   ("FZ+IDE+UFE fmadd: reportAll reports IDC only",
     finish { reportAll := true } fzEnv true fz == .trap { denormal := true } { underflow := true }, true),
   ("FZ+IDE+UFE fmadd: no trap reporting the flush underflow",
     p fzEnv true fz (.trap { denormal := true, underflow := true } { underflow := true }), false)]

def checkTraps (quiet : Bool := false) : IO (Nat × Nat) := do
  let mut bad := 0
  for (name, got, exp) in trapCases do
    if got != exp then
      bad := bad + 1
      IO.println s!"FAIL trap case {name}: got {got}, expected {exp}"
  if !quiet || bad != 0 then
    IO.println s!"  A64 trap outcomes: {trapCases.length} checked, {bad} failures"
  return (trapCases.length, bad)

end HardwareFloatTest.A64
