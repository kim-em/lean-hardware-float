/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Asm.Feasibility.Float
import X86Asm.Builtin.Convert
import X86Asm.Builtin.MinMax

/-!
# lean-verified-asm's end-to-end floating-point theorems

The end-to-end checks of `X86Asm.Feasibility.Float`, and the builtin
sequences of `X86Asm.Builtin.Convert` (`uint32`/`uint64` to and from
binary32/64) and `X86Asm.Builtin.MinMax` (`fmin`/`fmax`), each against its
specification.

Run by `scripts/consumer-tests.sh` inside a clone of lean-verified-asm whose
`hardwarefloat` is this checkout (`lake env lean`).  Each theorem must exist,
be a theorem, and depend on no axiom beyond `propext`, `Classical.choice`
and `Quot.sound` (so no `sorryAx` and no `Lean.ofReduceBool`).  The
statements are scoped to the default environment: Kraken has no MXCSR
state (lean-verified-asm#8).
-/

open Lean Elab Command

def expected : List Name :=
  [`X86Asm.Feasibility.Float.addsdReg_correct,
   `X86Asm.Feasibility.Float.addsdPool_correct,
   `X86Asm.Feasibility.Float.addssReg_correct,
   `X86Asm.Feasibility.Float.cvttsd2siXmm0Eax_correct,
   `X86Asm.Builtin.u32ToFloat_spec,
   `X86Asm.Builtin.u64ToFloat_spec,
   `X86Asm.Builtin.floatToU32_spec,
   `X86Asm.Builtin.floatToU64_spec,
   `X86Asm.Builtin.minmax_spec]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for n in expected do
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | some _ => throwError "{n} is not a theorem"
    | none => throwError "{n} is missing"
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter (· ∉ allowed)
    unless bad.isEmpty do
      throwError "{n} depends on {bad.toList}"
    logInfo m!"ok {n}: axioms {axs.toList}"

#print axioms X86Asm.Feasibility.Float.addsdReg_correct
#print axioms X86Asm.Feasibility.Float.addsdPool_correct
#print axioms X86Asm.Feasibility.Float.addssReg_correct
#print axioms X86Asm.Feasibility.Float.cvttsd2siXmm0Eax_correct
#print axioms X86Asm.Builtin.u32ToFloat_spec
#print axioms X86Asm.Builtin.u64ToFloat_spec
#print axioms X86Asm.Builtin.floatToU32_spec
#print axioms X86Asm.Builtin.floatToU64_spec
#print axioms X86Asm.Builtin.minmax_spec
