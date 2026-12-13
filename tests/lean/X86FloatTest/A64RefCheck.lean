/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86FloatTest.A64HwDiff

/-!
# The A64 reference implementation and the compiled API against the specification (block `a64-ref`)

For every op of the A64 driver, three models of the same command must give
the same destination and FPSR (or the same trap): the specification
(`AArch64Float.EnvOps`, model `spec`), the reference implementation
(`AArch64Float.Ref.EnvOps`, model `ref`) and the compiled public API
(`AArch64Float.F16/F32/F64`, through the `@[csimp]` hooks of
`AArch64Float/Csimp.lean`, model `api`).  `Ref.*_eq_spec` and the hooks are
proved; this block checks the compiled code, including the hook wiring,
without hardware.  Inputs: the hardware corpus (`corpusCmdsA`: every
operand pair, the NaN triples, the constructed rounding-boundary cases)
under FPCR = 0 and each of the directed rounding modes, and seeded random
commands under random FPCR settings from `envTable` (trap enables
included, so trap outcomes are compared too) with random starting FPSR.

The same block checks the operand-swapped known answers of the hardware
`kat` model (`twins`) against the specification.  A fault variant
(`--fault`) is applied to the reference side (and to the specification on
the twins), which must then disagree.
-/
namespace X86FloatTest.A64

open X86FloatTest

def refCheckRandom : Nat := 1500

def checkRef (fault : FaultKind := .none) (quiet : Bool := false) (maxReport : Nat := 10) :
    IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let mut reported := 0
  let mut g := Rng.ofSeed 12
  for op in opTable do
    let mut cmds : Array Cmd := corpusCmdsA op 0
    for (_, fpcr) in [("rp", 0x400000), ("rm", 0x800000), ("rz", 0xC00000)] do
      if op.arity ≤ 2 then cmds := cmds ++ corpusCmdsA op fpcr
    for _ in [0:refCheckRandom] do
      let ((a, b, c), g1) := randOperandsA op g
      let (s, g2) := randFpsr g1
      let (i, g3) := g2.below envTable.length
      g := g3
      cmds := cmds.push ⟨op.name, (envTable[i]!).2, a, b, c, s⟩
    for c in cmds do
      let sp := specModel op c
      let models := [("ref", faulted fault refModel op c), ("api", faulted fault ApiModel.model op c)]
      for (name, r) in models do
        checked := checked + 1
        if sp.isNone || r != sp then
          bad := bad + 1
          if reported < maxReport then
            reported := reported + 1
            IO.println s!"FAIL a64-ref {name} [{c.render}]: spec {sp}, {name} {r}"
  -- the hand-derived operand-swapped known answers of the hardware `kat` model
  for k in twins do
    checked := checked + 1
    let some op := findOp? k.op | bad := bad + 1
    if faulted fault specModel op k.cmd != some k.expect then
      bad := bad + 1
      IO.println s!"FAIL a64-ref twin {k.what} [{k.cmd.render}]: expected {k.expect}"
  if !quiet || bad != 0 then
    IO.println s!"  A64 Ref and compiled API against Spec: {checked} checked, {bad} failures"
  return (checked, bad)

end X86FloatTest.A64
