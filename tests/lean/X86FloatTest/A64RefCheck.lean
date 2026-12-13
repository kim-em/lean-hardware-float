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

Trap outcomes are compared in full: the exceptions reported and the FPSR
(of the default `TrapImpl`).  The same block checks the operand-swapped
known answers of the hardware `kat` model (`twins`) against the
specification, and the hardware trap comparator (`agrees` with
`trapPermit`, `Outcome.Permitted`) on synthetic trap replies.  A fault
variant (`--fault`) is applied to the `ref` and `api` sides only, and
counts as detected only if both comparisons detect it.
-/
namespace X86FloatTest.A64

open X86FloatTest

def refCheckRandom : Nat := 1500

/-- The hardware trap comparator (`agrees` with `trapPermit`) on synthetic
trap replies, since no available machine takes floating-point traps:
`(what, op, command, reply, expected verdict)`. -/
def trapReplyCases : List (String × String × Cmd × Out × Bool) :=
  let dz : Cmd := ⟨"fdiv_s", 0x200, 0x3f800000, 0, 0, 0x10⟩
  let ofx : Cmd := ⟨"fmul_s", 0x400, 0x7f000000, 0x7f000000, 0, 0⟩
  let pre := 0xA5A5A5A5A5A5A5A5
  [("DZE: FPSR restored", "fdiv_s", dz, .trap "v0" pre 0x10 "div", true),
   ("DZE: DZC left set", "fdiv_s", dz, .trap "v0" pre 0x12 "div", true),
   ("DZE: FPSR loses fpsr_in's IXC", "fdiv_s", dz, .trap "v0" pre 0 "div", false),
   ("DZE: FPSR gains IOC, not raised", "fdiv_s", dz, .trap "v0" pre 0x11 "div", false),
   ("DZE: reported invalid, not enabled", "fdiv_s", dz, .trap "v0" pre 0x10 "inv", false),
   ("DZE: destination written", "fdiv_s", dz, .trap "v0" 0x7f800000 0x10 "div", false),
   ("DZE: wrong register", "fdiv_s", dz, .trap "x0" pre 0x10 "div", false),
   ("OFE: overflow reported, IXC written untrapped", "fmul_s", ofx, .trap "v0" pre 0x10 "ovf", true),
   ("OFE: inexact (not enabled) reported", "fmul_s", ofx, .trap "v0" pre 0x10 "res", false),
   ("OFE: no trap taken", "fmul_s", ofx, .ok 0x7f800000 0x14, false)]

def checkRef (fault : FaultKind := .none) (quiet : Bool := false) (maxReport : Nat := 10) :
    IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  -- failures per comparison (`ref`, `api` against `spec`)
  let mut badRef := 0
  let mut badApi := 0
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
          if name == "ref" then badRef := badRef + 1 else badApi := badApi + 1
          if reported < maxReport then
            reported := reported + 1
            IO.println s!"FAIL a64-ref {name} [{c.render}]: spec {sp}, {name} {r}"
  -- Under a fault variant, a detection counts only if each comparison
  -- detects it on its own; the fixed checks below are never faulted.
  bad := if fault == .none || (badRef > 0 && badApi > 0) then badRef + badApi else 0
  if fault != .none && bad == 0 then
    IO.println s!"  a64-ref: fault {fault.name} detected by ref {badRef} times, by api {badApi} \
      times: not detected by both"
  -- the hand-derived operand-swapped known answers of the hardware `kat`
  -- model, against the (unfaulted) specification
  for k in twins do
    checked := checked + 1
    let some op := findOp? k.op | bad := bad + 1
    if specModel op k.cmd != some k.expect then
      bad := bad + 1
      IO.println s!"FAIL a64-ref twin {k.what} [{k.cmd.render}]: expected {k.expect}"
  -- the hardware trap comparator
  for (what, opName, c, o, want) in trapReplyCases do
    checked := checked + 1
    let ok := match findOp? opName, specModel (findOp? opName).get! c with
      | some op, some e =>
        let permit := match o with | .trap .. => trapPermit op c | _ => none
        agrees op e o c.fpsrIn permit == want
      | _, _ => false
    if !ok then
      bad := bad + 1
      IO.println s!"FAIL a64-ref trap comparator: {what} [{c.render}] reply {o}: expected \
        {if want then "accepted" else "rejected"}"
  if !quiet || bad != 0 then
    IO.println s!"  A64 Ref and compiled API against Spec: {checked} checked, {bad} failures \
      (ref {badRef}, api {badApi})"
  return (checked, bad)

end X86FloatTest.A64
