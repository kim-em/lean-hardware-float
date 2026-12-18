/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.A64HwDiff
import HardwareFloatTest.A64EnvCheck

open IEEEFloat

/-!
# The A64 reference implementation and the compiled API against the specification (block `a64-ref`)

For every op of the A64 driver, three models of the same command must give
the same destination and FPSR (or the same trap): the specification
(`AArch64Float.EnvOps`, model `spec`), the reference implementation
(`AArch64Float.Ref.EnvOps`, model `ref`) and the compiled public API
(`AArch64Float.F16/F32/F64`, through the `@[csimp]` hooks of
`AArch64Float/Fast/Csimp.lean`, model `api`).  `Ref.*_eq_spec` and the hooks are
proved; this block checks the compiled code, including the hook wiring,
without hardware.  Inputs: the hardware corpus (`corpusCmdsA`: every
operand pair, the NaN triples, the constructed rounding-boundary cases)
under FPCR = 0 and each of the directed rounding modes, and seeded random
commands under random FPCR settings from `envTable` (trap enables
included, so trap outcomes are compared too) with random starting FPSR.

Trap outcomes are compared in full: the exceptions reported and the FPSR
(of the default `TrapImpl`).  The same block checks the operand-swapped
known answers of the hardware `kat` model (`twins`) against the
specification, the hardware trap comparator (`agrees` with
`trapPermit`, `Outcome.Permitted`) on synthetic trap replies, and the
environment, outcome and API checks of `HardwareFloatTest.A64EnvCheck`.  A fault
variant (`--fault`) is applied to the `ref` and `api` sides only, and
counts as detected only if both comparisons detect it.
-/
namespace HardwareFloatTest.A64

open HardwareFloatTest

def refCheckRandom : Nat := 1500

/-- The hardware trap comparator (`agrees` with `trapPermit`) on synthetic
trap replies, since no available machine takes floating-point traps:
`(what, op, command, reply, expected verdict)`. -/
def trapReplyCases : List (String × String × Cmd × Out × Bool) :=
  let dz : Cmd := ⟨"fdiv_s", 0x200, 0x3f800000, 0, 0, 0x10⟩
  let ofx : Cmd := ⟨"fmul_s", 0x400, 0x7f000000, 0x7f000000, 0, 0⟩
  let pre := 0xA5A5A5A5A5A5A5A5
  -- overflow and inexact (OFE, IXE); underflow and inexact (UFE, IXE);
  -- an input denormal (FZ) and a signalling NaN (IDE, IOE)
  let ofix : Cmd := ⟨"fmul_s", 0x1400, 0x7f000000, 0x7f000000, 0, 0⟩
  let ufix : Cmd := ⟨"fmul_s", 0x1800, 0x00800001, 0x3f000000, 0, 0⟩
  let idio : Cmd := ⟨"fadd_s", 0x1008100, 0x00000001, 0x7f800001, 0, 0⟩
  [("DZE: FPSR restored", "fdiv_s", dz, .trap "v0" pre 0x10 "div", true),
   ("DZE: DZC left set", "fdiv_s", dz, .trap "v0" pre 0x12 "div", true),
   ("DZE: FPSR loses fpsr_in's IXC", "fdiv_s", dz, .trap "v0" pre 0 "div", false),
   ("DZE: FPSR gains IOC, not raised", "fdiv_s", dz, .trap "v0" pre 0x11 "div", false),
   ("DZE: reported invalid, not enabled", "fdiv_s", dz, .trap "v0" pre 0x10 "inv", false),
   ("DZE: destination written", "fdiv_s", dz, .trap "v0" 0x7f800000 0x10 "div", false),
   ("DZE: wrong register", "fdiv_s", dz, .trap "x0" pre 0x10 "div", false),
   ("OFE: overflow reported, IXC written untrapped", "fmul_s", ofx, .trap "v0" pre 0x10 "ovf", true),
   ("OFE: inexact (not enabled) reported", "fmul_s", ofx, .trap "v0" pre 0x10 "res", false),
   ("OFE: no trap taken", "fmul_s", ofx, .ok 0x7f800000 0x14, false),
   -- the signal's cause: one exception of a syndrome that holds the first
   -- enabled exception (pseudocode order) and only enabled ones
   ("OFE+IXE: overflow named", "fmul_s", ofix, .trap "v0" pre 0 "ovf", true),
   ("OFE+IXE: inexact named although overflow is first", "fmul_s", ofix, .trap "v0" pre 0 "res", false),
   ("OFE+IXE: no exception named (a scalar trap has TFV = 1)", "fmul_s", ofix, .trap "v0" pre 0 "unk", false),
   ("UFE+IXE: underflow named", "fmul_s", ufix, .trap "v0" pre 0 "und", true),
   ("UFE+IXE: inexact named although underflow is first", "fmul_s", ufix, .trap "v0" pre 0 "res", false),
   ("IDE+IOE: input denormal first, invalid named", "fadd_s", idio, .trap "v0" pre 0 "inv", true),
   ("IDE+IOE: input denormal first, no code", "fadd_s", idio, .trap "v0" pre 0 "unk", true),
   ("IDE+IOE: divide by zero (not enabled) named", "fadd_s", idio, .trap "v0" pre 0 "div", false)]

/-- Trap replies generated from the specification: for random commands
under random FPCR settings with trap enables, every `TrapImpl`'s trap
outcome, as the driver would reply it (the destination's preload, the FPSR
of that implementation, the cause the syndrome names, `causeOfSyndrome`,
and `unk` when the first exception is IDF), must be accepted by the
comparator, and the same reply with the destination written, a flag added
that the operation does not raise, a cause that is not enabled, or `unk`
when the first exception is not IDF, must be rejected.  Returns (checked, failures). -/
def checkTrapReplies (n : Nat) (quiet : Bool) : IO (Nat × Nat) := do
  let mut g := Rng.ofSeed 14
  let mut checked := 0
  let mut bad := 0
  let mut traps := 0
  let ops := opTable
  let impls : List AArch64Float.TrapImpl := Id.run do
    let mut l := []
    for a in [false, true] do
      for b in [false, true] do
        for c in [false, true] do
          l := { reportAll := a, writeUntrapped := b, restoreFPSR := c } :: l
    return l
  let causes := ["inv", "div", "ovf", "und", "res"]
  for _ in [0:n] do
    let (i, g1) := g.below ops.length
    let op := ops[i]!
    let ((a, b, c), g2) := randOperandsA op g1
    let (ctl, g3) := g2.next
    let (s, g4) := randFpsr g3
    g := g4
    let t := ctl.toNat
    -- RMode, FZ16, FZ, DN, AHP from random bits, and a nonempty set of trap enables
    let en := (t &&& 0x9F00) ||| (if t &&& 0x9F00 == 0 then 0x100 else 0)
    let fpcr := (t &&& 0x7C80000) ||| en
    let cmd : Cmd := ⟨op.name, fpcr, a, b, c, s⟩
    let some e := specModel op cmd | bad := bad + 1; IO.println s!"FAIL trap replies: no model for {cmd.render}"
    if !e.trap then continue
    traps := traps + 1
    let permit := trapPermit op cmd
    for impl in impls do
      let some (.trap rep fs) := model op.name fpcr a b c s impl
        | bad := bad + 1; IO.println s!"FAIL trap replies: {cmd.render} traps under one TrapImpl only"
      let r := (AArch64Float.fpsrOfFlags rep).toNat
      let reg := op.dst.destReg
      let pre := preload op.dst
      let ok (o : Out) := agrees op e o s permit
      -- `unk` only when the syndrome can be IDF alone (IDF first)
      let idfFirst := specFirst ((permit.map (·.enabled)).getD 0) == 0x80
      let good := [.trap reg pre fs (causeOfSyndrome r)] ++
        (if idfFirst then [.trap reg pre fs "unk"] else [])
      for o in good do
        checked := checked + 1
        if !ok o then
          bad := bad + 1
          IO.println s!"FAIL trap replies: {cmd.render} reply {o} (rep {toHex r}) rejected"
      let raisedAll := (permit.map (·.raised)).getD 0
      let enabled := (permit.map (·.enabled)).getD 0
      let extra := [0x01, 0x02, 0x04, 0x08, 0x10, 0x80].filter fun f => (raisedAll ||| s) &&& f == 0
      let wrongCause := causes.filter fun cs => causeBits cs &&& enabled == 0
      let badReplies : List Out :=
        [.trap reg (pre ^^^ 1) fs (causeOfSyndrome r)] ++
        (extra.take 1).map (fun f => .trap reg pre (fs ||| f) (causeOfSyndrome r)) ++
        (wrongCause.take 1).map (fun cs => .trap reg pre fs cs) ++
        (if idfFirst then [] else [.trap reg pre fs "unk"])
      for o in badReplies do
        checked := checked + 1
        if ok o then
          bad := bad + 1
          IO.println s!"FAIL trap replies: {cmd.render} reply {o} (rep {toHex r}) accepted"
  if !quiet || bad != 0 then
    IO.println s!"  A64 trap replies from the specification: {traps} trapping commands, \
      {checked} replies checked, {bad} failures"
  return (checked, bad)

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
  -- the comparator on trap replies generated from the specification
  -- (never faulted: it checks the harness, not the implementation)
  let (c2, b2) ← checkTrapReplies 3000 quiet
  -- the environment, outcomes and the API outside the op table
  -- (`HardwareFloatTest.A64.EnvCheck`, never faulted)
  let (c3, b3) ← EnvCheck.check quiet
  return (checked + c2 + c3, bad + b2 + b3)

end HardwareFloatTest.A64
