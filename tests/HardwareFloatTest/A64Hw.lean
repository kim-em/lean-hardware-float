/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.Hex
import HardwareFloatTest.Model

/-!
# Interface to the A64 hardware driver (`tests/hw/a64`)

The driver `a64float-hw` (built to `tests/.lake/hw/a64float-hw` by
`make -C tests/hw/a64`) runs one A64 instruction per command line,
`<op> <fpcr> <a> <b> <c> <fpsr_in>`, and replies `R <result> <fpsr>`, a
trap `F <reg> <dest> <fpsr> <cause>`, `U <reason> <op>` (this machine
cannot run it) or `E <reason> …` (rejected); `tests/hw/a64/README.md`
documents the protocol.  This module has the command and reply types, the
table of the driver's 162 ops, and the comparison of a model's expectation
with a reply.
-/
namespace HardwareFloatTest.A64

/-! ## Operand and result kinds -/

/-- The kind of an operand or result on the driver interface: an `H`, `S`
or `D` register, bfloat16 in an `H` register, a `W` or `X` register, or
`NZCV`. -/
inductive AKind where
  | h | s | d | bf | w | x | nzcv
deriving DecidableEq, Repr, Inhabited

def AKind.width : AKind → Nat
  | .h | .bf => 16 | .s | .w => 32 | .d | .x => 64 | .nzcv => 4

/-- The raw encoding layout of a floating-point kind. -/
def AKind.raw? : AKind → Option RawFmt
  | .h => some ⟨5, 11⟩ | .s => some ⟨8, 24⟩ | .d => some ⟨11, 53⟩ | .bf => some ⟨8, 8⟩
  | _ => none

def AKind.ofChar? : Char → Option AKind
  | 'h' => some .h | 's' => some .s | 'd' => some .d | 'w' => some .w | 'x' => some .x
  | _ => none

/-- An op of the driver. -/
structure AOp where
  /-- The driver's op name, e.g. `fadd_s`. -/
  name : String
  /-- The mnemonic, e.g. `fadd`, `fcvt`, `fcvtzs`, `bfcvt`. -/
  mn : String
  /-- Meaningful source operands (`a`, `b`, `c`). -/
  arity : Nat
  src : AKind
  dst : AKind
deriving Repr, Inhabited

def binMns : List String :=
  ["fadd", "fsub", "fmul", "fdiv", "fnmul", "fmin", "fmax", "fminnm", "fmaxnm"]
def unMns : List String := ["fsqrt", "fneg", "fabs"]
def frintMns : List String :=
  ["frintn", "frinta", "frintp", "frintm", "frintz", "frinti", "frintx"]
def frintNMns : List String := ["frint32z", "frint32x", "frint64z", "frint64x"]
def fusedMns : List String := ["fmadd", "fmsub", "fnmadd", "fnmsub"]
def cmpMns : List String := ["fcmp", "fcmpe"]
def toIntMns : List String :=
  ["fcvtzs", "fcvtzu", "fcvtns", "fcvtnu", "fcvtas", "fcvtau", "fcvtms", "fcvtmu",
   "fcvtps", "fcvtpu"]

/-- The 162 ops of `tests/hw/a64/README.md` (*Op names*). -/
def opTable : List AOp :=
  let fs : List (String × AKind) := [("h", .h), ("s", .s), ("d", .d)]
  let is : List (String × AKind) := [("w", .w), ("x", .x)]
  (binMns.flatMap fun mn => fs.map fun (p, k) => ⟨s!"{mn}_{p}", mn, 2, k, k⟩) ++
  (unMns.flatMap fun mn => fs.map fun (p, k) => ⟨s!"{mn}_{p}", mn, 1, k, k⟩) ++
  (fusedMns.flatMap fun mn => fs.map fun (p, k) => ⟨s!"{mn}_{p}", mn, 3, k, k⟩) ++
  (cmpMns.flatMap fun mn => fs.map fun (p, k) => ⟨s!"{mn}_{p}", mn, 2, k, .nzcv⟩) ++
  (fs.flatMap fun (p, k) => (fs.filter (·.1 != p)).map fun (q, l) =>
    ⟨s!"fcvt_{p}2{q}", "fcvt", 1, k, l⟩) ++
  (["scvtf", "ucvtf"].flatMap fun mn => is.flatMap fun (r, i) => fs.map fun (p, k) =>
    ⟨s!"{mn}_{r}2{p}", mn, 1, i, k⟩) ++
  (toIntMns.flatMap fun mn => fs.flatMap fun (p, k) => is.map fun (r, i) =>
    ⟨s!"{mn}_{p}2{r}", mn, 1, k, i⟩) ++
  [⟨"bfcvt", "bfcvt", 1, .s, .bf⟩] ++
  (frintMns.flatMap fun mn => fs.map fun (p, k) => ⟨s!"{mn}_{p}", mn, 1, k, k⟩) ++
  (frintNMns.flatMap fun mn => (fs.filter (·.1 != "h")).map fun (p, k) =>
    ⟨s!"{mn}_{p}", mn, 1, k, k⟩)

def findOp? (name : String) : Option AOp := opTable.find? (·.name == name)

/-! ## Commands and replies -/

/-- One driver command.  The destination preload is the driver's default
(`A5A5A5A5A5A5A5A5`). -/
structure Cmd where
  op : String
  fpcr : Nat
  a : Nat
  b : Nat
  c : Nat
  fpsrIn : Nat := 0
deriving Repr, Inhabited, BEq

def Cmd.render (c : Cmd) : String :=
  s!"{c.op} {toHex c.fpcr} {toHex c.a} {toHex c.b} {toHex c.c} {toHex c.fpsrIn}"

/-- One driver reply. -/
inductive Out where
  /-- `R <result> <fpsr>` -/
  | ok (result : Nat) (fpsr : Nat)
  /-- `F <reg> <dest> <fpsr> <cause>` -/
  | trap (reg : String) (dest : Nat) (fpsr : Nat) (cause : String)
  /-- `U <reason> <op>`: this machine cannot run the command (not covered). -/
  | unsupported (reason : String)
  /-- `E …` or a malformed line: an infrastructure error, never a mismatch. -/
  | err (line : String)
deriving Repr, Inhabited, BEq

def Out.toString : Out → String
  | .ok r s => s!"R {toHex r} {toHex s}"
  | .trap g d s c => s!"F {g} {toHex d} {toHex s} {c}"
  | .unsupported r => s!"U {r}"
  | .err l => s!"error {l}"

instance : ToString Out := ⟨Out.toString⟩

def parseOut (line : String) : Out :=
  match line.trimAscii.toString.splitOn " " with
  | ["R", r, s] => match ofHex? r, ofHex? s with
    | some r, some s => .ok r s
    | _, _ => .err line
  | ["F", g, d, s, c] => match ofHex? d, ofHex? s with
    | some d, some s => if ["v0", "x0", "nzcv"].contains g then .trap g d s c else .err line
    | _, _ => .err line
  | ["U", r, _] => .unsupported r
  | _ => .err line

def defaultDriver : System.FilePath := "tests/.lake/hw/a64float-hw"

/-- Run a batch of commands through the driver (one process per batch). -/
def runBatch (driver : System.FilePath) (cmds : Array Cmd) : IO (Array Out) := do
  let input := String.intercalate "\n" (cmds.toList.map Cmd.render) ++ "\n"
  let out ← IO.Process.output { cmd := driver.toString } (some input)
  if out.exitCode != 0 then
    throw <| IO.userError s!"driver exited with {out.exitCode}: {out.stderr}"
  let lines := (out.stdout.splitOn "\n").filter (· ≠ "")
  if lines.length != cmds.size then
    throw <| IO.userError s!"driver returned {lines.length} lines for {cmds.size} commands"
  return (lines.map parseOut).toArray

/-- Run one query and return its single reply line, which must start with `tag`. -/
def query (driver : System.FilePath) (cmd tag : String) : IO String := do
  let out ← IO.Process.output { cmd := driver.toString } (some (cmd ++ "\n"))
  if out.exitCode != 0 then
    throw <| IO.userError s!"driver exited with {out.exitCode} on `{cmd}`: {out.stderr}"
  let line := out.stdout.trimAscii.toString
  if !line.startsWith (tag ++ " ") then
    throw <| IO.userError s!"unexpected driver reply to `{cmd}`: {line}"
  return line

def cpuInfo (driver : System.FilePath) : IO String := query driver "cpu" "C"
def supportedOps (driver : System.FilePath) : IO (List String) := do
  return ((← query driver "ops" "O").splitOn " ").drop 1
def trapMask (driver : System.FilePath) : IO Nat := do
  let l ← query driver "traps" "T"
  match l.splitOn " " with
  | [_, m] => match ofHex? m with
    | some m => return m
    | none => throw <| IO.userError s!"bad traps reply {l}"
  | _ => throw <| IO.userError s!"bad traps reply {l}"

/-! ## Expectations -/

/-- What a model predicts for a command; `none` fields are not compared
(the model's oracle contract, `tests/ORACLES.md`). -/
structure Expect where
  /-- The whole 64-bit destination (an `H`/`S` result zero-extended, a `W`
  result zero-extended, `NZCV` as 4 bits); for a trap, unused (the
  destination must keep its preload). -/
  result : Option Nat
  /-- The whole FPSR after the instruction (`fpsr_in` plus the flags raised;
  for a trap, the FPSR of the model's `TrapImpl`, compared between models
  only: on hardware a trap's FPSR is checked against `TrapPermit`). -/
  fpsr : Option Nat
  /-- A trapped exception is expected. -/
  trap : Bool := false
  /-- For a trap: the exceptions reported (FPSR bit layout), of the model's
  `TrapImpl` (compared between models only). -/
  reported : Option Nat := none
  /-- For a trap: the exact `si_code` of the hardware reply (`inv`, `div`,
  ...), for a known answer. -/
  cause : Option String := none
deriving Repr, Inhabited, BEq

def Expect.toString (e : Expect) : String :=
  let r := match e.result with | some r => toHex r | none => "*"
  let s := match e.fpsr with | some s => toHex s | none => "*"
  let rep := match e.reported with | some r => toHex r | none => "*"
  let c := e.cause.getD "*"
  if e.trap then s!"trap reported={rep} fpsr={s} cause={c}" else s!"R {r} {s}"

instance : ToString Expect := ⟨Expect.toString⟩

/-- The preload of a trapped destination: the driver's default `pre`
(`A5A5A5A5A5A5A5A5`), or `pre & F` for `NZCV`. -/
def preload (k : AKind) : Nat := if k == .nzcv then 0x5 else 0xA5A5A5A5A5A5A5A5

/-- The destination register named in a trap reply. -/
def AKind.destReg : AKind → String
  | .w | .x => "x0" | .nzcv => "nzcv" | _ => "v0"

/-- The states a trap may leave (`AArch64Float.Outcome.Permitted`), from
the specification: `enabled`, the enabled trappable exceptions raised, and
`raised`, every flag the untrapped outcome raises (FPSR bit layout). -/
structure TrapPermit where
  enabled : Nat
  raised : Nat
deriving Repr, Inhabited, BEq

/-- The FPSR cumulative flags. -/
def fpsrFlagMask : Nat := 0x9F

/-- The exception a Linux `si_code` names (FPSR bit layout): `inv`, `div`,
`ovf`, `und`, `res` name IOF, DZF, OFF, UFF, IXF; `unk` (and `other`) name
none (0). -/
def causeBits : String → Nat
  | "inv" => 0x01 | "div" => 0x02 | "ovf" => 0x04 | "und" => 0x08 | "res" => 0x10
  | _ => 0

/-- The first exception of an FPSR-layout set in the pseudocode's priority
order (`AArch64Float.FlagSet.first`: IDC, IOC, DZC, UFC, OFC, IXC); 0 if
empty. -/
def specFirst (e : Nat) : Nat :=
  ([0x80, 0x01, 0x02, 0x08, 0x04, 0x10].find? (e &&& · != 0)).getD 0

/-- The rank of a syndrome bit in the order in which the kernel names one
of several (`IOF`, `DZF`, `OFF`, `UFF`, `IXF`; IDF has no code). -/
def causeRank (b : Nat) : Nat :=
  match b with
  | 0x01 => 0 | 0x02 => 1 | 0x04 => 2 | 0x08 => 3 | 0x10 => 4 | _ => 5

/-- The `si_code` of a trap whose syndrome (`ESR_ELx.ISS`, `TFV = 1`) holds
the exceptions `rep` (FPSR bit layout): the first of IOF, DZF, OFF, UFF,
IXF in `rep`, or `unk` when only IDF is set. -/
def causeOfSyndrome (rep : Nat) : String :=
  if rep &&& 0x01 != 0 then "inv" else if rep &&& 0x02 != 0 then "div"
  else if rep &&& 0x04 != 0 then "ovf" else if rep &&& 0x08 != 0 then "und"
  else if rep &&& 0x10 != 0 then "res" else "unk"

/-- Is the reported cause permitted?  The syndrome `rep` of a permitted trap
holds the first enabled exception `f` and only enabled exceptions
(`Outcome.Permitted`).  A scalar instruction's trap has a valid syndrome
(`AArch64.FPTrappedException`: `TFV = 1` unless `is_ase`, and then
`ISS<7,4:0>` are the accumulated exceptions), and the signal names one of
its exceptions (`causeOfSyndrome`), or none (`unk`) when it holds only
IDF.  So a named exception `b` is permitted iff it is enabled and the
syndrome `{f, b}` names it: `b = f`, or `f` is IDF (which has no code), or
`b` ranks above `f` in `causeOfSyndrome`'s order; and `unk` (or `other`)
iff the syndrome `{f}` is IDF alone, that is `f` is IDF. -/
def TrapPermit.causeOk (p : TrapPermit) (cause : String) : Bool :=
  let b := causeBits cause
  let f := specFirst p.enabled
  if b == 0 then (cause == "unk" || cause == "other") && f == 0x80
  else b &&& p.enabled != 0 && (b == f || f == 0x80 || causeRank b < causeRank f)

/-- Is the trap state `(fpsr, cause)` permitted for a command starting from
`fpsrIn`?  The reported exception must be permitted (`causeOk`); FPSR keeps
its other bits and `fpsrIn`'s flags and gains only flags the operation
raises (DDI 0487 §A1.5.9.9; `Outcome.Permitted`). -/
def TrapPermit.allows (p : TrapPermit) (fpsrIn fpsr : Nat) (cause : String) : Bool :=
  let fi := fpsrIn &&& fpsrFlagMask
  let fs := fpsr &&& fpsrFlagMask
  fpsr - fs == fpsrIn - fi && fs &&& fi == fi && fs ||| fi ||| p.raised == fi ||| p.raised &&
    p.enabled != 0 && p.causeOk cause

/-- Does the reply agree with the expectation?  `U`/`E` replies are
handled by the harness before any comparison.  A trap must name the right
register, leave its preload, report the expected cause (a known answer)
and leave a state that `permit` allows (`none`: the specification does
not trap, so no trap state is permitted). -/
def agrees (op : AOp) (e : Expect) (o : Out) (fpsrIn : Nat) (permit : Option TrapPermit) : Bool :=
  match o with
  | .ok r s => !e.trap && e.result.all (· == r) && e.fpsr.all (· == s)
  | .trap g d s cause =>
    e.trap && g == op.dst.destReg && d == preload op.dst && e.cause.all (· == cause) &&
      permit.any (·.allows fpsrIn s cause)
  | _ => false

end HardwareFloatTest.A64
