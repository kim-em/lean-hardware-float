/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86FloatTest.Hex
import X86FloatTest.Model

/-!
# Interface to the A64 hardware driver (`tests/hw/a64`)

The driver `a64float-hw` (built to `.lake/hw/a64float-hw` by
`make -C tests/hw/a64`) runs one A64 instruction per command line,
`<op> <fpcr> <a> <b> <c> <fpsr_in>`, and replies `R <result> <fpsr>`, a
trap `F <reg> <dest> <fpsr> <cause>`, `U <reason> <op>` (this machine
cannot run it) or `E <reason> …` (rejected); `tests/hw/a64/README.md`
documents the protocol.  This module has the command and reply types, the
table of the driver's 133 ops, and the comparison of a model's expectation
with a reply.
-/
namespace X86FloatTest.A64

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
def fusedMns : List String := ["fmadd", "fmsub", "fnmadd", "fnmsub"]
def cmpMns : List String := ["fcmp", "fcmpe"]
def toIntMns : List String :=
  ["fcvtzs", "fcvtzu", "fcvtns", "fcvtnu", "fcvtas", "fcvtau", "fcvtms", "fcvtmu",
   "fcvtps", "fcvtpu"]

/-- The 133 ops of `tests/hw/a64/README.md` (*Op names*). -/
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
  [⟨"bfcvt", "bfcvt", 1, .s, .bf⟩]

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

def defaultDriver : System.FilePath := ".lake/hw/a64float-hw"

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
  /-- The whole FPSR after the instruction (`fpsr_in` plus the flags raised). -/
  fpsr : Option Nat
  /-- A trapped exception is expected. -/
  trap : Bool := false
deriving Repr, Inhabited, BEq

def Expect.toString (e : Expect) : String :=
  let r := match e.result with | some r => toHex r | none => "*"
  let s := match e.fpsr with | some s => toHex s | none => "*"
  if e.trap then s!"trap fpsr={s}" else s!"R {r} {s}"

instance : ToString Expect := ⟨Expect.toString⟩

/-- The preload of a trapped destination: the driver's default `pre`
(`A5A5A5A5A5A5A5A5`), or `pre & F` for `NZCV`. -/
def preload (k : AKind) : Nat := if k == .nzcv then 0x5 else 0xA5A5A5A5A5A5A5A5

/-- The destination register named in a trap reply. -/
def AKind.destReg : AKind → String
  | .w | .x => "x0" | .nzcv => "nzcv" | _ => "v0"

/-- Does the reply agree with the expectation?  `U`/`E` replies are
handled by the harness before any comparison. -/
def agrees (op : AOp) (e : Expect) (o : Out) : Bool :=
  match o with
  | .ok r s => !e.trap && e.result.all (· == r) && e.fpsr.all (· == s)
  | .trap g d s _ =>
    e.trap && g == op.dst.destReg && d == preload op.dst && e.fpsr.all (· == s)
  | _ => false

end X86FloatTest.A64
