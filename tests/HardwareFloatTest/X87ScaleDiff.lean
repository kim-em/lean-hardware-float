/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87ArithHw

/-!
# x87 `fscale`, `fxtract`, `fprem` and `fprem1` differential testing

`x87scalediff` compares the stubs `fscale`, `fxtract`, `fprem` and
`fprem1` of the x87 driver (`tests/hw/x87/arith.S`, the `<op2>` commands of
`tests/hw/x87/driver.c`) with `X86Float.X87` (`X86Float/X87/Scale.lean`):
both registers left on the stack, the six flags and all four condition
codes.  Each op runs twice, with `C3 C2 C1 C0` preset to 1 (`fscale`, …)
and to 0 (`fscale_p0`, …), so that a code the model leaves unchanged must
read as the preset and a code it writes must follow the operands in both.
`TOP` after the instruction (two registers) and the empty stack after the
stub's stores are checked as in `x87arithdiff`.

Each (op, control word) runs an edge corpus, then `--n` seeded random
operand tuples, as a parallel task (at most `--jobs`).  The corpus pairs
the class and boundary representatives of `x87arithdiff`, and adds, for
`fprem`/`fprem1`, dividends at every exponent difference from 0 to 200
and at differences up to 3000 (each value of `D mod 32`, so every `N` of
the partial reduction), denormal divisors and pseudo-denormals; for
`fscale`, integral and non-integral scales around the overflow and
underflow thresholds and huge scales of both signs.

`--fault` perturbs the model (tests/ORACLES.md): `ulp` (a finite nonzero
`ST(0)` result off by one), `xexp` (the exponent `fxtract` leaves in
`ST(1)` off by one), `flag` (the precision flag flipped), `c1` (`C1`
flipped), `qbit` (the quotient bit in `C0` flipped), `c2` (`C2` flipped),
`partialn` (`N = 63` in every partial reduction), `unchanged` (the codes
left unchanged written as 0), `late` (the driver's `_late` stubs, which
read the status word after the first store).  Each must be detected.

Exit status (as for `x87arithdiff`): `0` every check agreed; `1`
mismatches found; `2` bad command line; `3` infrastructure error; `4`
nothing was checked.
-/
namespace HardwareFloatTest.X87Scale
open IEEEFloat X86Float
open HardwareFloatTest.X87Hw (bit exp80 cwTable defaultDriver query mk80 bothSigns80 dedup corpus80
  ofIntExact rand80 randSig randBelow randBool pick Gen isFiniteNonzeroOf Kind)
open HardwareFloatTest.X87Arith (Expect agrees runBatchBin render classReps boundaryReps unbiased
  atExp f80)

inductive Fault where
  | none | ulp | xexp | flag | c1 | qbit | c2 | partialN | unchanged | late
deriving DecidableEq, Repr, Inhabited

def Fault.all : List Fault := [.ulp, .xexp, .flag, .c1, .qbit, .c2, .partialN, .unchanged, .late]

def Fault.name : Fault → String
  | .none => "none" | .ulp => "ulp" | .xexp => "xexp" | .flag => "flag" | .c1 => "c1"
  | .qbit => "qbit" | .c2 => "c2" | .partialN => "partialn" | .unchanged => "unchanged"
  | .late => "late"

def Fault.ofString? (s : String) : Option Fault := (Fault.none :: Fault.all).find? (·.name == s)

/-! ## The model -/

def ext (x : Nat) : X87.Ext := X87.Ext.ofBits (f80 x)

/-- A finite nonzero result off by one in its last place (`ulp`, `xexp`). -/
def bump (x : Nat) : Nat := if isFiniteNonzeroOf .f80 x then (x + 1) % 2 ^ 80 else x

def flagFault (k : Fault) (s : X87.Status) : X87.Status :=
  match k with
  | .flag => { s with flags := { s.flags with precision := !s.flags.precision } }
  | .c1 => { s with c1 := !s.c1 }
  | _ => s

/-- `C3 C2 C0` for codes left unchanged: the preset (the `unchanged` fault
writes 0). -/
def kept (k : Fault) (p : Bool) : Bool := if k == Fault.unchanged then false else p

def scaleModel (k : Fault) (p : Bool) (rm : RoundingMode) (a b : Nat) : Expect :=
  let r := X87.Ext.fscaleWith rm (ext a) (ext b)
  let s := flagFault k r.2
  let v := r.1.toBits.toNat
  { r0 := some (if k == Fault.ulp then bump v else v), r1 := some b,
    flags := Flags.toNat s.flags, c1 := s.c1, codes := some (kept k p, kept k p, kept k p) }

def xtractModel (k : Fault) (p : Bool) (a : Nat) : Expect :=
  let r := X87.Ext.fxtractWith (ext a)
  let s := flagFault k r.2
  let v := r.1.1.toBits.toNat
  let e := r.1.2.toBits.toNat
  { r0 := some (if k == Fault.ulp then bump v else v), r1 := some (if k == Fault.xexp then bump e else e),
    flags := Flags.toNat s.flags, c1 := s.c1, codes := some (kept k p, kept k p, kept k p) }

/-- The model of `fprem`/`fprem1` with the partial-reduction choice `nOf`. -/
def premModelN (nOf : X87.PartialN) (nearest : Bool) (k : Fault) (p : Bool) (a b : Nat) : Expect :=
  let r := if nearest then X87.Ext.fprem1NWith nOf (ext a) (ext b)
    else X87.Ext.fpremNWith nOf (ext a) (ext b)
  let c := r.2
  let s := flagFault k c.status
  let v := r.1.toBits.toNat
  let c2 := if k == Fault.c2 then !c.c2 else c.c2
  let (c3, c0) := match c.c3c0 with
    | some (c3, c0) => (c3, if k == Fault.qbit && !c.c2 then !c0 else c0)
    | none => (kept k p, kept k p)
  { r0 := some (if k == Fault.ulp then bump v else v), r1 := some b,
    flags := Flags.toNat s.flags, c1 := s.c1, codes := some (c3, c2, c0) }

def premModel (nearest : Bool) (k : Fault) (p : Bool) (a b : Nat) : Expect :=
  premModelN (if k == Fault.partialN then fun _ => 63 else X87.amdPartialN) nearest k p a b

structure ScaleOp where
  name : String
  /-- The preset of the condition codes. -/
  preset : Bool
  arity : Nat
  model : Fault → RoundingMode → Array Nat → Expect

def opTable : List ScaleOp :=
  [true, false].flatMap fun p =>
    let sfx := if p then "" else "_p0"
    [ { name := "fscale" ++ sfx, preset := p, arity := 2,
        model := fun k rm v => scaleModel k p rm v[0]! v[1]! },
      { name := "fxtract" ++ sfx, preset := p, arity := 1,
        model := fun k _ v => xtractModel k p v[0]! },
      { name := "fprem" ++ sfx, preset := p, arity := 2,
        model := fun k _ v => premModel false k p v[0]! v[1]! },
      { name := "fprem1" ++ sfx, preset := p, arity := 2,
        model := fun k _ v => premModel true k p v[0]! v[1]! } ]

def findOp? (name : String) : Option ScaleOp := opTable.find? (·.name == name)

/-- The model under fault `k` for control word `cw`: two registers after
the instruction. -/
def expect (k : Fault) (op : ScaleOp) (cw : Nat) (v : Array Nat) : Expect :=
  { op.model k (X87.rcMode (BitVec.ofNat 16 cw)) v with top := some 6 }

/-! ## The corpus -/

/-- The exact x87 encoding of a nonzero integer `n` (`|n| < 2^64`). -/
def intEnc (n : Int) : Nat := (ofIntExact n).getD 0

/-- Scales for `fscale`: integers around the overflow and underflow
thresholds and the clamp, non-integral values, and huge values. -/
def scaleReps : List Nat :=
  let ints : List Int := [0, 1, 2, 63, 64, 16383, 16384, 16445, 16446, 16447, 32767, 32768,
    65535, 65536, 65537, 100000]
  let ints := ints ++ ints.map (- ·)
  let nonInt := [mk80 false 16383 true (2 ^ 62), mk80 false 16382 true (2 ^ 62),
    mk80 false 16396 true (2 ^ 63 - 1), mk80 false 16446 true 1, mk80 false 16445 true 1]
  bothSigns80 (nonInt ++ [mk80 false 16400 true 0, mk80 false 17000 true 0, mk80 false 32766 true (2 ^ 63 - 1),
    mk80 false 0 false 1, mk80 false 0 true 5]) ++ (ints.filter (· != 0)).map intEnc

/-- Dividend and divisor pairs for `fprem`/`fprem1` at exponent differences
0 to 200 and every residue of `D mod 32` up to 3000, with structured and
random-looking significands, and denormal divisors. -/
def premPairs : List (Array Nat) :=
  let sigs := [0, 1, 2 ^ 62, 2 ^ 63 - 1, 0x123456789ABCDEF, 0x7EDCBA9876543210]
  let ds : List Nat := (List.range 201) ++ (List.range 32).map (· + 3000 - 32) ++
    (List.range 32).map (· + 1000)
  let base := 16383
  let pairs := ds.flatMap fun d => (sigs.zip (sigs.reverse)).map fun (sa, sb) =>
    #[mk80 (d % 3 == 0) (base + d / 2 + d % 2 + 200) true sa,
      mk80 (d % 5 == 0) (base - d / 2 + 200) true sb]
  let den := [mk80 false 0 false 1, mk80 false 0 false 3, mk80 true 0 false (2 ^ 63 - 1),
    mk80 false 0 true 1, mk80 false 0 true 0]
  let dens := den.flatMap fun b => [#[mk80 false 16383 true 0, b], #[mk80 false 1 true 5, b],
    #[mk80 false 70 true 7, b], #[mk80 true 0 false 9, b], #[b, mk80 false 0 false 2]]
  pairs ++ dens

def corpusFor (op : ScaleOp) : Array (Array Nat) :=
  let reps := dedup (classReps ++ boundaryReps)
  if op.arity == 1 then (dedup (reps ++ corpus80)).toArray.map (#[·]) else
  let pairs := reps.flatMap fun a => reps.map fun b => #[a, b]
  if op.name.startsWith "fscale" then
    (pairs ++ reps.flatMap fun a => scaleReps.map fun b => #[a, b]).toArray
  else (pairs ++ premPairs).toArray

/-! ## Random inputs -/

def randScale : Gen Nat := do
  match ← randBelow 4 with
  | 0 => rand80 "fadd"
  | 1 =>
    -- an integer scale near a threshold
    let t : Int ← pick [0, 16384, -16382, -16446, 32767, -32767, 65536, -65536]
    let n := t + ((← randBelow 201 : Nat) : Int) - 100
    return if n == 0 then mk80 false 0 false 0 else intEnc n
  | 2 => atExp (← randBool) ((← randBelow 20 : Nat) : Int)
  | _ => atExp (← randBool) (((← randBelow 40 : Nat) : Int) + 10)

def randPrem : Gen (Array Nat) := do
  let a ← rand80 "fadd"
  match ← randBelow 4 with
  | 0 => return #[a, ← rand80 "fadd"]
  | 1 =>
    let d : Int := (← randBelow 271 : Nat) - 70
    return #[a, ← atExp (← randBool) (unbiased a - d)]
  | 2 =>
    let d : Int := (← randBelow 3000 : Nat)
    return #[a, ← atExp (← randBool) (unbiased a - d)]
  | _ =>
    -- a denormal divisor or dividend
    let x := mk80 (← randBool) 0 ((← randBelow 4) == 0) (← randSig)
    return if ← randBool then #[a, x] else #[x, a]

def randArgs (op : ScaleOp) : Gen (Array Nat) := do
  if op.arity == 1 then
    if ← randBool then return #[← rand80 "fadd"]
    else return #[mk80 (← randBool) 0 ((← randBelow 4) == 0) (← randSig)]
  else if op.name.startsWith "fscale" then return #[← rand80 "fadd", ← randScale]
  else randPrem

/-! ## The runner -/

structure Config where
  fault : Fault := .none
  n : Nat := 10000
  seed : UInt64 := 1
  ops : Option (List String) := none
  cws : List (String × Nat) := cwTable
  driver : System.FilePath := defaultDriver
  maxReport : Nat := 10
  corpus : Bool := true
  batch : Nat := 20000
  quiet : Bool := false
  jobs : Nat := HardwareFloatTest.X87Hw.defaultJobs
  /-- Observe `N`: for each partial `fprem`/`fprem1` case (`C2 = 1` on the
  hardware), the choices of `N` from 32 to 63 whose model agrees. -/
  observeN : Bool := false
  /-- `--report`: the observation report (docs/SPEC.md, *Sources, and what
  was observed*). -/
  report : Bool := false

structure Tally where
  checked : Nat := 0
  failures : Nat := 0
  errors : Nat := 0
  log : Array String := #[]

def Tally.add (s t : Tally) : Tally :=
  { checked := s.checked + t.checked, failures := s.failures + t.failures,
    errors := s.errors + t.errors }

def runOpCw (cfg : Config) (op : ScaleOp) (cw : String × Nat) : IO Tally := do
  let mut g := Rng.ofSeed (Rng.deriveSeed cfg.seed s!"x87scale/{op.name}/{cw.1}")
  let corpus := if cfg.corpus then corpusFor op else #[]
  let mut next := 0
  let mut remaining := cfg.n
  let mut t : Tally := {}
  let dop := if cfg.fault == .late then op.name ++ "_late" else op.name
  while remaining > 0 || next < corpus.size do
    let mut pending : Array (Array Nat) := corpus.extract next (next + cfg.batch)
    next := next + pending.size
    let k := min remaining (cfg.batch - pending.size)
    for _ in [0:k] do
      let (v, g') := (randArgs op).run g
      g := g'
      pending := pending.push v
    remaining := remaining - k
    let outs ← runBatchBin cfg.driver dop cw.2 pending
    for i in [0:pending.size] do
      let v := pending[i]!
      let o := outs[i]!
      if let .err msg := o then
        t := { t with errors := t.errors + 1 }
        if t.errors ≤ cfg.maxReport then
          t := { t with log := t.log.push s!"DRIVER ERROR [{render dop cw.2 v}]: {msg}" }
        continue
      let e := expect cfg.fault op cw.2 v
      t := { t with checked := t.checked + 1 }
      if !agrees e o then
        t := { t with failures := t.failures + 1 }
        if t.failures ≤ cfg.maxReport then
          t := { t with log := t.log.push s!"MISMATCH [{render dop cw.2 v}] seed={cfg.seed} \
            cw={cw.1}: hardware {o.render}, model {e.render}" }
  return t

/-- `--observe-n`: the partial cases of `fprem` and `fprem1` (corpus and
random, nearest), and for each the values of `N` in `[32, 63]` whose model
agrees with the hardware.  Prints how many cases there were, how many
determine `N` uniquely, and how many the rule `N = 32 + D mod 32`
(`amdPartialN`) fails. -/
def observeN (cfg : Config) : IO UInt32 := do
  let mut partialCases := 0
  let mut unique := 0
  let mut ruleFails := 0
  let mut log : Array String := #[]
  for name in ["fprem", "fprem1"] do
    let some op := findOp? name | return 3
    let mut g := Rng.ofSeed (Rng.deriveSeed cfg.seed s!"x87scale/observe/{name}")
    let mut vs := corpusFor op
    for _ in [0:cfg.n] do
      let (v, g') := (randArgs op).run g
      g := g'
      vs := vs.push v
    let outs ← runBatchBin cfg.driver name 0x037F vs
    for i in [0:vs.size] do
      let v := vs[i]!
      let .ok _ _ sw _ _ := outs[i]! | return 3
      if !bit sw 10 then continue
      partialCases := partialCases + 1
      let ns := ((List.range 32).map (· + 32)).filter fun n =>
        agrees { premModelN (fun _ => n) (name == "fprem1") .none true v[0]! v[1]! with top := some 6 }
          outs[i]!
      if ns.length == 1 then unique := unique + 1
      if !agrees { premModel (name == "fprem1") .none true v[0]! v[1]! with top := some 6 } outs[i]! then
        ruleFails := ruleFails + 1
        if log.size < cfg.maxReport then log := log.push s!"RULE FAILS [{render name 0x37F v}]: {ns}"
  for l in log do IO.println l
  IO.println s!"OBSERVE-N partial={partialCases} unique={unique} rule-fails={ruleFails}"
  return if ruleFails == 0 then 0 else 1

/-! ## The observation report (`--report`)

The evidence for the rules of docs/SPEC.md §31 that the hardware, not the
SDM, settles (*Sources, and what was observed*): the report header the
driver prints (`header`), the raw replies to a fixed list of cases, each
with the model's verdict, and the partial reductions of `fprem` and
`fprem1` by the residue of `D mod 32`.  `scripts/x87-arith-tests.sh
observe-scale` writes it to `tests/hw/x87/observations/<cpu>/scale.txt`. -/

/-- `⌊log₂ |v|⌋` of a finite nonzero encoding (`X87.expOf`): a denormal's
or pseudo-denormal's from its significand. -/
def expOfEnc (x : Nat) : Int :=
  if exp80 x == 0 then (Nat.log2 (x % 2 ^ 64) : Int) - 16445 else (exp80 x : Int) - 16383

/-- `n / 2` for an integer `n` with `2 ≤ |n| < 2^64` (`intEnc n` one binade down). -/
def halfEnc (n : Int) : Nat := intEnc n - 2 ^ 64

/-- The cases of the report: a tag naming the rule, the stub, the control
word and the operands. -/
def reportCases : List (String × String × Nat × Array Nat) :=
  let one := intEnc 1
  let qnan := mk80 false 32767 true (2 ^ 62)
  let qnanP := mk80 true 32767 true (2 ^ 62 + 0x1234)
  let snan := mk80 false 32767 true 1
  let inf (s : Bool) := mk80 s 32767 true 0
  let zero (s : Bool) := mk80 s 0 false 0
  let unnormal := mk80 false 16384 false (2 ^ 62)
  let pseudoInf := mk80 false 32767 false 0
  let pseudoNaN := mk80 false 32767 false 1
  let big := mk80 false (16383 + 100) true 0x123456789ABCDEF
  let near := 0x037F
  let both (op : String) := [op, op ++ "_p0"]
  -- the quotient bits: `C0 C3 C1` are bits 2, 1, 0 of `|Q|`
  [("qbits", "fprem", 5, 1), ("qbits", "fprem", -5, 1), ("qbits", "fprem", 5, -1),
    ("qbits", "fprem", -5, -1), ("qbits", "fprem", 6, 1), ("qbits", "fprem", -6, 1),
    ("qbits", "fprem", -7, 2), ("qbits", "fprem", 7, -2)].map
    (fun (t, op, a, b) => (t, op, near, #[intEnc a, intEnc b])) ++
  -- `fprem1`: ties to even, and the bits of `|Q|` for a negative `Q`
  [(5, 1), (-5, 1), (7, 1), (-7, 1), (11, 1), (-11, 1), (-3, 1)].map
    (fun (a, b) => ("qbits-tie", "fprem1", near, #[halfEnc a, intEnc b])) ++
  -- the partial case clears `C0 C3 C1`, with the codes preset to 1 and to 0
  ((both "fprem" ++ both "fprem1").map fun op => ("partial-codes", op, near, #[big, one])) ++
  -- a NaN result: `C1`, `C2` cleared, `C0`, `C3` left as preset
  ((both "fprem" ++ both "fprem1").flatMap fun op =>
    [#[qnan, one], #[one, qnanP], #[snan, one], #[inf false, one], #[one, zero false],
      #[unnormal, one]].map fun v => ("prem-nan", op, near, v)) ++
  -- `fxtract`: both registers for NaNs, unsupported encodings and the specials
  ((both "fxtract").flatMap fun op =>
    [qnan, qnanP, snan, unnormal, pseudoInf, pseudoNaN, zero false, zero true, inf false,
      inf true, one, mk80 false 0 false 5, mk80 false 0 true 1].map
      fun a => ("fxtract", op, near, #[a])) ++
  -- `fscale`: `±∞ · 2^(−∞)` and `±0 · 2^(+∞)`; `C0 C2 C3` left as preset
  ((both "fscale").flatMap fun op =>
    [#[inf false, inf true], #[inf true, inf true], #[zero false, inf false],
      #[zero true, inf false], #[one, one], #[one, halfEnc 5]].map
      fun v => ("fscale", op, near, v)) ++
  -- `fscale`: `C1` for a tiny inexact result, by the rounding direction
  (cwTable.map fun (_, cw) =>
    ("fscale-c1", "fscale", cw, #[mk80 true 16383 true (2 ^ 63 - 1), intEnc (-16400)]))

/-- Per residue of `D mod 32`: partial cases, those the rule
`N = 32 + D mod 32` explains, those determining `N` uniquely, and the
first of these. -/
structure Residue where
  partialCases : Nat := 0
  agree : Nat := 0
  unique : Nat := 0
  sample? : Option String := none
deriving Inhabited

def report (cfg : Config) : IO UInt32 := do
  let hdr ← IO.Process.output { cmd := cfg.driver.toString } (some "header\n")
  if hdr.exitCode != 0 then return 3
  for l in hdr.stdout.splitOn "\n" do
    if l.startsWith "# " then IO.println l
  IO.println s!"# model: Lean {Lean.versionString}, X86Float.X87 (X86Float/X87/Scale.lean)"
  IO.println s!"# x87scalediff --report --n {cfg.n} --seed {cfg.seed}"
  IO.println "#
# Data, not specification.  Part 1, the cases: `[rule] <driver command> -> <reply> model=<verdict>`.
# The command replays the case on tests/hw/x87/driver.c (`<op2> <cw> <a> [<b>]`, operands as
# 80-bit hex, a = ST(0), b = ST(1)); `_p0` presets C3 C2 C1 C0 to 0, otherwise to 1.  The reply
# is ST(0) and ST(1) after the instruction, the status word read at once (flags, C1, C3 C2 C0,
# TOP) and the tag word and TOP after the stub's stores.  model=ok: X86Float.X87 gives the same."
  let mut st : UInt32 := 0
  let cases := reportCases
  let mut cmds := #[]
  for (_, op, cw, v) in cases do cmds := cmds.push (render op cw v)
  let outs ← HardwareFloatTest.X87Arith.runBatch cfg.driver cmds
  for i in [0:cases.length] do
    let (tag, op, cw, v) := cases[i]!
    let some sop := findOp? op | return 3
    let ok := agrees (expect .none sop cw v) outs[i]!
    if !ok then st := 1
    IO.println s!"[{tag}] {cmds[i]!} -> {outs[i]!.render} model={if ok then "ok" else "MISMATCH"}"
  IO.println "#
# Part 2, the partial reductions (C2 = 1) of fprem and fprem1, nearest, on the corpus and --n
# random pairs: by the residue r of D mod 32, D = expOf ST(0) - expOf ST(1) (expOf: the
# normalized exponent, also of a denormal): the partial cases, how many agree with the model
# for N = 32 + r, how many determine N uniquely (one N in 32..63 reproduces the result), and the
# first of these.  `field-D` counts the partial cases with a denormal operand that the rule
# with D taken between the biased exponent fields fails."
  for name in ["fprem", "fprem1"] do
    let some op := findOp? name | return 3
    let mut g := Rng.ofSeed (Rng.deriveSeed cfg.seed s!"x87scale/observe/{name}")
    let mut vs := corpusFor op
    for _ in [0:cfg.n] do
      let (v, g') := (randArgs op).run g
      g := g'
      vs := vs.push v
    let outs ← runBatchBin cfg.driver name 0x037F vs
    let mut rs : Array Residue := Array.replicate 32 {}
    let mut denPartial := 0
    let mut fieldFails := 0
    for i in [0:vs.size] do
      let v := vs[i]!
      let .ok _ _ sw _ _ := outs[i]! | return 3
      if !bit sw 10 then continue
      let d := expOfEnc v[0]! - expOfEnc v[1]!
      let r := (d % 32).toNat
      let ns := ((List.range 32).map (· + 32)).filter fun n =>
        agrees { premModelN (fun _ => n) (name == "fprem1") .none true v[0]! v[1]! with top := some 6 }
          outs[i]!
      let ok := agrees { premModel (name == "fprem1") .none true v[0]! v[1]! with top := some 6 }
        outs[i]!
      if !ok then st := 1
      if exp80 v[0]! == 0 || exp80 v[1]! == 0 then
        denPartial := denPartial + 1
        let df : Int := (exp80 v[0]! : Int) - exp80 v[1]!
        let nf := 32 + (df % 32).toNat
        if !agrees { premModelN (fun _ => nf) (name == "fprem1") .none true v[0]! v[1]! with
            top := some 6 } outs[i]! then fieldFails := fieldFails + 1
      let e := rs[r]!
      let ex := if ns.length == 1 && e.sample?.isNone then
        some s!"{render name 0x037F v} D={d} -> {outs[i]!.render} N={ns.head!}" else e.sample?
      let agree := e.agree + (if ok then 1 else 0)
      let unique := e.unique + (if ns.length == 1 then 1 else 0)
      rs := rs.set! r { partialCases := e.partialCases + 1, agree, unique, sample? := ex }
    let tot := rs.foldl (fun a e => a + e.partialCases) 0
    let agr := rs.foldl (fun a e => a + e.agree) 0
    let uni := rs.foldl (fun a e => a + e.unique) 0
    IO.println s!"{name}: pairs={vs.size} partial={tot} agree={agr} unique={uni} \
      denormal-partial={denPartial} field-D-fails={fieldFails}"
    for r in [0:32] do
      let e := rs[r]!
      IO.println s!"  [{name} r={r} N={32 + r}] partial={e.partialCases} agree={e.agree} \
        unique={e.unique} e.g. {e.sample?.getD "-"}"
  return st

def runAll (cfg : Config) : IO UInt32 := do
  if cfg.observeN then return ← observeN cfg
  if cfg.report then return ← report cfg
  let cpu ← query cfg.driver "cpu" "C"
  IO.println s!"cpu: {cpu}"
  if !(cpu.splitOn " ").contains "ldbl=64/16" then
    IO.println s!"ERROR: long double is not the x87 format in 16 bytes here: {cpu}"
    return 3
  let avail := ((← query cfg.driver "ops2" "O").splitOn " ").drop 1
  let selected := opTable.filter fun op => (cfg.ops.map (·.contains op.name)).getD true
  IO.println s!"model=spec fault={cfg.fault.name} seed={cfg.seed} n={cfg.n}"
  let t0 ← IO.monoMsNow
  let mut jobs := #[]
  for op in selected do
    if !avail.contains op.name then
      IO.println s!"ERROR: the driver has no op {op.name}"
      return 3
    for cw in cfg.cws do
      jobs := jobs.push (do return (op, cw, ← runOpCw cfg op cw))
  let total ← HardwareFloatTest.X87Hw.boundedFold cfg.jobs jobs ({} : Tally) fun total r => do
    let (op, cw, t) ← IO.ofExcept r
    for l in t.log do IO.println l
    if !cfg.quiet || t.failures > 0 then
      IO.println s!"{op.name} {cw.1}: checked={t.checked} failures={t.failures}"
    return total.add t
  let t1 ← IO.monoMsNow
  IO.println s!"TOTAL checked={total.checked} failures={total.failures} errors={total.errors} \
    ms={t1 - t0}"
  if total.errors > 0 then
    IO.println s!"ERROR: {total.errors} driver error replies"
    return 3
  if total.checked == 0 then
    IO.println "ERROR: nothing was checked"
    return 4
  return if total.failures == 0 then 0 else 1

def parseArgs (args : List String) (cfg : Config := {}) : Except String Config :=
  match args with
  | [] => .ok cfg
  | "--fault" :: v :: r => match Fault.ofString? v with
    | some k => parseArgs r { cfg with fault := k }
    | none => .error s!"unknown fault {v}"
  | "--n" :: v :: r => match v.toNat? with
    | some n => parseArgs r { cfg with n := n }
    | none => .error s!"bad --n {v}"
  | "--seed" :: v :: r => match v.toNat? with
    | some n => parseArgs r { cfg with seed := n.toUInt64 }
    | none => .error s!"bad --seed {v}"
  | "--ops" :: v :: r =>
    let names := v.splitOn ","
    match names.find? (fun n => (findOp? n).isNone) with
    | some bad => .error s!"unknown op {bad}"
    | none => parseArgs r { cfg with ops := some names }
  | "--cws" :: v :: r =>
    let names := v.splitOn ","
    match names.mapM (fun n => (cwTable.lookup n).map (n, ·)) with
    | some cs => parseArgs r { cfg with cws := cs }
    | none => .error s!"unknown control word in {v} (nearest, down, up, zero)"
  | "--driver" :: v :: r => parseArgs r { cfg with driver := v }
  | "--max-report" :: v :: r => match v.toNat? with
    | some n => parseArgs r { cfg with maxReport := n }
    | none => .error s!"bad --max-report {v}"
  | "--no-corpus" :: r => parseArgs r { cfg with corpus := false }
  | "--observe-n" :: r => parseArgs r { cfg with observeN := true }
  | "--report" :: r => parseArgs r { cfg with report := true }
  | "--quiet" :: r => parseArgs r { cfg with quiet := true }
  | "--jobs" :: v :: r => do parseArgs r { cfg with jobs := ← HardwareFloatTest.X87Hw.parseJobs v }
  | a :: _ => .error s!"unknown argument {a}"

end HardwareFloatTest.X87Scale
