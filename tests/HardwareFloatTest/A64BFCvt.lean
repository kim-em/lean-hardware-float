/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float
import HardwareFloatTest.A64BFOracle
import HardwareFloatTest.A64Kat
import HardwareFloatTest.Hex
import HardwareFloatTest.Rng

open IEEEFloat

/-!
# A64 `bfcvt` against an independent oracle (block `a64-bfcvt`, `a64bfcvt`)

`bfcvt` converts a single-precision operand to bfloat16 (`FPConvertBF`).
Its whole input space is the 2^32 binary32 patterns, and the FPCR controls
it reads are `RMode`, `FZ`, `DN` and the trap enables
(`AArch64Float/Theory/BFCvt.lean`).  The oracle is
`HardwareFloatTest.A64.BFOracle`, a step-by-step restatement of the Arm ARM
pseudocode that shares no code with the library.

Models of the library (`Model`), each a function of the FPCR value and the
operand to an oracle outcome (`BFOracle.Out`: the bfloat16 result and the
FPSR flags raised, or a trap with its cause and the flags written):

* `api`: the compiled public API, `F32.toBF16With env.mode` when FPCR sets
  only a rounding mode (otherwise `F32.toBF16Env env`), and under FPCR = 0 the default
  projection `F32.toBF16`, which must agree; it runs the `@[csimp]` hooks;
* `api-env`: `F32.toBF16Env env` in every setting;
* `ref`: `AArch64Float.Ref.bfcvt` / `Ref.EnvOps.bfcvt`;
* `spec`: `AArch64Float.Spec.bfcvt` / `EnvOps.bfcvt` (rational arithmetic).

Input sets (`Inputs`): `all`, the index is the operand (2^32); `edge`, the
2^25 operands with exponent field 0 or 255 (zeros, subnormals, infinities,
NaNs: exactly the operands on which `FZ` and `DN` act,
`Spec.bfcvt_fz_of_not_subnormal`, `Spec.bfcvt_dn_of_not_isNaN`), index
`k` ↦ `base[k >>> 23] + (k &&& 0x7FFFFF)` with bases `0`, `0x7F800000`,
`0x80000000`, `0xFF800000`.
-/

namespace HardwareFloatTest.A64.BFCvt

open IEEEFloat AArch64Float HardwareFloatTest
open HardwareFloatTest.A64.BFOracle (Out)

/-- The FPSR bits of a set of flags. -/
@[inline] def flagsN (fl : Flags) : Nat :=
  (if fl.invalid then 1 else 0) ||| (if fl.divByZero then 2 else 0) |||
  (if fl.overflow then 4 else 0) ||| (if fl.underflow then 8 else 0) |||
  (if fl.precision then 0x10 else 0) ||| (if fl.denormal then 0x80 else 0)

def ofOutcome : Outcome (BitVec 16) → Out
  | .ok r fl => .ok r.toNat (flagsN fl)
  | .trap rep fl => .trap (flagsN rep) (flagsN fl)

/-- An impossible outcome, returned when two API forms disagree. -/
def disagree : Out := .ok 0x10000 0xFFFFFFFF

/-- The trap-enable bits of FPCR. -/
def trapBits : Nat := 0x9F00

/-- A model: the FPCR value ↦ (operand ↦ outcome). -/
abbrev Model := Nat → Nat → Out

def apiModel : Model := fun fpcr =>
  let env := Env.ofFPCR (BitVec.ofNat 64 fpcr)
  if fpcr &&& trapBits != 0 then fun a => ofOutcome ((F32.toBF16Env env (.ofBits (BitVec.ofNat 32 a))).map BF16.toBits)
  else if fpcr == 0 then fun a =>
    let x : F32 := .ofBits (BitVec.ofNat 32 a)
    let r := F32.toBF16With .nearestEven x
    if F32.toBF16 x != r.1 then disagree else .ok r.1.toBits.toNat (flagsN r.2)
  else if !env.fz && !env.dn && !env.ahp && !env.fz16 then fun a =>
    let r := F32.toBF16With env.mode (.ofBits (BitVec.ofNat 32 a))
    .ok r.1.toBits.toNat (flagsN r.2)
  else fun a => ofOutcome ((F32.toBF16Env env (.ofBits (BitVec.ofNat 32 a))).map BF16.toBits)

def apiEnvModel : Model := fun fpcr =>
  let env := Env.ofFPCR (BitVec.ofNat 64 fpcr)
  fun a => ofOutcome ((F32.toBF16Env env (.ofBits (BitVec.ofNat 32 a))).map BF16.toBits)

def refModel : Model := fun fpcr =>
  let env := Env.ofFPCR (BitVec.ofNat 64 fpcr)
  if fpcr &&& trapBits != 0 then fun a => ofOutcome (Ref.EnvOps.bfcvt {} env (BitVec.ofNat 32 a))
  else fun a =>
    let r := Ref.bfcvt env (BitVec.ofNat 32 a)
    .ok r.1.toNat (flagsN r.2)

def specModel : Model := fun fpcr =>
  let env := Env.ofFPCR (BitVec.ofNat 64 fpcr)
  if fpcr &&& trapBits != 0 then fun a => ofOutcome (EnvOps.bfcvt {} env (BitVec.ofNat 32 a))
  else fun a =>
    let r := Spec.bfcvt env (BitVec.ofNat 32 a)
    .ok r.1.toNat (flagsN r.2)

def model? : String → Option Model
  | "api" => some apiModel
  | "api-env" => some apiEnvModel
  | "ref" => some refModel
  | "spec" => some specModel
  | _ => none

/-- A fault variant applied to a completed outcome, as `a64hwdiff` applies
it to `bfcvt` (`HardwareFloatTest.A64.applyFault`): `ulp` moves a finite
nonzero result, `nan` changes the payload of a NaN result, `flag` flips
`IXC`, `zerosign` flips the sign of a zero; `swap` does not apply to a
unary instruction.  A trap outcome is left alone. -/
def faultOut (k : FaultKind) (fpcr : Nat) : Out → Out
  | .ok r f =>
    if k == .none then .ok r f else
    match applyFault k "bfcvt" fpcr (.ok r f) with
    | .ok r' f' => .ok r' f'
    | .trap .. => .ok r f
  | o => o

def faulted (k : FaultKind) (m : Model) : Model := fun fpcr =>
  let g := m fpcr
  if k == .none then g else fun a => faultOut k fpcr (g a)

/-! ## Input sets -/

inductive Inputs where
  | all
  | edge
deriving DecidableEq, Repr

def Inputs.ofString? : String → Option Inputs
  | "all" => some .all
  | "edge" => some .edge
  | _ => none

def Inputs.name : Inputs → String
  | .all => "all"
  | .edge => "edge"

def Inputs.size : Inputs → Nat
  | .all => 2 ^ 32
  | .edge => 2 ^ 25

def edgeBase (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | 1 => 0x7F800000
  | 2 => 0x80000000
  | _ => 0xFF800000

/-- The operand of index `k`. -/
@[inline] def Inputs.operand : Inputs → Nat → Nat
  | .all, k => k
  | .edge, k => edgeBase (k >>> 23) + (k &&& 0x7FFFFF)

/-- The index range `[start, start + count)` as contiguous operand ranges. -/
def Inputs.ranges (s : Inputs) (start count : Nat) : List (Nat × Nat) :=
  match s with
  | .all => [(start, count)]
  | .edge =>
    (List.range 4).filterMap fun b =>
      let lo := max start (b <<< 23)
      let hi := min (start + count) ((b + 1) <<< 23)
      if lo < hi then some (edgeBase b + (lo - (b <<< 23)), hi - lo) else none

/-! ## Comparing a model with the oracle -/

def _root_.HardwareFloatTest.A64.BFOracle.Out.render : Out → String
  | .ok r f => s!"R {toHex r} fpsr={toHex f}"
  | .trap c f => s!"trap cause={toHex c} fpsr={toHex f}"

structure Result where
  checked : Nat := 0
  failures : Nat := 0
  log : Array String := #[]

def Result.merge (a b : Result) (maxReport : Nat) : Result :=
  { checked := a.checked + b.checked, failures := a.failures + b.failures,
    log := (a.log ++ b.log).extract 0 maxReport }

/-- Compare `g` with the oracle on the operands `ops`. -/
def compareOps (name : String) (fpcr : Nat) (g : Nat → Out) (ops : Array Nat) (maxReport : Nat) :
    Result := Id.run do
  let mut res : Result := {}
  for a in ops do
    let e := BFOracle.eval fpcr a
    let o := g a
    if o != e then
      res := { res with failures := res.failures + 1 }
      if res.log.size < maxReport then
        res := { res with log := res.log.push s!"MISMATCH bfcvt {name} fpcr={toHex fpcr} \
          a={toHex a 8}: oracle {e.render}, {name} {o.render}" }
  return { res with checked := ops.size }

/-- Compare `g` with the oracle on indices `[lo, hi)` of `s`. -/
def compareRange (name : String) (fpcr : Nat) (g : Nat → Out) (s : Inputs) (lo hi : Nat)
    (maxReport : Nat) : Result := Id.run do
  let mut res : Result := {}
  for k in [lo:hi] do
    let a := s.operand k
    let e := BFOracle.eval fpcr a
    let o := g a
    if o != e then
      res := { res with failures := res.failures + 1 }
      if res.log.size < maxReport then
        res := { res with log := res.log.push s!"MISMATCH bfcvt {name} fpcr={toHex fpcr} \
          a={toHex a 8}: oracle {e.render}, {name} {o.render}" }
  return { res with checked := hi - lo }

/-- `compareRange` split into `shards` parallel tasks. -/
def compareSharded (name : String) (fpcr : Nat) (g : Nat → Out) (s : Inputs) (start count : Nat)
    (shards maxReport : Nat) : IO Result := do
  let shards := max shards 1
  let per := (count + shards - 1) / shards
  let mut tasks := #[]
  for k in [0:shards] do
    let lo := start + k * per
    if lo ≥ start + count then continue
    let hi := min (lo + per) (start + count)
    tasks := tasks.push (Task.spawn (prio := .dedicated) fun _ =>
      compareRange name fpcr g s lo hi maxReport)
  let mut res : Result := {}
  for t in tasks do res := res.merge t.get maxReport
  return res

/-! ## The `lake -d tests test` block -/

/-- Every bfloat16 value as a binary32 operand (`hi <<< 16`) and its
neighbours, ties and near-ties in the discarded low half. -/
def lowHalves : List Nat := [0x0000, 0x0001, 0x4000, 0x7FFF, 0x8000, 0x8001, 0xC000, 0xFFFF]

def structuredOps (lows : List Nat := lowHalves) : Array Nat := Id.run do
  let mut a := #[]
  for hi in [0:0x10000] do
    for lo in lows do a := a.push (hi <<< 16 ||| lo)
  return a

/-- The edge operands of a stride through the `edge` set, plus the
subnormal and NaN extremes. -/
def edgeOps (stride : Nat) : Array Nat := Id.run do
  let mut a := #[]
  let mut k := 0
  while k < 2 ^ 25 do
    a := a.push (Inputs.edge.operand k)
    k := k + stride
  for s in [0, 0x80000000] do
    for x in [0x1, 0x7FFF, 0x8000, 0x8001, 0xFFFF, 0x10000, 0x17FFF, 0x18000, 0x18001, 0x7F8000,
        0x7F7FFF, 0x7FFFFF, 0x7F800001, 0x7F810000, 0x7FBFFFFF, 0x7FC00000, 0x7FC0FFFF, 0x7FFFFFFF] do
      a := a.push (s ||| x)
  return a

/-- Random operands, biased towards the subnormal, normal-boundary,
overflow and NaN exponents. -/
def randomOps (seed : UInt64) (n : Nat) : Array Nat := Id.run do
  let mut g := Rng.ofSeed seed
  let mut a := #[]
  for _ in [0:n] do
    let (x, g1) := g.next
    let (c, g2) := g1.below 4
    g := g2
    let x := x.toNat % 2 ^ 32
    let e := match c with
      | 0 => x / 2 ^ 23 % 2 ^ 8
      | 1 => [0, 1, 2, 0xFE, 0xFF][x % 5]!
      | 2 => [0, 0xFF][x / 2 ^ 8 % 2]!
      | _ => [0x7F, 0x80, 0xFD, 0xFE][x / 2 ^ 8 % 4]!
    a := a.push ((x &&& 0x807FFFFF) ||| (e <<< 23))
  return a

/-- The FPCR settings of the block: the four `RMode` settings with each of
`FZ`, `DN`, `FZ` and `DN`, and also the controls `bfcvt` ignores
(`FZ16`, `AHP`), which must not change anything. -/
def settings : List Nat := Id.run do
  let mut l := []
  for rm in [0, 0x400000, 0x800000, 0xC00000] do
    for c in [0, 0x1000000, 0x2000000, 0x3000000, 0x80000, 0x4000000, 0x4080000, 0x7080000] do
      l := l ++ [rm ||| c]
  return l

/-- Trap-enable settings (with some controls): `IOE`, `UFE`, `OFE`, `IXE`,
`IDE`, all of them, and `UFE` and `IDE` with `FZ`. -/
def trapSettings : List Nat :=
  [0x100, 0x800, 0x400, 0x1000, 0x8000, 0x9F00, 0xC00800, 0x400400, 0x1000800, 0x1008000,
   0x3009F00, 0x2000100, 0x800000 ||| 0x1C00]

/-- Hand-derived known answers (FPCR, operand, outcome), from the Arm ARM
pseudocode, checked against the oracle itself: the three `bfcvt` cases of
the hardware self-check (confirmed on Graviton4), the bit examples of
docs/SPEC.md §18 and §20. -/
def oracleKats : List (Nat × Nat × Out) :=
  [(0, 0x3f808000, .ok 0x3f80 0x10), (0, 0x3f818000, .ok 0x3f82 0x10),
   (0, 0x7f810000, .ok 0x7fc1 0x01),
   -- §20 examples
   (0x400000, 0x3f800001, .ok 0x3f81 0x10), (0x800000, 0xbf800001, .ok 0xbf81 0x10),
   (0xC00000, 0x3f81ffff, .ok 0x3f81 0x10),
   (0, 0x7f7fffff, .ok 0x7f80 0x14), (0xC00000, 0x7f7fffff, .ok 0x7f7f 0x10),
   (0x400000, 0xff7fffff, .ok 0xff7f 0x10), (0x800000, 0xff7fffff, .ok 0xff80 0x14),
   (0, 0x00000001, .ok 0x0000 0x18), (0x400000, 0x00000001, .ok 0x0001 0x18),
   (0, 0x00010000, .ok 0x0001 0x00), (0, 0x007f8000, .ok 0x0080 0x18),
   (0x1000000, 0x00000001, .ok 0x0000 0x80), (0x1000000, 0x807fffff, .ok 0x8000 0x80),
   (0x1000000, 0x00800000, .ok 0x0080 0x00),
   (0x2000000, 0xff810000, .ok 0x7fc0 0x01), (0x2000000, 0xffc12345, .ok 0x7fc0 0x00),
   (0, 0xffc12345, .ok 0xffc1 0x00), (0, 0x7f800001, .ok 0x7fc0 0x01),
   (0x4080000, 0x00010000, .ok 0x0001 0x00),
   (0x800, 0x00010000, .trap 0x08 0x00), (0x800, 0x00000001, .trap 0x08 0x10),
   (0x1000800, 0x00000001, .ok 0x0000 0x80), (0x1008000, 0x00000001, .trap 0x80 0x00),
   (0x100, 0x7f800001, .trap 0x01 0x00), (0x400, 0x7f7fffff, .trap 0x04 0x10),
   (0x1000, 0x3f808001, .trap 0x10 0x00), (0x1400, 0x7f7fffff, .trap 0x04 0x00)]

def checkBlock (fault : FaultKind := .none) (quiet : Bool := false) (maxReport : Nat := 10) :
    IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  -- the oracle against the hand-derived answers (never faulted)
  for (fpcr, a, want) in oracleKats do
    checked := checked + 1
    let got := BFOracle.eval fpcr a
    if got != want then
      bad := bad + 1
      IO.println s!"FAIL a64-bfcvt oracle known answer fpcr={toHex fpcr} a={toHex a 8}: \
        expected {want.render}, oracle {got.render}"
  -- the library models against the oracle, each on its own (a fault must be
  -- detected by every model's comparison)
  let structured := structuredOps
  let structured4 := structuredOps [0x0001, 0x7FFF, 0x8000, 0x8001]
  let edge := edgeOps 4093
  let rand := randomOps 16 4000
  let jobs : List (String × Nat × Array Nat) :=
    -- every bfloat16 value with eight low halves, in the four RMode settings
    [("api", 0, structured)] ++
    ([0x400000, 0x800000, 0xC00000].map fun fpcr => ("api", fpcr, structured4)) ++
    [("ref", 0, structured4)] ++
    -- edge operands and random ones in every setting
    (settings.map fun fpcr => ("api", fpcr, edge ++ rand)) ++
    (settings.map fun fpcr => ("ref", fpcr, edge)) ++
    -- trapped exceptions
    (trapSettings.map fun fpcr => ("api", fpcr, edge ++ rand)) ++
    (trapSettings.map fun fpcr => ("api-env", fpcr, edge ++ rand)) ++
    (trapSettings.map fun fpcr => ("ref", fpcr, edge)) ++
    -- the specification itself, on a sample
    ([0, 0x400000, 0x800000, 0xC00000, 0x3000000, 0x9F00, 0x1008000].map fun fpcr =>
      ("spec", fpcr, (edge.extract 0 1200) ++ (rand.extract 0 600) ++
        (structured.extract 0x40000 0x40600)))
  let tasks := jobs.map fun (name, fpcr, ops) =>
    Task.spawn (prio := .dedicated) fun _ => (name, compareOps name fpcr
      (faulted fault (model? name).get! fpcr) ops maxReport)
  let mut perModel : List (String × Nat) := [("api", 0), ("api-env", 0), ("ref", 0), ("spec", 0)]
  let mut reported := 0
  let mut libBad := 0
  for t in tasks do
    let (name, r) := t.get
    checked := checked + r.checked
    libBad := libBad + r.failures
    perModel := perModel.map fun (n, c) => if n == name then (n, c + r.failures) else (n, c)
    for l in r.log do
      if reported < maxReport then
        reported := reported + 1
        IO.println s!"FAIL a64-bfcvt {l}"
  let detectedByAll := perModel.all (·.2 > 0)
  if fault == .none || detectedByAll then bad := bad + libBad
  else
    IO.println s!"  a64-bfcvt: fault {fault.name} not detected by every model: {perModel}"
  if !quiet || bad != 0 then
    IO.println s!"  A64 bfcvt against the FPConvertBF oracle: {checked} checked, {bad} failures \
      ({perModel})"
  return (checked, bad)

end HardwareFloatTest.A64.BFCvt
