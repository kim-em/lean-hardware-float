/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.A64HwDiff

open IEEEFloat

/-!
# The A64 environment, outcomes and the remaining API (part of block `a64-ref`)

Compiled checks, never faulted, of the parts of the A64 layer that the
driver's op table does not reach:

* the named float-to-integer instructions of the specification and the
  reference (`Spec.fcvtzs`, …, `Ref.fcvtpu`) against the driver's
  specification model (`EnvOps.toFixed`) and the compiled API
  (`F64.cvtzs32Env` and the rest), traps included;
* the 128-bit integer conversions `F32`/`F64.ofInt128Env`/`ofUInt128Env`
  against `EnvOps.scvtf`/`ucvtf` at width 128, in several environments and
  both trap implementations, and against `…With` where it applies;
* the FPCR fields (`Env.toFPCR`, `Env.ofFPCR?`, `Env.modelledMask`,
  `RMode.toNat`) on every modelled environment, and the FPSR flags
  (`fpsrOfFlags`, `flagsOfFPSR`, `IXC`) on every set of flags and the
  Arm ARM bit of each flag;
* `Outcome.result?` and `Outcome.fpsr` on compiled outcomes, against the
  driver's reply (`ofOutcome`);
* the alternative half-precision conversions `toAHP` and `fromAHPTop`
  against the compiled `F32`/`F64.toF16Env` and `F16.toF32Env`/`toF64Env`;
* the derived instances of `Env`, `RMode`, `TrapImpl` and `Outcome`.
-/

namespace HardwareFloatTest.A64.EnvCheck

open HardwareFloatTest AArch64Float

/-- The named float-to-integer instruction `mn` of the specification
(`spec = true`) or of the reference. -/
def namedFixed (spec : Bool) (mn : String) (f : Format) (env : Env) (w : Nat) (a : Bits f) :
    Option (BitVec w × Flags) :=
  match spec, mn with
  | true, "fcvtzs" => some (Spec.fcvtzs f env w a) | true, "fcvtzu" => some (Spec.fcvtzu f env w a)
  | true, "fcvtns" => some (Spec.fcvtns f env w a) | true, "fcvtnu" => some (Spec.fcvtnu f env w a)
  | true, "fcvtas" => some (Spec.fcvtas f env w a) | true, "fcvtau" => some (Spec.fcvtau f env w a)
  | true, "fcvtms" => some (Spec.fcvtms f env w a) | true, "fcvtmu" => some (Spec.fcvtmu f env w a)
  | true, "fcvtps" => some (Spec.fcvtps f env w a) | true, "fcvtpu" => some (Spec.fcvtpu f env w a)
  | false, "fcvtzs" => some (Ref.fcvtzs f env w a) | false, "fcvtzu" => some (Ref.fcvtzu f env w a)
  | false, "fcvtns" => some (Ref.fcvtns f env w a) | false, "fcvtnu" => some (Ref.fcvtnu f env w a)
  | false, "fcvtas" => some (Ref.fcvtas f env w a) | false, "fcvtau" => some (Ref.fcvtau f env w a)
  | false, "fcvtms" => some (Ref.fcvtms f env w a) | false, "fcvtmu" => some (Ref.fcvtmu f env w a)
  | false, "fcvtps" => some (Ref.fcvtps f env w a) | false, "fcvtpu" => some (Ref.fcvtpu f env w a)
  | _, _ => none

/-- FPCR settings for the conversion checks: FPCR = 0, the directed
modes, FZ, FZ16, the invalid trap, the inexact trap, and the input-denormal
trap under FZ. -/
def fixedFpcrs : List Nat := [0, 0x400000, 0x800000, 0xC00000, 0x1000000, 0x80000, 0x100, 0x1000,
  0x1008000]

/-- The named instructions on the corpus of each float-to-integer op, in
each of `fixedFpcrs` and with a nonzero starting FPSR: `Spec.fcvt…` and
`Ref.fcvt…` (through `finish`) against the specification model, and the
compiled API against it.  Returns (checked, failures). -/
def checkNamedFixed : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  for op in opTable.filter (toIntMns.contains ·.mn) do
    let f := match op.src with
      | .h => Format.binary16 | .s => Format.binary32 | _ => Format.binary64
    let w := if op.dst == .w then 32 else 64
    for fpcr in fixedFpcrs do
      let env := Env.ofFPCR (BitVec.ofNat 64 fpcr)
      for c in corpusCmdsA op fpcr do
        let c := { c with fpsrIn := 0x10 }
        let sp := specModel op c
        for spec in [true, false] do
          checked := checked + 1
          let got := (namedFixed spec op.mn f env w (bv f c.a)).map fun r =>
            (ofOutcome BitVec.toNat c.fpsrIn (finish {} env false r)).toExpect
          if sp.isNone || got != sp then
            bad := bad + 1
            if bad ≤ 5 then
              IO.println s!"FAIL a64-ref {if spec then "Spec" else "Ref"}.{op.mn} [{c.render}]: \
                spec model {sp}, named {got}"
        checked := checked + 1
        if ApiModel.model op c != sp then
          bad := bad + 1
          if bad ≤ 5 then IO.println s!"FAIL a64-ref api {op.name} [{c.render}]: spec model {sp}"
  return (checked, bad)

/-- 128-bit integer operands: zero, ±1, the extreme signed values,
`2^128 - 1` (which rounds to `2^128`, beyond binary32), and values needing
rounding in binary32 (`2^24 + 1`, a tie `2^25 + 2`) and binary64
(`2^53 + 1`, `2^105 + 2^52 + 1`). -/
def ints128 : List (BitVec 128) :=
  [0, 1, -1, 1 <<< 127, (1 <<< 127) - 1, -2, (1 <<< 24) + 1, (1 <<< 25) + 2, (1 <<< 53) + 1,
   (1 <<< 105) + (1 <<< 52) + 1, (1 <<< 64) - 1, 1 <<< 64, -(1 <<< 100) - 3,
   0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF, 0xFFFFFF80000000000000000000000000,
   0xFFFFFF7FFFFFFFFFFFFFFFFFFFFFFFFF]

/-- Environments for the 128-bit conversions: FPCR = 0, the directed modes,
flushing with the default NaN (neither applies), the inexact trap, and the
overflow and inexact traps. -/
def int128Envs : List Env :=
  [.default, { rmode := .rp }, { rmode := .rm }, { rmode := .rz }, { fz := true, dn := true },
   { ixe := true }, { ofe := true, ixe := true }]

def impls : List TrapImpl := [{}, { reportAll := true, writeUntrapped := false, restoreFPSR := false }]

/-- `F32`/`F64.ofInt128Env`/`ofUInt128Env` against `EnvOps.scvtf`/`ucvtf`
of the 128-bit operand, and in the environments without flushing or traps
against `ofInt128With`/`ofUInt128With` at the FPCR rounding mode.  Returns
(checked, failures). -/
def checkInt128 : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  for n in ints128 do
    for env in int128Envs do
      for impl in impls do
        let plain := env.traps == {}
        let cases : List (String × Outcome Nat × Outcome Nat × Option (Nat × Flags)) :=
          [("F32.ofInt128Env", (F32.ofInt128Env env n impl).map (·.toBits.toNat),
             (EnvOps.scvtf impl Format.binary32 env n).map BitVec.toNat,
             if plain then some ((F32.ofInt128With env.mode n).1.toBits.toNat,
               (F32.ofInt128With env.mode n).2) else none),
           ("F32.ofUInt128Env", (F32.ofUInt128Env env n impl).map (·.toBits.toNat),
             (EnvOps.ucvtf impl Format.binary32 env n).map BitVec.toNat,
             if plain then some ((F32.ofUInt128With env.mode n).1.toBits.toNat,
               (F32.ofUInt128With env.mode n).2) else none),
           ("F64.ofInt128Env", (F64.ofInt128Env env n impl).map (·.toBits.toNat),
             (EnvOps.scvtf impl Format.binary64 env n).map BitVec.toNat,
             if plain then some ((F64.ofInt128With env.mode n).1.toBits.toNat,
               (F64.ofInt128With env.mode n).2) else none),
           ("F64.ofUInt128Env", (F64.ofUInt128Env env n impl).map (·.toBits.toNat),
             (EnvOps.ucvtf impl Format.binary64 env n).map BitVec.toNat,
             if plain then some ((F64.ofUInt128With env.mode n).1.toBits.toNat,
               (F64.ofUInt128With env.mode n).2) else none)]
        for (name, got, want, w) in cases do
          checked := checked + 1
          let okWith := match w, got with
            | some (r, fl), .ok r' fl' => r == r' && fl == fl'
            | some _, .trap .. => false
            | none, _ => true
          if got != want || !okWith then
            bad := bad + 1
            if bad ≤ 5 then
              IO.println s!"FAIL a64-ref {name} {n.toHex} {repr env}: {repr got}, expected {repr want}"
  -- `2^128 - 1` to binary32 rounds to `2^128`: overflow to `+∞`, or the overflow trap
  let top : BitVec 128 := -1
  for (what, ok) in [
      ("ucvtf 2^128 - 1 to single overflows",
        F32.ofUInt128Env .default top == .ok (.ofBits 0x7F800000) { overflow := true, precision := true }),
      ("ucvtf 2^128 - 1 to single, OFE: trap, IXC written",
        F32.ofUInt128Env { ofe := true } top == .trap { overflow := true } { precision := true }),
      ("scvtf -1 to single is exact",
        F32.ofInt128Env .default top == .ok (.ofBits 0xBF800000) {}),
      ("ucvtf 2^128 - 1 to double rounds to 2^128, inexact",
        F64.ofUInt128Env .default top == .ok (.ofBits 0x47F0000000000000) { precision := true })] do
    checked := checked + 1
    if !ok then bad := bad + 1; IO.println s!"FAIL a64-ref int128: {what}"
  return (checked, bad)

/-- Every modelled environment (4 rounding modes and 10 Boolean fields). -/
def allEnvs : List Env := Id.run do
  let mut out := []
  for r in [RMode.rn, .rp, .rm, .rz] do
    for k in [0:1024] do
      let b (i : Nat) : Bool := (k >>> i) % 2 == 1
      out := { rmode := r, fz := b 0, fz16 := b 1, dn := b 2, ahp := b 3, ioe := b 4, dze := b 5,
               ofe := b 6, ufe := b 7, ixe := b 8, ide := b 9 } :: out
  return out

/-- Every set of the six flags. -/
def allFlags : List Flags :=
  (List.range 64).map fun k =>
    let b (i : Nat) : Bool := (k >>> i) % 2 == 1
    { invalid := b 0, divByZero := b 1, overflow := b 2, underflow := b 3, precision := b 4,
      denormal := b 5 }

/-- The FPCR and FPSR encodings: round trips, and each FPCR field against a
literal word of the Arm ARM layout.  Returns (checked, failures). -/
def checkBits : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let mut union : BitVec 64 := 0
  for env in allEnvs do
    checked := checked + 1
    let x := env.toFPCR
    union := union ||| x
    if Env.ofFPCR? x != some env || x &&& ~~~Env.modelledMask != 0 then
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"FAIL a64-ref FPCR round trip {repr env}: {x.toHex}"
  checked := checked + 1
  if union != Env.modelledMask then
    bad := bad + 1; IO.println s!"FAIL a64-ref modelledMask {Env.modelledMask.toHex}, fields {union.toHex}"
  -- every bit outside the model (`AH`, `FIZ`, `NEP` among them) is rejected,
  -- alone and with modelled bits
  for i in [0:64] do
    let bit : BitVec 64 := 1 <<< i
    if bit &&& Env.modelledMask == 0 then
      checked := checked + 2
      if Env.ofFPCR? bit != none || Env.ofFPCR? (bit ||| 0x1C00100) != none then
        bad := bad + 1; IO.println s!"FAIL a64-ref ofFPCR? accepts bit {i}"
  for (r, n) in [(RMode.rn, 0), (.rp, 1), (.rm, 2), (.rz, 3)] do
    checked := checked + 1
    if r.toNat != n || RMode.ofBits r.toNat != r || RMode.ofBits (r.toNat + 4) != r then
      bad := bad + 1; IO.println s!"FAIL a64-ref RMode.toNat {repr r}"
  -- the Arm ARM FPCR layout, one field at a time against a literal word
  let fields : List (String × Env × BitVec 64) :=
    [("AHP", { ahp := true }, 0x04000000), ("DN", { dn := true }, 0x02000000),
     ("FZ", { fz := true }, 0x01000000), ("RMode RP", { rmode := .rp }, 0x00400000),
     ("RMode RM", { rmode := .rm }, 0x00800000), ("RMode RZ", { rmode := .rz }, 0x00C00000),
     ("FZ16", { fz16 := true }, 0x00080000), ("IDE", { ide := true }, 0x00008000),
     ("IXE", { ixe := true }, 0x00001000), ("UFE", { ufe := true }, 0x00000800),
     ("OFE", { ofe := true }, 0x00000400), ("DZE", { dze := true }, 0x00000200),
     ("IOE", { ioe := true }, 0x00000100), ("all clear", {}, 0)]
  for (n, env, w) in fields do
    checked := checked + 2
    if env.toFPCR != w then
      bad := bad + 1; IO.println s!"FAIL a64-ref FPCR {n}: toFPCR {env.toFPCR.toHex}, Arm ARM {w.toHex}"
    if Env.ofFPCR? w != some env then
      bad := bad + 1; IO.println s!"FAIL a64-ref FPCR {n}: ofFPCR? {w.toHex}"
  for fl in allFlags do
    checked := checked + 1
    -- `QC` (bit 27) and `NZCV` (bits 28-31) are not flags
    if flagsOfFPSR (fpsrOfFlags fl) != fl || flagsOfFPSR (fpsrOfFlags fl ||| 0xF8000000) != fl ||
        fpsrOfFlags fl &&& ~~~0x9F != 0 then
      bad := bad + 1; IO.println s!"FAIL a64-ref FPSR round trip {repr fl}"
  let singles : List (String × Flags × Nat) :=
    [("IOC", { invalid := true }, 0x01), ("DZC", { divByZero := true }, 0x02),
     ("OFC", { overflow := true }, 0x04), ("UFC", { underflow := true }, 0x08),
     ("IXC", { precision := true }, 0x10), ("IDC", { denormal := true }, 0x80)]
  for (n, fl, b) in singles do
    checked := checked + 1
    if (fpsrOfFlags fl).toNat != b then bad := bad + 1; IO.println s!"FAIL a64-ref {n} = {b}"
  checked := checked + 1
  if IXC != (fpsrOfFlags { precision := true }).toNat then
    bad := bad + 1; IO.println "FAIL a64-ref IXC"
  return (checked, bad)

/-- `Outcome.result?` and `Outcome.fpsr` on the outcomes of `fadd` and
`fdiv` (binary32) over the corpus in the trap environments, against the
driver's reply of the same outcome; and known answers.  Returns (checked,
failures). -/
def checkOutcome : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let xs := corpusA .s
  for (_, fpcr) in trapEnvs ++ [("", 0), ("", 0x1000000)] do
    let env := Env.ofFPCR (BitVec.ofNat 64 fpcr)
    for a in xs do
      for b in xs do
        for impl in impls do
          let x : F32 := .ofBits (BitVec.ofNat 32 a)
          let y : F32 := .ofBits (BitVec.ofNat 32 b)
          for o in [F32.addEnv env x y impl, F32.divEnv env x y impl] do
            checked := checked + 1
            let fpsrIn : Flags := { underflow := true }
            let rep := ofOutcome (·.toBits.toNat) (fpsrOfFlags fpsrIn).toNat o
            let ok := match rep with
              | .ok r s => o.result?.map (·.toBits.toNat) == some r && (fpsrOfFlags (o.fpsr fpsrIn)).toNat == s
              | .trap _ s => o.result?.isNone && (fpsrOfFlags (o.fpsr fpsrIn)).toNat == s
            if !ok then
              bad := bad + 1
              if bad ≤ 5 then IO.println s!"FAIL a64-ref Outcome.result?/fpsr {repr o}"
  -- `max · 2` under OFE: a trap, no result; the inexact flag (not enabled) is written
  let big : F32 := .ofBits 0x7F7FFFFF
  let two : F32 := .ofBits 0x40000000
  let t := F32.mulEnv { ofe := true } big two
  let o := F32.addEnv .default (.ofBits 0x3F800000) (.ofBits 0x30800000)
  for (what, ok) in [("trap: no result", t.result?.isNone),
      ("trap: FPSR gains IXC only", t.fpsr { invalid := true } == { invalid := true, precision := true }),
      ("1 + 2^-30: result 1", o.result? == some (.ofBits 0x3F800000)),
      ("1 + 2^-30: FPSR gains IXC", o.fpsr {} == { precision := true })] do
    checked := checked + 1
    if !ok then bad := bad + 1; IO.println s!"FAIL a64-ref Outcome: {what}"
  return (checked, bad)

/-- Environments with `AHP` set: FPCR = 0 otherwise, the directed modes,
`FZ`, `DN`, `FZ16`. -/
def ahpEnvs : List Env :=
  [{ ahp := true }, { ahp := true, rmode := .rp }, { ahp := true, rmode := .rz },
   { ahp := true, rmode := .rm, fz := true }, { ahp := true, dn := true },
   { ahp := true, fz16 := true }]

/-- `toAHP` against `F32`/`F64.toF16Env` on the corpus of each source
format, and `fromAHPTop` against `F16.toF32Env`/`toF64Env` on every half
with exponent field 31, in each of `ahpEnvs` (no traps).  Returns
(checked, failures). -/
def checkAHP : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  for env in ahpEnvs do
    for a in corpusA .s do
      checked := checked + 1
      let x : Bits Format.binary32 := BitVec.ofNat 32 a
      let want := toAHP env env.mode Format.binary32 Format.binary16 x
      if (F32.toF16Env env (.ofBits x)).map F16.toBits != .ok want.1 want.2 then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"FAIL a64-ref toAHP single {x.toHex} {repr env}"
    for a in corpusA .d do
      checked := checked + 1
      let x : Bits Format.binary64 := BitVec.ofNat 64 a
      let want := toAHP env env.mode Format.binary64 Format.binary16 x
      if (F64.toF16Env env (.ofBits x)).map F16.toBits != .ok want.1 want.2 then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"FAIL a64-ref toAHP double {x.toHex} {repr env}"
    for s in [false, true] do
      for m in [0:1024] do
        checked := checked + 2
        let h : F16 := .ofBits (BitVec.ofNat 16 ((if s then 0x8000 else 0) + 0x7C00 + m))
        let w32 := fromAHPTop env env.mode Format.binary32 s m
        let w64 := fromAHPTop env env.mode Format.binary64 s m
        if (F16.toF32Env env h).map F32.toBits != .ok w32.1 w32.2 ||
            (F16.toF64Env env h).map F64.toBits != .ok w64.1 w64.2 then
          bad := bad + 1
          if bad ≤ 5 then IO.println s!"FAIL a64-ref fromAHPTop {h.toBits.toHex} {repr env}"
  -- the largest AHP half `0x7FFF` is `131008`, exact
  checked := checked + 1
  if fromAHPTop {} .nearestEven Format.binary32 false 0x3FF != (0x47FFE000, {}) then
    bad := bad + 1; IO.println "FAIL a64-ref fromAHPTop 0x7FFF"
  return (checked, bad)

/-- `s` without whitespace (a `repr` may break lines). -/
def squash (s : String) : String := String.ofList (s.toList.filter (!·.isWhitespace))

/-- The derived instances of `Env`, `RMode`, `TrapImpl` and `Outcome`, and
the format constants of the API namespaces.  Returns (checked, failures). -/
def checkInstances : IO (Nat × Nat) := do
  let allImpls : List TrapImpl := Id.run do
    let mut l := []
    for a in [false, true] do
      for b in [false, true] do
        for c in [false, true] do
          l := { reportAll := a, writeUntrapped := b, restoreFPSR := c } :: l
    return l
  let mut checked := 0
  let mut bad := 0
  for i in allImpls do
    for j in allImpls do
      checked := checked + 1
      let same := i.reportAll == j.reportAll && i.writeUntrapped == j.writeUntrapped &&
        i.restoreFPSR == j.restoreFPSR
      if decide (i = j) != same then bad := bad + 1; IO.println s!"FAIL a64-ref TrapImpl = {repr i} {repr j}"
  let cases : List (String × Bool) := [
    ("default Env is FPCR = 0", (default : Env) == Env.default && (default : Env).toFPCR == 0),
    ("default RMode is rn", (default : RMode) == .rn),
    ("default TrapImpl", (default : TrapImpl) == {}),
    ("default Outcome", (default : Outcome Nat) == .trap {} {}),
    ("repr TrapImpl", squash (reprStr ({} : TrapImpl)) ==
      "{reportAll:=false,writeUntrapped:=true,restoreFPSR:=true}"),
    ("repr Env", squash (reprStr ({ rmode := .rz, ahp := true } : Env)) ==
      "{rmode:=AArch64Float.RMode.rz,fz:=false,fz16:=false,dn:=false,ahp:=true,ioe:=false,\
        dze:=false,ofe:=false,ufe:=false,ixe:=false,ide:=false}"),
    ("repr Outcome.ok", squash (reprStr (Outcome.ok (3 : Nat) {})) ==
      "AArch64Float.Outcome.ok3" ++ squash (reprStr ({} : Flags))),
    ("repr Outcome.trap", squash (reprStr (Outcome.trap { invalid := true } {} : Outcome Nat)) ==
      "AArch64Float.Outcome.trap" ++ squash (reprStr ({ invalid := true } : Flags)) ++
        squash (reprStr ({} : Flags))),
    ("F16.fmt", F16.fmt == Format.binary16 && F32.fmt == Format.binary32 &&
      F64.fmt == Format.binary64)]
  for (what, ok) in cases do
    checked := checked + 1
    if !ok then bad := bad + 1; IO.println s!"FAIL a64-ref instance: {what}"
  return (checked, bad)

/-- The checks of this module.  Returns (checked, failures). -/
def check (quiet : Bool) : IO (Nat × Nat) := do
  let parts : List (String × IO (Nat × Nat)) :=
    [("named fcvt (Spec, Ref) and the API conversions", checkNamedFixed),
     ("128-bit integer conversions", checkInt128), ("FPCR and FPSR encodings", checkBits),
     ("Outcome.result? and Outcome.fpsr", checkOutcome), ("toAHP and fromAHPTop", checkAHP),
     ("derived instances", checkInstances)]
  let mut checked := 0
  let mut bad := 0
  for (name, act) in parts do
    let (c, b) ← act
    checked := checked + c
    bad := bad + b
    if !quiet || b != 0 then IO.println s!"  A64 {name}: {c} checked, {b} failures"
  return (checked, bad)

end HardwareFloatTest.A64.EnvCheck
