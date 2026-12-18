/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float
import HardwareFloatTest.TinyTest
import HardwareFloatTest.A64TinyOracle

open IEEEFloat

/-!
# Exhaustive tests of the A64 specification on tiny formats

Every operand (pair, triple) of the tiny formats of `HardwareFloatTest.Tiny`, in
each of the four FPCR rounding modes and under several FPCR settings
(`FZ`, `DN`, `UFE` and combinations), compared with the independent oracle
`HardwareFloatTest.Tiny.A64`: result bits (NaN payloads and zero signs
included), `NZCV`, integer results and all six FPSR flags.  The blocks are
named `a64-<op>` (for `--only`); fault variants (`--fault`) apply as in the
x86 tiny tests.
-/

-- `rm` names a rounding-mode setting here, not the constructor `RMode.rm`.
set_option linter.constructorNameAsVariable false

namespace HardwareFloatTest.Tiny.A64Test

open IEEEFloat AArch64Float
open HardwareFloatTest.Tiny

/-- The FPCR rounding modes. -/
def rmodes : List RMode := [.rn, .rp, .rm, .rz]

/-- FPCR settings: name and oracle controls.
`FZ` and `DN` alone are not separate settings (for time): `DN` changes only
NaN results and `FZ` only subnormal operands and tiny results, and `UFE`
changes nothing that `FZ` flushes, so `FZ+DN+UFE` exercises each of them;
`UFE` alone covers exact tiny results without flushing. -/
def settings : List (String × A64.Ctl) :=
  [("fpcr=0", {}), ("UFE", { ufe := true }), ("FZ+DN+UFE", { fz := true, dn := true, ufe := true })]

/-- The smaller formats get every setting; the 256-encoding formats get
`fpcr=0` and `FZ+DN+UFE`. -/
def settingsFor (t : TFmt) : List (String × A64.Ctl) :=
  if t.width ≤ 6 then settings else settings.filter fun (n, _) => n == "fpcr=0" || n == "FZ+DN+UFE"

def envOf (rm : RMode) (c : A64.Ctl) : Env := { rmode := rm, fz := c.fz, dn := c.dn, ufe := c.ufe }

def outA {α : Type} (toNat : α → Nat) (r : α × Flags) : Res := ⟨toNat r.1, (fpsrOfFlags r.2).toNat⟩

def outF {f : Format} (r : Bits f × Flags) : Res := outA BitVec.toNat r

def descrA (name : String) (t : TFmt) (rm : RMode) (s : String) (ops : List Nat) : String :=
  s!"{name} {t} {repr rm} {s} {" ".intercalate (ops.map (hexOp t))}"

def binA (T : Tables) (name : String) (kind : OutKind)
    (spec : Env → Bits T.t.fmt → Bits T.t.fmt → Res)
    (oracle : A64.Ctl → RoundingMode → Nat → Nat → Except String Res) : M Unit :=
  block s!"a64-{name}" (toString T.t) do
    let t := T.t
    for (sn, c) in settingsFor t do
      for rm in rmodes do
        let env := envOf rm c
        for a in [0:t.count] do
          for b in [0:t.count] do
            check kind t [a, b] (fun | [x, y] => spec env (sb t x) (sb t y) | _ => default)
              (oracle c rm.toMode a b) (fun _ => descrA name t rm sn [a, b])

def unA (T : Tables) (name : String) (kind : OutKind) (spec : Env → Bits T.t.fmt → Res)
    (oracle : A64.Ctl → RoundingMode → Nat → Except String Res) : M Unit :=
  block s!"a64-{name}" (toString T.t) do
    let t := T.t
    for (sn, c) in settingsFor t do
      for rm in rmodes do
        let env := envOf rm c
        for a in [0:t.count] do
          check kind t [a] (fun | [x] => spec env (sb t x) | _ => default)
            (oracle c rm.toMode a) (fun _ => descrA name t rm sn [a])

/-- Every triple, in the given (setting, mode) pairs. -/
def fusedA (T : Tables) (name : String) (runs : List ((String × A64.Ctl) × RMode))
    (spec : Env → Bits T.t.fmt → Bits T.t.fmt → Bits T.t.fmt → Bits T.t.fmt × Flags)
    (oracle : A64.Ctl → RoundingMode → Nat → Nat → Nat → Except String Res) : M Unit :=
  block s!"a64-{name}" (toString T.t) do
    let t := T.t
    for ((sn, c), rm) in runs do
      let env := envOf rm c
      for x in [0:t.count] do
        for y in [0:t.count] do
          for z in [0:t.count] do
            check (.float t) t [x, y, z]
              (fun | [a, b, d] => outF (spec env (sb t a) (sb t b) (sb t d)) | _ => default)
              (oracle c rm.toMode x y z) (fun _ => descrA name t rm sn [x, y, z])

/-- The members of the grouped block `group` that the selection asks for:
all of them if the group is selected (or there is no selection), else the
named ones. -/
def selectedIn (group : String) (names : List String) : M (List String) := do
  match (← read).only with
  | none => return names
  | some l => return if l.contains group then names else names.filter l.contains

/-- The float-to-integer conversions: mnemonic, rounding, signedness. -/
def toFixedForms : List (String × RoundingMode × Bool) :=
  [("fcvtzs", .towardZero, true), ("fcvtzu", .towardZero, false),
   ("fcvtns", .nearestEven, true), ("fcvtnu", .nearestEven, false),
   ("fcvtas", .nearestAway, true), ("fcvtau", .nearestAway, false),
   ("fcvtms", .down, true), ("fcvtmu", .down, false),
   ("fcvtps", .up, true), ("fcvtpu", .up, false)]

/-- Block `a64-toFixed`; each conversion is selectable by its mnemonic
(`--only a64-fcvtzs`). -/
def toFixedA (T : Tables) : M Unit := do
  let sel ← selectedIn "a64-toFixed" (toFixedForms.map fun (mn, _) => s!"a64-{mn}")
  if sel.isEmpty then return
  withReader (fun c => { c with only := none }) <| block "a64-toFixed" (toString T.t) do
    let t := T.t
    for (sn, c) in settingsFor t do
      let env := envOf .rn c
      for (mn, rm, signed) in toFixedForms do
        if sel.contains s!"a64-{mn}" then
          for w in [3, 4, 8] do
            for a in [0:t.count] do
              check .int t [a]
                (fun | [x] => outA BitVec.toNat (Spec.toFixed t.fmt env rm signed w (sb t x))
                     | _ => default)
                (return A64.toFixed T c rm signed w a)
                (fun _ => s!"a64-{mn} {t} w={w} {sn} {hexOp t a}")

/-- Block `a64-ofInt`; `--only a64-scvtf` or `a64-ucvtf` selects one. -/
def ofIntA (T : Tables) : M Unit := do
  let sel ← selectedIn "a64-ofInt" ["a64-scvtf", "a64-ucvtf"]
  if sel.isEmpty then return
  withReader (fun c => { c with only := none }) <| block "a64-ofInt" (toString T.t) do
    let t := T.t
    for (sn, c) in settingsFor t do
      for rm in rmodes do
        let env := envOf rm c
        for i in [0:601] do
          let n : Int := (i : Int) - 300
          let x : BitVec 16 := BitVec.ofInt 16 n
          if sel.contains "a64-scvtf" then
            check (.float t) t []
              (fun _ => outF (Spec.scvtf t.fmt env x))
              (A64.ofInt T c rm.toMode n) (fun _ => s!"a64-scvtf {t} {repr rm} {sn} {n}")
          if sel.contains "a64-ucvtf" then
            check (.float t) t []
              (fun _ => outF (Spec.ucvtf t.fmt env (BitVec.ofNat 10 i)))
              (A64.ofInt T c rm.toMode i) (fun _ => s!"a64-ucvtf {t} {repr rm} {sn} {i}")

def convertA (S : TFmt) (D : Tables) : M Unit :=
  block "a64-fcvt" s!"{S}->{D.t}" do
    for (sn, c) in settings do
      for rm in rmodes do
        let env := envOf rm c
        for a in [0:S.count] do
          check (.float D.t) S [a]
            (fun | [x] => outF (Spec.fcvt env S.fmt D.t.fmt (sb S x)) | _ => default)
            (A64.convert S D c rm.toMode a) (fun _ => descrA s!"fcvt->{D.t}" S rm sn [a])

def testFormat (T : Tables) : M Unit := do
  let f := T.t.fmt
  binA T "fadd" (.float T.t) (fun e a b => outF (Spec.fadd f e a b)) (fun c rm => A64.add T c rm)
  binA T "fsub" (.float T.t) (fun e a b => outF (Spec.fsub f e a b)) (fun c rm => A64.sub T c rm)
  binA T "fmul" (.float T.t) (fun e a b => outF (Spec.fmul f e a b)) (fun c rm => A64.mul T c rm)
  binA T "fdiv" (.float T.t) (fun e a b => outF (Spec.fdiv f e a b)) (fun c rm => A64.div T c rm)
  binA T "fnmul" (.float T.t) (fun e a b => outF (Spec.fnmul f e a b)) (fun c rm => A64.nmul T c rm)
  binA T "fmin" (.float T.t) (fun e a b => outF (Spec.fmin f e a b))
    (fun c rm => A64.minMax T c rm false)
  binA T "fmax" (.float T.t) (fun e a b => outF (Spec.fmax f e a b))
    (fun c rm => A64.minMax T c rm true)
  binA T "fminnm" (.float T.t) (fun e a b => outF (Spec.fminnm f e a b))
    (fun c rm => A64.minMaxNum T c rm false)
  binA T "fmaxnm" (.float T.t) (fun e a b => outF (Spec.fmaxnm f e a b))
    (fun c rm => A64.minMaxNum T c rm true)
  binA T "fcmp" .cmp (fun e a b => outA BitVec.toNat (Spec.fcmp f e a b))
    (fun c _ a b => return A64.compare T c false a b)
  binA T "fcmpe" .cmp (fun e a b => outA BitVec.toNat (Spec.fcmpe f e a b))
    (fun c _ a b => return A64.compare T c true a b)
  let pred (sig : Bool) (p : Nat → Bool) (c : A64.Ctl) (a b : Nat) : Res :=
    let r := A64.compare T c sig a b; ⟨if p r.bits.toNat then 1 else 0, r.flags⟩
  let outB (r : Bool × Flags) : Res := outA (fun b : Bool => if b then 1 else 0) r
  binA T "eq" .int (fun e a b => outB (IEEEFloat.Spec.eq (aarch64Policy e) f a b)) (fun c _ a b => return pred false (· == 6) c a b)
  binA T "lt" .int (fun e a b => outB (IEEEFloat.Spec.lt (aarch64Policy e) f a b)) (fun c _ a b => return pred true (· == 8) c a b)
  binA T "le" .int (fun e a b => outB (IEEEFloat.Spec.le (aarch64Policy e) f a b))
    (fun c _ a b => return pred true (fun n => n == 8 || n == 6) c a b)
  binA T "unordered" .int (fun e a b => outB (IEEEFloat.Spec.unordered (aarch64Policy e) f a b))
    (fun c _ a b => return pred false (· == 3) c a b)
  unA T "fsqrt" (.float T.t) (fun e a => outF (Spec.fsqrt f e a)) (fun c rm => A64.sqrt T c rm)
  unA T "fneg" (.float T.t) (fun _ a => ⟨(Spec.fneg f a).toNat, 0⟩)
    (fun _ _ a => return ⟨T.t.flipSign a, 0⟩)
  unA T "fabs" (.float T.t) (fun _ a => ⟨(Spec.fabs f a).toNat, 0⟩)
    (fun _ _ a => return ⟨T.t.clearSign a, 0⟩)
  toFixedA T
  ofIntA T

def fpcr0 : String × A64.Ctl := ("fpcr=0", {})
def allOn : String × A64.Ctl := ("FZ+DN+UFE", { fz := true, dn := true, ufe := true })

/-- The fused instructions, on `(3,3)` and `(2,3)` (not `(2,4)`, for time).
On `(3,3)`: all four forms, every triple, in all four modes with `fpcr=0`.
On `(2,3)`: all four forms, every mode, with `FZ+DN+UFE`. -/
def testFused (T : Tables) : M Unit := do
  let f := T.t.fmt
  let all4 (runs : List ((String × A64.Ctl) × RMode)) : M Unit := do
    fusedA T "fmadd" runs (Spec.fmadd f) (fun c rm => A64.fmadd T c rm)
    fusedA T "fmsub" runs (Spec.fmsub f) (fun c rm => A64.fmsub T c rm)
    fusedA T "fnmadd" runs (Spec.fnmadd f) (fun c rm => A64.fnmadd T c rm)
    fusedA T "fnmsub" runs (Spec.fnmsub f) (fun c rm => A64.fnmsub T c rm)
  if T.t == ⟨3, 3⟩ then all4 (rmodes.map (fpcr0, ·))
  else if T.t == ⟨2, 3⟩ then all4 (rmodes.map (allOn, ·))
  else pure ()

/-- Is `name` a selector of a block of this module (`a64-fadd`, …), rather
than of another A64 block or of the whole (`a64-tiny`)? -/
def isInner (name : String) : Bool :=
  name.startsWith "a64-" && !["a64-tiny", "a64-kat", "a64-examples", "a64-traps", "a64-ref"].contains name

/-- Should `a64-tiny` run under the selection `only`? -/
def selected (only : Option (List String)) : Bool :=
  match only with
  | none => true
  | some l => l.contains "a64-tiny" || l.any isInner

/-- All the A64 tiny-format blocks, for `Tiny.run`'s `extra` list (each
returns its numbers of checks and failures). -/
def run (cfg : Cfg) : IO (Nat × Nat) := do
  -- selected as a whole (`--only a64-tiny`): every block; otherwise the
  -- inner selectors (`--only a64-fcmp,a64-fmadd`) choose blocks
  let cfg := match cfg.only with
    | some l => if l.contains "a64-tiny" then { cfg with only := none } else cfg
    | none => cfg
  -- results carry FPSR flags: the flag fault flips IXC
  let cfg := { cfg with flagMask := AArch64Float.IXC }
  let tables := formats.map mkTables
  let prog : M Unit := do
    IO.println "A64 tiny formats"
    for T in tables do
      testFormat T
      if cfg.a64Fused && fmaFormats.contains T.t then testFused T
    for S in formats do
      for D in tables do
        convertA S D
  let ((), st) ← (prog.run cfg).run {}
  return (st.checked, st.failures)

end HardwareFloatTest.Tiny.A64Test
