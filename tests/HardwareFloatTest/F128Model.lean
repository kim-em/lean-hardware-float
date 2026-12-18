/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float
import HardwareFloatTest.Hex

open IEEEFloat

/-!
# binary128: the operations of the oracle and the models under test

The operations of `tests/f128/f128_oracle.c`, each with its
operand and result kinds, and two models of them:

* `api`: the public `AArch64Float.F128` functions on `IEEEFloat.F128`
  (`addWith`, …, `truncInt32With`, …), which are what downstream code
  compiles to;
* `spec`: the generic specification `IEEEFloat.Spec` at `Format.binary128`
  under `f128Policy` (`f128SqrtPolicy` for `sqrt`), called directly.

An outcome is a result (its bits, at the result width; a comparison is 0
or 1) and the flags in the oracle's encoding: 1 invalid, 2 input denormal
(A64 `FPSR.IDC`), 4 divide-by-zero, 8 overflow, 16 underflow, 32 inexact.
`F128Fault` perturbs a model's outcomes; the harnesses `f128diff`,
`f128-obs` and `f128-kat` must report each perturbation.

The test files are not modules: they import the non-module test support
(`HardwareFloatTest.Hex`, `HardwareFloatTest.Rng`, `HardwareFloatTest.Process`).
-/

namespace HardwareFloatTest.F128

open AArch64Float

/-! ## Operations -/

/-- The kind of an operand or of a result. -/
inductive Kind where
  /-- A float of `w` bits (16, 32, 64 or 128). -/
  | float (w : Nat)
  /-- An integer of `w` bits, two's complement if `signed`. -/
  | int (signed : Bool) (w : Nat)
  /-- A comparison result, 0 or 1. -/
  | bool
deriving DecidableEq, Repr, Inhabited

def Kind.width : Kind → Nat
  | .float w => w | .int _ w => w | .bool => 1

/-- Hexadecimal digits the oracle prints for a result of this kind. -/
def Kind.digits (k : Kind) : Nat := if k.width ≤ 1 then 1 else (k.width + 3) / 4

/-- An operation of the oracle: its name, the number of operands it reads,
the kind of its first operand (the others are binary128) and of its
result, and whether the rounding mode can change it. -/
structure Op where
  name : String
  arity : Nat
  src : Kind := .float 128
  dst : Kind := .float 128
  rounds : Bool := true
deriving Repr, Inhabited

def cmpNames : List String :=
  ["eq", "ne", "lt", "le", "gt", "ge", "isless", "islessequal", "isgreater",
   "isgreaterequal", "islessgreater", "unord"]

/-- Every operation of the oracle, in its order. -/
def ops : List Op :=
  [ { name := "add", arity := 2 }, { name := "sub", arity := 2 }, { name := "mul", arity := 2 },
    { name := "div", arity := 2 }, { name := "sqrt", arity := 1 }, { name := "fma", arity := 3 } ] ++
  cmpNames.map (fun n => { name := n, arity := 2, dst := .bool, rounds := false }) ++
  [16, 32, 64].map (fun w => { name := s!"tof{w}", arity := 1, dst := .float w }) ++
  [16, 32, 64].map (fun w => { name := s!"fromf{w}", arity := 1, src := .float w, rounds := false }) ++
  [(true, "i"), (false, "u")].flatMap (fun (s, c) => [32, 64, 128].map fun w =>
    { name := s!"to{c}{w}", arity := 1, dst := .int s w, rounds := false }) ++
  [(true, "i"), (false, "u")].flatMap (fun (s, c) => [32, 64, 128].map fun w =>
    { name := s!"from{c}{w}", arity := 1, src := .int s w, rounds := w == 128 })

def Op.byName? (n : String) : Option Op := ops.find? (·.name == n)

/-! ## Float fields at the widths of the oracle -/

/-- Exponent and fraction field widths of a float of `w` bits. -/
def fields (w : Nat) : Nat × Nat :=
  match w with
  | 16 => (5, 10) | 32 => (8, 23) | 64 => (11, 52) | _ => (15, 112)

def expField (w x : Nat) : Nat := (x / 2 ^ (fields w).2) % 2 ^ (fields w).1
def fracField (w x : Nat) : Nat := x % 2 ^ (fields w).2
def isNaNw (w x : Nat) : Bool := expField w x == 2 ^ (fields w).1 - 1 && fracField w x != 0
def isZerow (w x : Nat) : Bool := x % 2 ^ (w - 1) == 0
def isFiniteNonzerow (w x : Nat) : Bool := expField w x != 2 ^ (fields w).1 - 1 && !isZerow w x
def signBitw (w : Nat) : Nat := 2 ^ (w - 1)

/-! ## Outcomes -/

/-- A result and its flags (oracle encoding). -/
structure Out where
  res : Nat
  flags : Nat
deriving DecidableEq, Repr, Inhabited, BEq

def flagsNat (fl : Flags) : Nat :=
  (if fl.invalid then 1 else 0) + (if fl.denormal then 2 else 0) +
  (if fl.divByZero then 4 else 0) + (if fl.overflow then 8 else 0) +
  (if fl.underflow then 16 else 0) + (if fl.precision then 32 else 0)

def outBV {w : Nat} (r : BitVec w × Flags) : Out := ⟨r.1.toNat, flagsNat r.2⟩
def outQ (r : IEEEFloat.F128 × Flags) : Out := ⟨r.1.toBits.toNat, flagsNat r.2⟩
def outD (r : IEEEFloat.F64 × Flags) : Out := ⟨r.1.toBits.toNat, flagsNat r.2⟩
def outS (r : IEEEFloat.F32 × Flags) : Out := ⟨r.1.toBits.toNat, flagsNat r.2⟩
def outH (r : IEEEFloat.F16 × Flags) : Out := ⟨r.1.toBits.toNat, flagsNat r.2⟩
def outB (r : Bool × Flags) : Out := ⟨if r.1 then 1 else 0, flagsNat r.2⟩

/-- `R <hex> <flags>`, as the oracle prints it. -/
def Out.render (k : Kind) (o : Out) : String := s!"R {toHex o.res k.digits} {toHex o.flags}"

/-- Parse an `R <hex> <flags>` reply. -/
def Out.parse? (line : String) : Option Out :=
  match line.splitOn " " with
  | ["R", r, f] => do pure ⟨← ofHex? r, ← ofHex? f⟩
  | _ => none

/-! ## Rounding modes and the environment -/

/-- The oracle's rounding-mode names and the FPCR `RMode` of each. -/
def modes : List (String × RMode) := [("rne", .rn), ("rdn", .rm), ("rup", .rp), ("rtz", .rz)]

def rmodeOf (s : String) : RMode := ((modes.find? (·.1 == s)).map (·.2)).getD .rn

/-- The FPCR: the rounding mode and the extra bits `fpcr` (`FZ`, bit 24;
`DN`, bit 25), which the routines ignore. -/
def envOf (rm : String) (fpcr : Nat) : Env :=
  { Env.ofFPCR (BitVec.ofNat 64 fpcr) with rmode := rmodeOf rm }

/-! ## The models -/

inductive Model where
  | api | spec
deriving DecidableEq, Repr, Inhabited

def Model.name : Model → String | .api => "api" | .spec => "spec"
def Model.ofString? : String → Option Model
  | "api" => some .api | "spec" => some .spec | _ => none

def b128 (x : Nat) : IEEEFloat.F128 := .ofBits (BitVec.ofNat 128 x)

/-- The quiet comparison predicates from the four-way comparison. -/
def quietPred (n : String) (c : Spec.Cmp) : Bool :=
  match n with
  | "isless" => c == .lt
  | "islessequal" => c == .lt || c == .eq
  | "isgreater" => c == .gt
  | "isgreaterequal" => c == .gt || c == .eq
  | "islessgreater" => c == .lt || c == .gt
  | _ => false

def intOf (signed : Bool) (w x : Nat) : Int :=
  if signed && x ≥ 2 ^ (w - 1) then (x : Int) - 2 ^ w else x

/-- The public API, `AArch64Float.F128`. -/
def evalApi (op : String) (env : Env) (a b c : Nat) : Option Out :=
  let x := b128 a
  let y := b128 b
  let rm := env.mode
  match op with
  | "add" => outQ (F128.addWith rm x y)
  | "sub" => outQ (F128.subWith rm x y)
  | "mul" => outQ (F128.mulWith rm x y)
  | "div" => outQ (F128.divWith rm x y)
  | "sqrt" => outQ (F128.sqrtWith rm x)
  | "fma" => outQ (F128.fmaWith rm x y (b128 c))
  | "eq" => outB (F128.eqWith x y)
  | "ne" => let (r, fl) := F128.eqWith x y; outB (!r, fl)
  | "lt" => outB (F128.ltWith x y)
  | "le" => outB (F128.leWith x y)
  | "gt" => outB (F128.ltWith y x)
  | "ge" => outB (F128.leWith y x)
  | "unord" => outB (F128.unorderedWith x y)
  -- IEEE compareSignalingEqual (TestFloat's `f128_eq_signaling`; not an oracle op)
  | "eqsig" => let (r, fl) := F128.compareWith true x y; outB (r == .eq, fl)
  | "isless" | "islessequal" | "isgreater" | "isgreaterequal" | "islessgreater" =>
    let (r, fl) := F128.compareWith false x y; outB (quietPred op r, fl)
  | "tof16" => outH (F128.toF16With rm x)
  | "tof32" => outS (F128.toF32With rm x)
  | "tof64" => outD (F128.toF64With rm x)
  | "fromf16" => outQ (F128.ofF16With (.ofBits (BitVec.ofNat 16 a)))
  | "fromf32" => outQ (F128.ofF32With (.ofBits (BitVec.ofNat 32 a)))
  | "fromf64" => outQ (F128.ofF64With (.ofBits (BitVec.ofNat 64 a)))
  | "toi32" => let r := F128.truncInt32With x; outBV (r.1.toBitVec, r.2)
  | "toi64" => let r := F128.truncInt64With x; outBV (r.1.toBitVec, r.2)
  | "toi128" => outBV (F128.truncInt128With x)
  | "tou32" => let r := F128.truncUInt32With x; outBV (r.1.toBitVec, r.2)
  | "tou64" => let r := F128.truncUInt64With x; outBV (r.1.toBitVec, r.2)
  | "tou128" => outBV (F128.truncUInt128With x)
  | "fromi32" => outQ (F128.ofInt32With (Int32.ofBitVec (BitVec.ofNat 32 a)))
  | "fromi64" => outQ (F128.ofInt64With (Int64.ofBitVec (BitVec.ofNat 64 a)))
  | "fromi128" => outQ (F128.ofInt128With rm (BitVec.ofNat 128 a))
  | "fromu32" => outQ (F128.ofUInt32With (UInt32.ofNat a))
  | "fromu64" => outQ (F128.ofUInt64With (UInt64.ofNat a))
  | "fromu128" => outQ (F128.ofUInt128With rm (BitVec.ofNat 128 a))
  | _ => none

/-- The generic specification under the binary128 policy, called directly
(only the rounding mode of `env` is read). -/
def evalSpec (op : String) (env : Env) (a b c : Nat) : Option Out :=
  let P := F128.f128Policy
  let f := Format.binary128
  let rm := env.mode
  let x : Bits f := BitVec.ofNat 128 a
  let y : Bits f := BitVec.ofNat 128 b
  let conv (g : Format) : Out :=
    if op.startsWith "to" then outBV (Spec.convert P rm f g x)
    else outBV (Spec.convert P rm g f (BitVec.ofNat g.width a))
  let toI (s : Bool) (w : Nat) : Out := outBV (Spec.toInt P f .towardZero s w x)
  let ofI (s : Bool) (w : Nat) : Out := outBV (Spec.ofInt P f rm (intOf s w a))
  match op with
  | "add" => outBV (Spec.add P f rm x y)
  | "sub" => outBV (Spec.sub P f rm x y)
  | "mul" => outBV (Spec.mul P f rm x y)
  | "div" => outBV (Spec.div P f rm x y)
  | "sqrt" => outBV (Spec.sqrt F128.f128SqrtPolicy f rm x)
  | "fma" => outBV (Spec.fma P f rm x y (BitVec.ofNat 128 c))
  | "eq" => outB (Spec.eq P f x y)
  | "ne" => let (r, fl) := Spec.eq P f x y; outB (!r, fl)
  | "lt" => outB (Spec.lt P f x y)
  | "le" => outB (Spec.le P f x y)
  | "gt" => outB (Spec.lt P f y x)
  | "ge" => outB (Spec.le P f y x)
  | "unord" => outB (Spec.unordered P f x y)
  | "eqsig" => let (r, fl) := Spec.compare P f true x y; outB (r == .eq, fl)
  | "isless" | "islessequal" | "isgreater" | "isgreaterequal" | "islessgreater" =>
    let (r, fl) := Spec.compare P f false x y; outB (quietPred op r, fl)
  | "tof16" | "fromf16" => conv Format.binary16
  | "tof32" | "fromf32" => conv Format.binary32
  | "tof64" | "fromf64" => conv Format.binary64
  | "toi32" => toI true 32 | "toi64" => toI true 64 | "toi128" => toI true 128
  | "tou32" => toI false 32 | "tou64" => toI false 64 | "tou128" => toI false 128
  | "fromi32" => ofI true 32 | "fromi64" => ofI true 64 | "fromi128" => ofI true 128
  | "fromu32" => ofI false 32 | "fromu64" => ofI false 64 | "fromu128" => ofI false 128
  | _ => none

def Model.eval (m : Model) (op : String) (env : Env) (a b c : Nat) : Option Out :=
  match m with
  | .api => evalApi op env a b c
  | .spec => evalSpec op env a b c

/-! ## Fault injection -/

/-- Deliberately broken variants of a model (`tests/fault-matrix.txt`). -/
inductive Fault where
  | none
  /-- Swap the first two operands (operations with two or three). -/
  | swap
  /-- A finite nonzero float result one ulp off (one added to its bits); an
  integer result off by one. -/
  | ulp
  /-- A NaN result with the wrong payload: another NaN operand's payload
  of the same sign, quieted, else the lowest payload bit flipped (the next
  bit if that would make it an infinity). -/
  | nan
  /-- The inexact flag flipped. -/
  | flag
  /-- The sign of a zero result flipped. -/
  | zerosign
  /-- The lowest raised flag dropped. -/
  | dropflag
deriving DecidableEq, Repr, Inhabited

def Fault.all : List Fault := [.swap, .ulp, .nan, .flag, .zerosign, .dropflag]

def Fault.name : Fault → String
  | .none => "none" | .swap => "swap" | .ulp => "ulp" | .nan => "nan" | .flag => "flag"
  | .zerosign => "zerosign" | .dropflag => "dropflag"

def Fault.ofString? (s : String) : Option Fault := (Fault.none :: Fault.all).find? (·.name == s)

/-- Apply a fault (other than `swap`) to an outcome of `op` on operands `xs`. -/
def Fault.applyOut (k : Fault) (op : Op) (xs : List Nat) (o : Out) : Out :=
  match k, op.dst with
  | .ulp, .float w => if isFiniteNonzerow w o.res then { o with res := o.res + 1 } else o
  | .ulp, .int _ w => { o with res := (o.res + 1) % 2 ^ w }
  | .nan, .float w =>
    if !isNaNw w o.res then o else
    let q := 2 ^ ((fields w).2 - 1)
    let keep := signBitw w + q
    let alt := if op.src == .float w then
        (xs.map (· ||| q)).find? fun x => isNaNw w x && x != o.res && (x &&& keep) == (o.res &&& keep)
      else Option.none
    let flipped := if isNaNw w (o.res ^^^ 1) then o.res ^^^ 1 else o.res ^^^ 2
    { o with res := alt.getD flipped }
  | .flag, _ => { o with flags := o.flags ^^^ 32 }
  | .zerosign, .float w => if isZerow w o.res then { o with res := o.res ^^^ signBitw w } else o
  | .dropflag, _ => { o with flags := o.flags &&& (o.flags - 1) }
  | _, _ => o

/-- A model with a fault applied: `rm` and `fpcr` give the environment. -/
def evalFault (m : Model) (k : Fault) (op : Op) (rm : String) (fpcr a b c : Nat) : Option Out :=
  let env := envOf rm fpcr
  let (a, b) := if k == .swap && op.arity ≥ 2 then (b, a) else (a, b)
  (m.eval op.name env a b c).map (k.applyOut op ([a, b, c].take op.arity))

/-! ## Comparison contracts -/

/-- The targets: the AArch64 runtime (`long double`), compared on result
bits and every flag; x86-64's `__float128`, compared on non-NaN result bits
(a NaN must match a NaN) and on invalid, divide-by-zero, overflow and
inexact (it detects tininess after rounding, so not underflow). -/
inductive Target where
  | a64 | x86
deriving DecidableEq, Repr, Inhabited

def Target.name : Target → String | .a64 => "a64" | .x86 => "x86"

/-- Does the model's outcome `m` agree with the oracle's `o`? -/
def agrees (t : Target) (op : Op) (o m : Out) : Bool :=
  match t with
  | .a64 => o == m
  | .x86 =>
    let resOk := match op.dst with
      | .float w => if isNaNw w o.res then isNaNw w m.res else o.res == m.res
      | _ => o.res == m.res
    resOk && (o.flags &&& 0x2D) == (m.flags &&& 0x2D)

end HardwareFloatTest.F128
