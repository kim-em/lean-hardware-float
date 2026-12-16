/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86FloatTest.X87PathsPC
import X86FloatTest.X87PathCount
import X86FloatTest.X87Obs

/-!
# Which inputs reach the fallbacks under precision control (block `x87-pc-paths`)

Test code only; the milestone 20d counterpart of `X87PathCount.lean`.  The
classifiers of `X87PathsPC.lean`, each pinned to its dispatch there, are
evaluated over the 20d observation reports (`pc.txt`, `pcb.txt`,
`unmasked.txt` of both machines under `tests/hw/x87/observations/`), random
operands at precision control single, double and extended under six
exception-mask settings and the four rounding modes, and a few targeted
inputs.  At extended the arithmetic itself is the 20c dispatch, counted by
`x87-paths`; here only its `exec…` resolution (tininess and the
bias-adjusted result) is counted.  The block fails when:

* a fallback runs on an input outside its documented classes (each class
  a predicate on the operands, the rounding input or the encodings, not the
  classifier);
* an input whose operands are all normal reaches a class that normal
  operands cannot have (`P1`, `P2`, `B2`, `M2`, `Q3`, `T1`, `R1`, `R2` depend on
  the result and are allowed);
* a documented class is never exercised.

The documented classes, per fallback:

* `rndSlowP` (single, double): `P1` the rounding input's exponent
  `⌊log₂ c⌋ + j` is outside `[-16382, 16383]` (a tiny or overflowing result);
  `P2` its top `p` bits are all ones (the rounding may carry into the next
  binade).  Also for the bias-adjusted result, at `j ± 24576`.
* `arithRefP`: `B1` an operand is a zero, an infinity, a NaN or
  unsupported (or, for a memory form, a zero, subnormal, infinite or NaN
  memory operand; for the operand form, a marked operand); `B2` the exact
  result is zero.
* `mem32`, `mem64`: `M1` a zero, subnormal, infinite or NaN memory operand;
  `M2` a normal memory operand with a register that is a zero, an infinity,
  a NaN or unsupported, or an exact zero result.  `memInt`: `M2` (the zero
  integer is the zero operand).
* `sqrtRefP`: `Q1` a register that is a zero, an infinity, a NaN, a
  denormal or unsupported; `Q2` (operand form) a marked or unsupported
  operand; `Q3` a positive normal register whose root `⌊√N⌋` has its top `p`
  bits all ones (the root rounds up to `2^p`, or the 128-bit root declines).
* `tinySlow`: `T1` the exact result's exponent is `emin - 1 = -16383` at
  precision control (or at binary32/binary64 for a store), read with
  underflow unmasked.
* `tinyRef`: `U1` a zero, subnormal, infinite or NaN memory operand, with
  underflow unmasked and no earlier exception; `U2` a register operand that
  is a zero, an infinity, a NaN or unsupported, likewise (for the operand
  form `execArith`, an operand whose canonical register is such; an
  unsupported operand reads no fallback).
* `rebiasRef`, read by the underflow branch (underflow unmasked, a tiny
  result): `V1` a zero, subnormal, infinite or NaN memory operand; `V2` a
  register operand that is not finite and nonzero (`x + 0` with `x`
  denormal).  Read by the overflow branch (overflow unmasked, an
  overflowing result): `V3` a special memory operand (`fdiv m32fp` of
  `2^16383` by the smallest subnormal); `V4` a register operand that is not
  finite and nonzero (`0 +` the largest extended value at precision
  control single).  A `V3`/`V4` hit is not underflow coverage.
* `storeTinyRef`: `E1` a stored register that is a zero, an infinity, a
  NaN or unsupported, with underflow unmasked.
* `rndSlow` (the 20c rounding, in the bias-adjusted result at extended):
  `R2` the 64-bit truncation of the shifted rounding input is all ones.
-/

namespace X86FloatTest.X87PathCountPC

open IEEEFloat IEEEFloat.Fast X86Float X86Float.X87 X86Float.X87.Fast
open X86FloatTest.X87Paths X86FloatTest.X87PathsPC X86FloatTest.X87Hw
open X86FloatTest.X87PathCount (Tally beOf jOf mOf isUnsupported isZero isDenormal isNormal isInfNaN
  isSpecial bin32Special bin64Special exactZero rndClass)

def fx (x : Nat) : F80 := BitVec.ofNat 80 x

/-! ## Classes (from the bits and the rounding inputs) -/

def pBits : Precision → Nat
  | .single => 24
  | .double => 53
  | .extended => 64

/-- `P1`/`P2` of a rounding input at single or double. -/
def rndClassP (pc : Precision) (c : U128) (j : Int) : Option String :=
  let n := c.toNat
  let L := Nat.log2 n
  let E : Int := (L : Int) + j
  let p := pBits pc
  if n == 0 then none
  else if E < -16382 || 16383 < E then some "P1"
  else if p ≤ L + 1 && n >>> (L + 1 - p) == 2 ^ p - 1 then some "P2"
  else none

/-- The rounding input of the exact result on two registers. -/
def twoInP (op : ArithOp) (x y : F80) : Option (Bool × U128 × Int) :=
  match finW x, finW y with
  | some (s1, e1, m1, _), some (s2, e2, m2, _) => opInP op s1 e1 m1 s2 e2 m2
  | _, _ => none

/-- `T1` of a rounding input. -/
def tClass (i : Option (Bool × U128 × Int)) : Option String :=
  i.bind fun (_, c, j) =>
    if c.toNat != 0 && (Nat.log2 c.toNat : Int) + j == -16383 then some "T1" else none

/-- A register that is not finite and nonzero. -/
def regBad (x : F80) : Bool := isSpecial x || isUnsupported x

def isPseudoDen (x : F80) : Bool := beOf x == 0 && jOf x

def isqrt (n : Nat) : Nat := Id.run do
  if n < 2 then return n
  let mut x := 2 ^ ((Nat.log2 n) / 2 + 1)
  for _ in [0:200] do
    let y := (x + n / x) / 2
    if y ≥ x then break
    x := y
  return x

/-- `Q3`: a positive normal (or pseudo-denormal) register whose root has its
top `p` bits all ones. -/
def q3 (pc : Precision) (x : F80) : Bool :=
  (isNormal x || isPseudoDen x) && !x.toNat.testBit 79 &&
    let e := max (beOf x) 1
    let N := mOf x * 2 ^ (if e % 2 == 1 then 63 else 64)
    let p := pBits pc
    isqrt N >>> (64 - p) == 2 ^ p - 1

/-! ## The tally -/

def normalOk : List String := ["P1", "P2", "B2", "M2", "Q3", "T1", "R1", "R2"]

def hitP (t : Tally) (fb : String) (klass? : Option String) (normal : Bool) (what : String) : Tally :=
  match klass? with
  | none =>
    t.fail s!"{fb} runs outside its documented classes{if normal then " on normal operands" else ""}" what
  | some klass =>
    let t := t.note fb klass
    if normal && !normalOk.contains klass then t.fail s!"{fb} ({klass}) runs on normal operands" what
    else t

def documented : List (String × String) :=
  [("rndSlowP", "P1"), ("rndSlowP", "P2"), ("arithRefP", "B1"), ("arithRefP", "B2"),
   ("mem32", "M1"), ("mem32", "M2"), ("mem64", "M1"), ("mem64", "M2"), ("memInt", "M2"),
   ("sqrtRefP", "Q1"), ("sqrtRefP", "Q2"), ("sqrtRefP", "Q3"),
   ("tinySlow", "T1"), ("tinyRef", "U1"), ("tinyRef", "U2"), ("rebiasRef", "V1"), ("rebiasRef", "V2"), ("rebiasRef", "V3"), ("rebiasRef", "V4"),
   ("storeTinyRef", "E1"), ("rndSlow", "R2")]

/-! ## The sites -/

/-- The class of a `rebiasRef` read: `V1`/`V2` under the underflow branch,
`V3`/`V4` under the overflow branch (a special memory operand, a register
operand that is not finite and nonzero). -/
def vClass (ovf mem regs : Bool) : Option String :=
  if mem then some (if ovf then "V3" else "V1")
  else if regs then some (if ovf then "V4" else "V2")
  else none

/-- The resolution of a step: `tinyRef`, `tinySlow`, `rebiasRef`, the
rounding of the bias-adjusted result, and the specification's memory
operand (`mem`: its name and whether it is special). -/
def stepSite (t : Tally) (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (g : Bool)
    (x y : F80) (o : Operand) (mem : Option (String × Bool)) (normal : Bool) (what : String) : Tally :=
  Id.run do
  let mut t := t
  let tv := tinyV prodP env op pc g x y o
  let memSp := match mem with | some (_, b) => b | none => false
  let bad := regBad x || regBad y
  if stepTinyRefCls env op r g x y then
    t := hitP t "tinyRef" (if !g && memSp then some "U1" else if g && bad then some "U2" else none)
      normal s!"tinyRef {what}"
  if stepTinySlowCls env op pc r g x y then
    t := hitP t "tinySlow" (tClass (twoInP op x y)) normal s!"tinySlow {what}"
  if stepRebiasRefCls env op r tv g x y then
    t := hitP t "rebiasRef" (vClass (ovfBranch env.cw r.2.flags) (!g && memSp) (g && bad)) normal
      s!"rebiasRef {what}"
  if stepRebiasRndCls env op pc r tv g x y then
    for ovf in [true, false] do
      if rebiasAt env.cw r.2.flags tv ovf && g && rebiasRndCls op pc env.mode x y ovf then
        let i := (twoInP op x y).map fun (n, c, j) => (n, c, j + rebiasShift ovf)
        if isExt pc then
          t := hitP t "rndSlow" (i.bind fun (_, c, j) => rndClass c j) normal s!"rebias {what}"
        else
          t := hitP t "rndSlowP" (i.bind fun (_, c, j) => rndClassP pc c j) normal s!"rebias {what}"
  if let some (nm, sp) := mem then
    if stepOpCls env op r tv g x y then
      t := hitP t nm (if sp then some "M1" else if bad || exactZero op x y then some "M2" else none)
        normal s!"{nm} {what}"
  return t

def refClass (op : ArithOp) (x y : F80) (memSp : Bool) : Option String :=
  if memSp || regBad x || regBad y then some "B1" else if exactZero op x y then some "B2" else none

/-- A register form (`dst`, `src`), and the operand form on the same registers. -/
def regSite (t : Tally) (env : X87.Env) (op : ArithOp) (x y : F80) : Tally := Id.run do
  let some pc := env.ready? | return t
  let rm := env.mode
  let what := s!"reg {repr op} cw={env.cw.toNat} {x.toNat} {y.toNat}"
  let normal := isNormal x && isNormal y
  let mut t := { t with evals := t.evals + 1 }
  if !isExt pc then
    if twoPRndCls op pc rm x y then t := hitP t "rndSlowP" ((twoInP op x y).bind fun (_, c, j) => rndClassP pc c j) normal what
    if twoPCls op pc rm x y then t := hitP t "arithRefP" (refClass op x y false) normal what
  let r := arithRegPCk prodP op pc rm x y
  return stepSite t env op pc r true x y (reg y) none normal what

/-- The operand form `execArith` on two operands, with its own resolution
(`tinyO`, `rebiasO` on the canonical registers; nothing for an unsupported
operand). -/
def opSite (t : Tally) (env : X87.Env) (op : ArithOp) (ox oy : Operand) : Tally := Id.run do
  let some pc := env.ready? | return t
  let rm := env.mode
  let cx := match ox with | some (a, _) => some (ofCanon a) | none => none
  let cy := match oy with | some (b, _) => some (ofCanon b) | none => none
  let what := s!"opB {repr op} cw={env.cw.toNat} {repr (cx.map (·.toNat))} {repr (cy.map (·.toNat))}"
  let marked := match ox, oy with | some (_, false), some (_, false) => false | _, _ => true
  let normal := !marked && (cx.map isNormal).getD false && (cy.map isNormal).getD false
  let x := cx.getD 0
  let y := cy.getD 0
  let mut t := { t with evals := t.evals + 1 }
  if !isExt pc then
    if opBPRndCls op pc rm ox oy then
      t := hitP t "rndSlowP" ((twoInP op x y).bind fun (_, c, j) => rndClassP pc c j) normal what
    if opBPCls op pc rm ox oy then t := hitP t "arithRefP" (refClass op x y marked) normal what
  let r := arithPCk prodP op pc rm ox oy
  let tv := tinyOV prodP env op pc ox oy
  let bad := regBad x || regBad y
  if opTinyRefCls env op r ox oy then
    t := hitP t "tinyRef" (if bad then some "U2" else none) normal s!"tinyRef {what}"
  if opTinySlowCls env op pc r ox oy then
    t := hitP t "tinySlow" (tClass (twoInP op x y)) normal s!"tinySlow {what}"
  if opRebiasRefCls env op r tv ox oy then
    t := hitP t "rebiasRef" (vClass (ovfBranch env.cw r.2.flags) false bad) normal s!"rebiasRef {what}"
  if opRebiasRndCls env op pc r tv ox oy then
    for ovf in [true, false] do
      if rebiasAt env.cw r.2.flags tv ovf && rebiasRndCls op pc env.mode x y ovf then
        let i := (twoInP op x y).map fun (n, c, j) => (n, c, j + rebiasShift ovf)
        if isExt pc then
          t := hitP t "rndSlow" (i.bind fun (_, c, j) => rndClass c j) normal s!"rebias {what}"
        else
          t := hitP t "rndSlowP" (i.bind fun (_, c, j) => rndClassP pc c j) normal s!"rebias {what}"
  return t

/-- A register pair and its operand forms: as read (`reg`, marking the
pseudo-denormals; `none` for an unsupported register), and with both marked. -/
def regOpSite (t : Tally) (env : X87.Env) (op : ArithOp) (x y : F80) : Tally :=
  let t := regSite t env op x y
  let t := opSite t env op (reg x) (reg y)
  let mk (o : Operand) : Operand := o.map fun (a, _) => (a, true)
  opSite t env op (mk (reg x)) (mk (reg y))

def m32Site (t : Tally) (env : X87.Env) (op : ArithOp) (x : F80) (m : BitVec 32) : Tally := Id.run do
  let some pc := env.ready? | return t
  let rm := env.mode
  let what := s!"m32 {repr op} cw={env.cw.toNat} {x.toNat} {m.toNat}"
  let y := (Fast.fld32 m).1
  let sp := bin32Special m
  let normal := isNormal x && !sp
  let mut t := { t with evals := t.evals + 1 }
  if !isExt pc then
    if m32PRndCls op pc rm x m then
      t := hitP t "rndSlowP" ((twoInP op x y).bind fun (_, c, j) => rndClassP pc c j) normal what
    if m32PCls op pc rm x m then
      t := hitP t "arithRefP" (refClass op x y sp) normal what
      t := hitP t "mem32" (if sp then some "M1" else if regBad x || exactZero op x y then some "M2" else none)
        normal what
  let g := bexp32W m != 0 && bexp32W m != 255
  let r := arithM32PCk prodP op pc rm x m
  return stepSite t env op pc r g x y (X87.mem32 m) (some ("mem32", sp)) normal what

def m64Site (t : Tally) (env : X87.Env) (op : ArithOp) (x : F80) (m : BitVec 64) : Tally := Id.run do
  let some pc := env.ready? | return t
  let rm := env.mode
  let what := s!"m64 {repr op} cw={env.cw.toNat} {x.toNat} {m.toNat}"
  let y := (Fast.fld64 m).1
  let sp := bin64Special m
  let normal := isNormal x && !sp
  let mut t := { t with evals := t.evals + 1 }
  if !isExt pc then
    if m64PRndCls op pc rm x m then
      t := hitP t "rndSlowP" ((twoInP op x y).bind fun (_, c, j) => rndClassP pc c j) normal what
    if m64PCls op pc rm x m then
      t := hitP t "arithRefP" (refClass op x y sp) normal what
      t := hitP t "mem64" (if sp then some "M1" else if regBad x || exactZero op x y then some "M2" else none)
        normal what
  let g := bexp64W m != 0 && bexp64W m != 2047
  let r := arithM64PCk prodP op pc rm x m
  return stepSite t env op pc r g x y (X87.mem64 m) (some ("mem64", sp)) normal what

def intSite (t : Tally) (env : X87.Env) (op : ArithOp) (w : Nat) (x : F80) (n : BitVec w) : Tally := Id.run do
  let some pc := env.ready? | return t
  let rm := env.mode
  let what := s!"i{w} {repr op} cw={env.cw.toNat} {x.toNat} {n.toNat}"
  let y := (fildK prod w n).1
  let normal := isNormal x && n.toInt != 0
  let mut t := { t with evals := t.evals + 1 }
  if !isExt pc then
    if intPRndClsW prodP op pc rm w x n then
      t := hitP t "rndSlowP" ((twoInP op x y).bind fun (_, c, j) => rndClassP pc c j) normal what
    if intPClsW prodP op pc rm w x n then
      t := hitP t "arithRefP" (refClass op x y false) normal what
      t := hitP t "memInt" (if regBad x || regBad y || exactZero op x y then some "M2" else none) normal what
  if fildRefCls w n || fildRndCls w n then t := t.fail "fild fallback" what
  let r := arithIntPCk prodP op pc rm w x n
  return stepSite t env op pc r true x y (X87.memInt w n) (some ("memInt", false)) normal what

def sqrtSite (t : Tally) (env : X87.Env) (x : F80) : Tally := Id.run do
  let some pc := env.ready? | return t
  if isExt pc then return t
  let rm := env.mode
  let what := s!"sqrt cw={env.cw.toNat} {x.toNat}"
  let mut t := { t with evals := t.evals + 1 }
  let q1 := !(isNormal x || isPseudoDen x)
  if onePCls pc rm x then
    t := hitP t "sqrtRefP" (if q1 then some "Q1" else if q3 pc x then some "Q3" else none) (isNormal x) what
  if sqrtBPCls pc rm (reg x) then
    let marked := match reg x with | some (_, false) => false | _ => true
    t := hitP t "sqrtRefP" (if marked then some "Q2" else if q1 then some "Q1" else if q3 pc x then some "Q3"
      else none) (isNormal x) s!"operand {what}"
  return t

def fstSite (t : Tally) (env : X87.Env) (dst : Format) (x : F80) : Tally := Id.run do
  let some _ := env.ready? | return t
  let what := s!"fst {dst.p} cw={env.cw.toNat} {x.toNat}"
  let mut t := { t with evals := t.evals + 1 }
  let fl := if dst.p == 24 then (X87.fst32 env.mode x).2.flags else (X87.fst64 env.mode x).2.flags
  if tinyForced env.cw fl && storeRefCls x then
    t := hitP t "storeTinyRef" (if regBad x then some "E1" else none) (isNormal x) what
  if tinyForced env.cw fl && storeTinyCls dst x then
    let E : Int := (Nat.log2 (mOf x) : Int) + (max (beOf x) 1 : Nat) - 16446
    t := hitP t "tinySlow" (if mOf x != 0 && E == dst.emin - 1 then some "T1" else none) (isNormal x) what
  return t

/-! ## The inputs -/

/-- One observation line. -/
def runObs (t : Tally) (o : X87Obs.Obs) : Tally :=
  let env := X87Obs.env0 o.cw
  let a := fx (o.a.getD 0)
  let b := o.b.getD 0
  let op := o.op
  let parts := op.splitOn "_"
  let base := if op.endsWith "p" && (X87Obs.arithOf? (op.dropEnd 1).toString).isSome then (op.dropEnd 1).toString
    else parts.headD ""
  match X87Obs.arithOf? base with
  | some aop =>
    if op.endsWith "p" then regOpSite t env aop (fx b) a
    else match parts.getD 1 "" with
      | "st0i" => regOpSite t env aop a (fx b)
      | "sti0" => regOpSite t env aop (fx b) a
      | "m32" => m32Site t env aop a (BitVec.ofNat 32 b)
      | "m64" => m64Site t env aop a (BitVec.ofNat 64 b)
      | "mi32" => intSite t env aop 32 a (BitVec.ofNat 32 b)
      | "mi16" => intSite t env aop 16 a (BitVec.ofNat 16 b)
      | _ => t
  | none =>
    match op with
    | "fsqrt" => sqrtSite t env a
    | "fst32" | "fstp32" => fstSite t env .binary32 a
    | "fst64" | "fstp64" => fstSite t env .binary64 a
    | _ => t

def obsFiles : List String :=
  ["AuthenticAMD-0x19-0x11", "GenuineIntel-0x6-0x8f"].flatMap fun m =>
    ["pc.txt", "pcb.txt", "unmasked.txt"].map fun f => s!"tests/hw/x87/observations/{m}/{f}"

/-- A random register: the specials, and normals near the ends of the
exponent range and near half of them (products and quotients that are
tiny or overflow), with structured significands. -/
def randReg : Gen Nat := do
  let s ← randBool
  let m ← randSig
  match ← randBelow 12 with
  | 0 => return mk80 s 0 false 0
  | 1 => return mk80 s 0x7FFF true (← pick [0, m])
  | 2 => return mk80 s 0 false m
  | 3 => return mk80 s 0 true m
  | 4 => return mk80 s (← randBelow 32768) false m
  | 5 => return mk80 s (1 + (← randBelow 80)) true m
  | 6 => return mk80 s (0x7FFE - (← randBelow 80)) true m
  | 7 => return mk80 s (16383 - 8191 - 40 + (← randBelow 80)) true m
  | 8 => return mk80 s (16383 + 8191 - 40 + (← randBelow 80)) true m
  | 9 => return mk80 s (16383 - 40 + (← randBelow 80)) true (← pick [m, 0x7FFFFFFFFFFFFFFF, 0x7FFFFF8000000000 ||| (m % 2 ^ 39), 0x7FFFFFFFFFFFFC00 ||| (m % 2 ^ 10)])
  | _ => return mk80 s (16383 - 70 + (← randBelow 140)) true m

def randM32 : Gen Nat := randBin 8 24
def randM64 : Gen Nat := randBin 11 53

def ops : List ArithOp := [.add, .sub, .subr, .mul, .div, .divr]

/-- Control words: precision control single, double, extended; every
rounding mode; all masked, all unmasked, OE+UE unmasked, UE, OE, PE. -/
def cws : List Nat := Id.run do
  let mut out := []
  for pc in [0x000, 0x200, 0x300] do
    for rc in [0, 1, 2, 3] do
      for mask in [0x3f, 0x00, 0x27, 0x2f, 0x37, 0x1f] do
        out := (0x40 ||| mask ||| pc ||| (rc <<< 10)) :: out
  return out.reverse

def randRun (t : Tally) (n : Nat) (seed : UInt64) : Tally := Id.run do
  let mut t := t
  let mut g := Rng.ofSeed seed
  for cw in cws do
    let env := X87Obs.env0 cw
    for op in ops do
      for _ in [0:n] do
        let ((x, y, m32, m64, i), g') := (do
          return (← randReg, ← randReg, ← randM32, ← randM64, ← randBits 32) : Gen _).run g
        g := g'
        t := regOpSite t env op (fx x) (fx y)
        t := m32Site t env op (fx x) (BitVec.ofNat 32 m32)
        t := m64Site t env op (fx x) (BitVec.ofNat 64 m64)
        t := intSite t env op 32 (fx x) (BitVec.ofNat 32 (if i % 8 == 0 then 0 else i))
        t := intSite t env op 16 (fx x) (BitVec.ofNat 16 i)
    for _ in [0:n] do
      let ((x, y), g') := (do return (← randReg, ← randReg) : Gen _).run g
      g := g'
      t := sqrtSite t env (fx x)
      t := fstSite t env .binary32 (fx y)
      t := fstSite t env .binary64 (fx y)
  return t

/-- The overflow branch of the bias-adjusted result by the specification
(the review's cases): `fdiv m32fp` of `2^16383` by the smallest positive
subnormal binary32 with OM clear and DM set (`V3`), and `0 +` the largest
extended value at precision control single (`V4`). -/
def codexCases (t : Tally) (rc : Nat) : Tally := Id.run do
  let mut t := t
  for pcw in [0x000, 0x200, 0x300] do
    t := m32Site t (X87Obs.env0 (0x77 ||| pcw ||| (rc <<< 10))) .div (fx (mk80 false 0x7FFE true 0))
      (BitVec.ofNat 32 1)
  t := regOpSite t (X87Obs.env0 (0x77 ||| (rc <<< 10))) .add (fx 0)
    (fx (mk80 false 0x7FFE true 0x7FFFFFFFFFFFFFFF))
  return t

/-- Targeted inputs: one representative of the rarer classes. -/
def targeted (t : Tally) : Tally := Id.run do
  let mut t := t
  for rc in [0, 1, 2, 3] do
    for pcw in [0x000, 0x200] do
      -- all masked: 24 or 53 ones plus a small addend (P2), the all-ones roots (Q3)
      let env := X87Obs.env0 (0x7f ||| pcw ||| (rc <<< 10))
      let ones := if pcw == 0 then 0x7FFFFF8000000000 else 0x7FFFFFFFFFFFF800
      t := regOpSite t env .add (fx (mk80 false 16383 true ones)) (fx (mk80 false (16383 - 70) true 0))
      for be in [16383, 16384] do
        t := sqrtSite t env (fx (mk80 false be true 0x7FFFFFFFFFFFFFFF))
      -- underflow unmasked: 2^-16382 · 0.5 (T1), a subnormal m32 against a tiny register (U1, V1)
      let envU := X87Obs.env0 (0x6f ||| pcw ||| (rc <<< 10))
      t := regOpSite t envU .mul (fx (mk80 false 1 true 0)) (fx (mk80 false 16382 true 0))
      t := m32Site t envU .mul (fx (mk80 false 100 true 0)) (BitVec.ofNat 32 1)
      t := fstSite t envU .binary32 (fx 0)
    -- extended, overflow unmasked: x + x at the top of the range (R2 in the bias-adjusted result)
    let envO := X87Obs.env0 (0x77 ||| 0x300 ||| (rc <<< 10))
    let top := fx (mk80 false 0x7FFE true 0x7FFFFFFFFFFFFFFF)
    t := regOpSite t envO .add top top
    t := codexCases t rc
  return t

def run (n : Nat) (seed : UInt64) : IO Tally := do
  let mut t : Tally := targeted {}
  for file in obsFiles do
    let lines ← IO.FS.lines file
    for l in lines do
      if let some o := X87Obs.parse? l then t := runObs t o
  return randRun t n seed

def check (n : Nat := 40) : IO (Nat × Nat) := do
  let t ← run n 0x20d
  let mut fails := t.fails
  for l in t.log do IO.println s!"FAIL x87-pc-paths {l}"
  for (kind, n) in t.kinds.toList do IO.println s!"FAIL x87-pc-paths {n} inputs: {kind}"
  for (fb, klass) in documented do
    if t.counts.getD (fb, klass) 0 == 0 then
      fails := fails + 1
      IO.println s!"FAIL x87-pc-paths coverage gap: {fb} class {klass} is never exercised"
  for ((fb, klass), _) in t.counts.toList do
    if !documented.contains (fb, klass) then
      fails := fails + 1; IO.println s!"FAIL x87-pc-paths {fb} class {klass} is not documented"
  -- the review's overflow cases land in `V3`/`V4`, never in the underflow classes
  let c := codexCases {} 0
  let v := fun k => c.counts.getD ("rebiasRef", k) 0
  if v "V3" == 0 || v "V4" == 0 || v "V1" != 0 || v "V2" != 0 || c.fails != 0 then
    fails := fails + 1
    IO.println s!"FAIL x87-pc-paths overflow cases: V1 {v "V1"}, V2 {v "V2"}, V3 {v "V3"}, V4 {v "V4"}"
  let summary := documented.map fun (fb, klass) => s!"{fb}/{klass} {t.counts.getD (fb, klass) 0}"
  IO.println s!"x87-pc-paths: {t.evals} site evaluations; {", ".intercalate summary}"
  return (t.evals, fails)

end X86FloatTest.X87PathCountPC
