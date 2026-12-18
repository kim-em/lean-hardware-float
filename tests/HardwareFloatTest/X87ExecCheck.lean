/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87Fast

/-!
# The x87 instructions under the full control word (block `x87-fast`)

The `…Env` forms of `X86Float.X87.Ext` compile through their `@[csimp]`
hooks to `X86Float/X87/Fast/Exec.lean`.  This part of block `x87-fast`
runs the specification they are proved equal to, the `exec…` instructions
of `X86Float/X87/Exec/Basic.lean` and the precision-control operations of
`X86Float/X87/Exec/PC.lean`, and checks each against its compiled `…Env`
or fast counterpart, under control words of every precision control (the
reserved `PC = 01` included), every rounding control and the exception
masks all set, all clear and each one clear alone, from a clean status
word, one with a sticky flag and `C1`, `C3` set, and one with `ES` set.
It runs the masked-only operations of `X86Float.X87.Masked` against the
`exec…` instructions in scope (precision control extended, every exception
masked) and checks that they return `none` outside it, and checks
`fnclex`, `rcOfBits` and the `Step` and `Env` instances on known answers.
Test code only.
-/
namespace HardwareFloatTest
namespace X87ExecCheck

open IEEEFloat X86Float X87
open HardwareFloatTest.X87Fast

/-- The control word with precision-control bits `pc`, rounding-control
bits `rc` and the exception masks `m` (bit 6 set, as `fninit` leaves it). -/
def mkCW (pc rc m : Nat) : BitVec 16 := BitVec.ofNat 16 (0x40 + m + pc * 0x100 + rc * 0x400)

/-- The exception masks: all set, all clear, and each one clear alone. -/
def maskSets : List Nat := [0x3F, 0x00, 0x3E, 0x3D, 0x3B, 0x37, 0x2F, 0x1F]

/-- Status words: clean; a sticky precision flag with `C1` and `C3` set
(a pending fault exactly when `PM` is clear); `ES` and `B` set. -/
def sws : List SW :=
  [{}, { flags := { precision := true }, c1 := true, c3 := true }, { es := true, b := true }]

/-- Every precision control, rounding control, mask setting and status word. -/
def envs : Array X87.Env := Id.run do
  let mut out := #[]
  for pc in [0, 1, 2, 3] do
    for rc in [0, 1, 2, 3] do
      for m in maskSets do
        for sw in sws do
          out := out.push { cw := mkCW pc rc m, sw := sw }
  return out

/-- The environments in scope of `X87.Masked` without a pending fault. -/
def scopeEnvs : Array X87.Env := Id.run do
  let mut out := #[]
  for rc in [0, 1, 2, 3] do
    for sw in sws.take 2 do
      out := out.push { cw := mkCW 3 rc 0x3F, sw := sw }
  return out

/-- Out of scope of `X87.Masked`: precision control double, and an
unmasked invalid operation. -/
def outEnvs : List X87.Env := [{ cw := mkCW 2 0 0x3F }, { cw := mkCW 3 0 0x3E }]

/-- Operand pairs that overflow and underflow at every precision control,
with an unmasked overflow or underflow taking the bias-adjusted result. -/
def targetedPairs : Array (Ext × Ext) := #[
  (x80 0x7FFE 0xC000000000000000, x80 0x7FFE 0xC000000000000000),
  (x80 0x0001 0x8000000000000001, x80 0x0001 0xC000000000000001),
  (x80 0x407E 0xFFFFFF8000000000, x80 0x3FFF 0x8000000000000001),
  (x80 0x43FE 0xFFFFFFFFFFFFF800, x80 0x4000 0x8000000000000000),
  (x80 0x3F81 0x8000000000000000, x80 0x3FFE 0x8000000000000000),
  (x80 0x3C01 0x8000000000000000, x80 0x3FFE 0xC000000000000000),
  (x80 0x3FFF 0x8000000000000000, x80 0x0000 0x4000000000000001),
  (x80 0x3FFF 0x8000000000000000, x80 0x0000 0x0000000000000000),
  (x80 0x7FFF 0x8000000000000456, x80 0x7FFF 0xC000000000000123),
  (x80 0x3FFF 0x4000000000000000, x80 0x3FFF 0x8000000000000000)]

def allPairs : Array (Ext × Ext) := targetedPairs ++ pairs80

/-- The masked-only result of an `exec…` step in scope: the written value
and the environment after it. -/
def maskedOf {α : Type} (env : X87.Env) (e : Option (Step α)) : Option (α × X87.Env) :=
  e.bind fun s => s.dest.map fun d => (d, env.after s)

def stepCmpEnv (env : X87.Env) (e : Option (Step (Bool × Bool × Bool))) : Option X87.Env :=
  e.map env.after

def check (maxReport : Nat := 20) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut fails := 0
  let fail (name : String) (fails : Nat) : IO Unit := do
    if fails < maxReport then IO.println s!"FAIL x87-fast exec {name}"
  let ne := envs.size
  let he (env : X87.Env) : String := s!"cw={env.cw.toNat} sw={env.sw.toBits.toNat}"
  -- the arithmetic and comparisons
  for ((x, y), i) in allPairs.zipIdx do
    let a := x.toBits
    let b := y.toBits
    let h := s!"{a.toNat} {b.toNat}"
    for (op, k) in ops.zipIdx do
      for j in [0, 1] do
        let env := envs[(i * 7 + k * 61 + j * 191) % ne]!
        checked := checked + 1
        if (execArithReg env op a b).map (Step.map Ext.ofBits) != Ext.arithEnv env op x y then
          fail s!"execArithReg {repr op} {he env} {h}" fails; fails := fails + 1
        if j == 0 then
          checked := checked + 1
          if execArith env op (reg a) (reg b) != execArithReg env op a b then
            fail s!"execArith {repr op} {he env} {h}" fails; fails := fails + 1
    let op := ops[i % ops.length]!
    let env := envs[(i * 13 + 5) % ne]!
    let m64 := inputs64[i % inputs64.size]!
    let m32 := inputs32[i % inputs32.size]!
    let n := ints[i % ints.size]!
    let n16 := Int16.ofInt n
    let n32 := Int32.ofInt n
    checked := checked + 4
    if (execArithM32 env op a m32.toBits).map (Step.map Ext.ofBits) != Ext.arithF32Env env op x m32 then
      fail s!"execArithM32 {repr op} {he env} {a.toNat} {m32.toBits.toNat}" fails; fails := fails + 1
    if (execArithM64 env op a m64.toBits).map (Step.map Ext.ofBits) != Ext.arithF64Env env op x m64 then
      fail s!"execArithM64 {repr op} {he env} {a.toNat} {m64.toBits.toNat}" fails; fails := fails + 1
    if (execArithInt env op 16 a n16.toBitVec).map (Step.map Ext.ofBits) != Ext.arithInt16Env env op x n16 then
      fail s!"execArithInt 16 {repr op} {he env} {a.toNat} {n}" fails; fails := fails + 1
    if (execArithInt env op 32 a n32.toBitVec).map (Step.map Ext.ofBits) != Ext.arithInt32Env env op x n32 then
      fail s!"execArithInt 32 {repr op} {he env} {a.toNat} {n}" fails; fails := fails + 1
    -- the precision-control operations against the fast ones
    let rm := modes[i % modes.length]!
    for pc in [Precision.single, .double, .extended] do
      checked := checked + 1
      if Ext.lift (arithRegPC op pc rm a b) != X87.Fast.arithRegPC op pc rm x y then
        fail s!"arithRegPC {repr op} {repr pc} {repr rm} {h}" fails; fails := fails + 1
    let pc := [Precision.single, .double, .extended][i % 3]!
    checked := checked + 3
    if Ext.lift (arithM32PC op pc rm a m32.toBits) != X87.Fast.arithM32PC op pc rm x m32 then
      fail s!"arithM32PC {repr op} {repr pc} {repr rm} {a.toNat} {m32.toBits.toNat}" fails; fails := fails + 1
    if Ext.lift (arithM64PC op pc rm a m64.toBits) != X87.Fast.arithM64PC op pc rm x m64 then
      fail s!"arithM64PC {repr op} {repr pc} {repr rm} {a.toNat} {m64.toBits.toNat}" fails; fails := fails + 1
    if Ext.lift (arithIntPC op pc rm 32 a n32.toBitVec) != X87.Fast.arithIntPC op pc rm 32 x n32.toBitVec then
      fail s!"arithIntPC {repr op} {repr pc} {repr rm} {a.toNat} {n}" fails; fails := fails + 1
    -- the comparisons
    let env := envs[(i * 11 + 3) % ne]!
    checked := checked + 7
    if execFcom env a b != Ext.fcomEnv env x y then fail s!"execFcom {he env} {h}" fails; fails := fails + 1
    if execFucom env a b != Ext.fucomEnv env x y then fail s!"execFucom {he env} {h}" fails; fails := fails + 1
    if execFcomi env a b != Ext.fcomiEnv env x y then fail s!"execFcomi {he env} {h}" fails; fails := fails + 1
    if execFucomi env a b != Ext.fucomiEnv env x y then fail s!"execFucomi {he env} {h}" fails; fails := fails + 1
    if execFcomM32 env a m32.toBits != Ext.fcomF32Env env x m32 then
      fail s!"execFcomM32 {he env} {a.toNat} {m32.toBits.toNat}" fails; fails := fails + 1
    if execFcomM64 env a m64.toBits != Ext.fcomF64Env env x m64 then
      fail s!"execFcomM64 {he env} {a.toNat} {m64.toBits.toNat}" fails; fails := fails + 1
    if execFtst env a != Ext.ftstEnv env x then fail s!"execFtst {he env} {a.toNat}" fails; fails := fails + 1
    -- the masked-only operations in scope
    if i % 4 == 0 then
      let env := scopeEnvs[(i / 4) % scopeEnvs.size]!
      checked := checked + 10
      if Masked.arithRegEnv env op a b != maskedOf env (execArithReg env op a b) then
        fail s!"Masked.arithRegEnv {repr op} {he env} {h}" fails; fails := fails + 1
      if Masked.arithEnv env op (reg a) (reg b) != Masked.arithRegEnv env op a b then
        fail s!"Masked.arithEnv {repr op} {he env} {h}" fails; fails := fails + 1
      if Masked.arithM32Env env op a m32.toBits != maskedOf env (execArithM32 env op a m32.toBits) then
        fail s!"Masked.arithM32Env {repr op} {he env} {a.toNat} {m32.toBits.toNat}" fails; fails := fails + 1
      if Masked.arithM64Env env op a m64.toBits != maskedOf env (execArithM64 env op a m64.toBits) then
        fail s!"Masked.arithM64Env {repr op} {he env} {a.toNat} {m64.toBits.toNat}" fails; fails := fails + 1
      if Masked.arithIntEnv env op 16 a n16.toBitVec != maskedOf env (execArithInt env op 16 a n16.toBitVec) then
        fail s!"Masked.arithIntEnv {repr op} {he env} {a.toNat} {n}" fails; fails := fails + 1
      if Masked.fcomEnv env a b != stepCmpEnv env (execFcom env a b) then
        fail s!"Masked.fcomEnv {he env} {h}" fails; fails := fails + 1
      if Masked.fucomEnv env a b != stepCmpEnv env (execFucom env a b) then
        fail s!"Masked.fucomEnv {he env} {h}" fails; fails := fails + 1
      if Masked.fcomiEnv env a b != maskedOf env ((execFcomi env a b).map fun s => { s with dest := some s.dest }) then
        fail s!"Masked.fcomiEnv {he env} {h}" fails; fails := fails + 1
      if Masked.fucomiEnv env a b != maskedOf env ((execFucomi env a b).map fun s => { s with dest := some s.dest }) then
        fail s!"Masked.fucomiEnv {he env} {h}" fails; fails := fails + 1
      if (Masked.fcomM32Env env a m32.toBits, Masked.fcomM64Env env a m64.toBits) !=
          (stepCmpEnv env (execFcomM32 env a m32.toBits), stepCmpEnv env (execFcomM64 env a m64.toBits)) then
        fail s!"Masked.fcomM32Env/fcomM64Env {he env} {a.toNat}" fails; fails := fails + 1
      -- `recordCmp` is the environment after the comparison
      checked := checked + 2
      if some (env.recordCmp true (fcom a b)) != stepCmpEnv env (execFcom env a b) then
        fail s!"Env.recordCmp fcom {he env} {h}" fails; fails := fails + 1
      if some (env.recordCmp false (fucomi a b)) != stepCmpEnv env (execFucomi env a b) then
        fail s!"Env.recordCmp fucomi {he env} {h}" fails; fails := fails + 1
      -- out of scope: none
      for env in outEnvs do
        checked := checked + 1
        if (Masked.arithRegEnv env op a b).isSome || (Masked.fcomEnv env a b).isSome ||
            (Masked.fcomiEnv env a b).isSome || (Masked.runCmp env true (fcom a b)).isSome then
          fail s!"Masked out of scope {he env} {h}" fails; fails := fails + 1
  -- the unary operations, the stores and the conversions to integers
  for (x, i) in inputs80.zipIdx do
    let a := x.toBits
    let env := envs[(i * 17 + 1) % ne]!
    let h := s!"{he env} {a.toNat}"
    checked := checked + 15
    if (execFsqrt env a).map (Step.map Ext.ofBits) != Ext.sqrtEnv env x then
      fail s!"execFsqrt {h}" fails; fails := fails + 1
    if (execFst32 env a).map (Step.map F32.ofBits) != Ext.toF32Env env x then
      fail s!"execFst32 {h}" fails; fails := fails + 1
    if (execFst64 env a).map (Step.map F64.ofBits) != Ext.toF64Env env x then
      fail s!"execFst64 {h}" fails; fails := fails + 1
    if execFist env 16 a != (Ext.cvt16Env env x).map (Step.map Int16.toBitVec) then
      fail s!"execFist 16 {h}" fails; fails := fails + 1
    if execFist env 32 a != (Ext.cvt32Env env x).map (Step.map Int32.toBitVec) then
      fail s!"execFist 32 {h}" fails; fails := fails + 1
    if execFist env 64 a != (Ext.cvt64Env env x).map (Step.map Int64.toBitVec) then
      fail s!"execFist 64 {h}" fails; fails := fails + 1
    if execFisttp env 16 a != (Ext.cvtt16Env env x).map (Step.map Int16.toBitVec) then
      fail s!"execFisttp 16 {h}" fails; fails := fails + 1
    if execFisttp env 32 a != (Ext.cvtt32Env env x).map (Step.map Int32.toBitVec) then
      fail s!"execFisttp 32 {h}" fails; fails := fails + 1
    if execFisttp env 64 a != (Ext.cvtt64Env env x).map (Step.map Int64.toBitVec) then
      fail s!"execFisttp 64 {h}" fails; fails := fails + 1
    if execFxam env a != Ext.fxamEnv env x then fail s!"execFxam {h}" fails; fails := fails + 1
    if (execFchs env a).map (Step.map Ext.ofBits) != Ext.negEnv env x then
      fail s!"execFchs {h}" fails; fails := fails + 1
    if (execFabs env a).map (Step.map Ext.ofBits) != Ext.absEnv env x then
      fail s!"execFabs {h}" fails; fails := fails + 1
    if (execFld80 env a).map (Step.map Ext.ofBits) != Ext.moveEnv env x then
      fail s!"execFld80 {h}" fails; fails := fails + 1
    if (execFstp80 env a).map (Step.map Ext.ofBits) != Ext.moveEnv env x then
      fail s!"execFstp80 {h}" fails; fails := fails + 1
    let rm := modes[i % modes.length]!
    let pc := [Precision.single, .double, .extended][i % 3]!
    if Ext.lift (fsqrtPC pc rm a) != X87.Fast.fsqrtPC pc rm x then
      fail s!"fsqrtPC {repr pc} {repr rm} {a.toNat}" fails; fails := fails + 1
    -- the masked-only operations in scope, and `none` outside it
    if i % 3 == 0 then
      let env := scopeEnvs[(i / 3) % scopeEnvs.size]!
      let h := s!"{he env} {a.toNat}"
      let (y, z) := pairs80[i % pairs80.size]!
      checked := checked + 12
      if Masked.fsqrtEnv env a != maskedOf env (execFsqrt env a) then
        fail s!"Masked.fsqrtEnv {h}" fails; fails := fails + 1
      if Masked.fst32Env env a != maskedOf env (execFst32 env a) then
        fail s!"Masked.fst32Env {h}" fails; fails := fails + 1
      if Masked.fst64Env env a != maskedOf env (execFst64 env a) then
        fail s!"Masked.fst64Env {h}" fails; fails := fails + 1
      if Masked.fistEnv env 32 a != maskedOf env (execFist env 32 a) then
        fail s!"Masked.fistEnv {h}" fails; fails := fails + 1
      if Masked.fisttpEnv env 64 a != maskedOf env (execFisttp env 64 a) then
        fail s!"Masked.fisttpEnv {h}" fails; fails := fails + 1
      if some (Masked.fchsEnv env a) != maskedOf env (execFchs env a) then
        fail s!"Masked.fchsEnv {h}" fails; fails := fails + 1
      if some (Masked.fabsEnv env a) != maskedOf env (execFabs env a) then
        fail s!"Masked.fabsEnv {h}" fails; fails := fails + 1
      if some (Masked.fxamEnv env a) != (execFxam env a).map env.after then
        fail s!"Masked.fxamEnv {h}" fails; fails := fails + 1
      if Masked.ftstEnv env a != stepCmpEnv env (execFtst env a) then
        fail s!"Masked.ftstEnv {h}" fails; fails := fails + 1
      let r := Ext.fmaWith env.mode x y z
      if Masked.fmaEnv env a y.toBits z.toBits != some (r.1.toBits, env.record r.2) then
        fail s!"Masked.fmaEnv {h} {y.toBits.toNat} {z.toBits.toNat}" fails; fails := fails + 1
      -- `Env.ok` is a masked operation in the default environment
      if Masked.fistEnv {} 16 a != X87.Env.ok (fist .nearestEven 16 a) {} then
        fail s!"Env.ok fist {a.toNat}" fails; fails := fails + 1
      if Masked.fisttpEnv {} 32 a != X87.Env.ok (fisttp 32 a) {} then
        fail s!"Env.ok fisttp {a.toNat}" fails; fails := fails + 1
      for env in outEnvs do
        checked := checked + 1
        if (Masked.fsqrtEnv env a).isSome || (Masked.fst32Env env a).isSome ||
            (Masked.fistEnv env 16 a).isSome || (Masked.fmaEnv env a a a).isSome then
          fail s!"Masked out of scope {he env} {a.toNat}" fails; fails := fails + 1
  -- the loads
  for (m, i) in inputs32.zipIdx do
    let env := envs[(i * 19 + 2) % ne]!
    let n := m.toBits
    let n16 := n.truncate 16
    checked := checked + 3
    if (execFld32 env n).map (Step.map Ext.ofBits) != Ext.ofF32Env env m then
      fail s!"execFld32 {he env} {n.toNat}" fails; fails := fails + 1
    if (execFild env 32 n).map (Step.map Ext.ofBits) != Ext.ofInt32Env env (Int32.ofBitVec n) then
      fail s!"execFild 32 {he env} {n.toNat}" fails; fails := fails + 1
    if (execFild env 16 n16).map (Step.map Ext.ofBits) != Ext.ofInt16Env env (Int16.ofBitVec n16) then
      fail s!"execFild 16 {he env} {n16.toNat}" fails; fails := fails + 1
    let env := scopeEnvs[i % scopeEnvs.size]!
    checked := checked + 2
    if Masked.fld32Env env n != maskedOf env (execFld32 env n) then
      fail s!"Masked.fld32Env {he env} {n.toNat}" fails; fails := fails + 1
    if Masked.fildEnv env 32 n != maskedOf env (execFild env 32 n) then
      fail s!"Masked.fildEnv {he env} {n.toNat}" fails; fails := fails + 1
    checked := checked + 1
    if Masked.fld32Env {} n != X87.Env.ok (fld32 n) {} then
      fail s!"Env.ok fld32 {n.toNat}" fails; fails := fails + 1
  for (m, i) in inputs64.zipIdx do
    let env := envs[(i * 23 + 4) % ne]!
    let n := m.toBits
    checked := checked + 2
    if (execFld64 env n).map (Step.map Ext.ofBits) != Ext.ofF64Env env m then
      fail s!"execFld64 {he env} {n.toNat}" fails; fails := fails + 1
    if (execFild env 64 n).map (Step.map Ext.ofBits) != Ext.ofInt64Env env (Int64.ofBitVec n) then
      fail s!"execFild 64 {he env} {n.toNat}" fails; fails := fails + 1
    let env := scopeEnvs[i % scopeEnvs.size]!
    checked := checked + 1
    if Masked.fld64Env env n != maskedOf env (execFld64 env n) then
      fail s!"Masked.fld64Env {he env} {n.toNat}" fails; fails := fails + 1
  -- a sequence: `runSeq` composes the steps and stops at the first `none`,
  -- and `Sticky.step` keeps the sticky flags it is given
  for ((x, y), i) in pairs80.zipIdx do
    if i % 8 != 0 then continue
    let a := x.toBits
    let b := y.toBits
    let env := scopeEnvs[(i / 8) % scopeEnvs.size]!
    let s1 := Masked.Sticky.step fun e => Masked.arithRegEnv e .mul a b
    let s2 := Masked.Sticky.step fun e => Masked.fsqrtEnv e a
    let s3 : X87.Env → Option X87.Env := fun e => Masked.fcomEnv e a b
    let manual := (s1 env).bind fun e1 => (s2 e1).bind s3
    let leF (e e' : X87.Env) : Bool := (e.sw.flags ||| e'.sw.flags) == e'.sw.flags
    checked := checked + 5
    if Masked.runSeq [s1, s2, s3] env != manual then
      fail s!"Masked.runSeq {he env} {a.toNat} {b.toNat}" fails; fails := fails + 1
    if s1 env != (Masked.arithRegEnv env .mul a b).map Prod.snd then
      fail s!"Masked.Sticky.step {he env} {a.toNat} {b.toNat}" fails; fails := fails + 1
    if !(manual.all fun e' => leF env e') then
      fail s!"Masked.Sticky.step flags {he env} {a.toNat} {b.toNat}" fails; fails := fails + 1
    if Masked.runSeq [] env != some env then fail s!"Masked.runSeq [] {he env}" fails; fails := fails + 1
    -- leaving the scope (precision control double) stops the sequence
    if Masked.runSeq [s1, fun e => some (e.fldcw (mkCW 2 0 0x3F)), s2] env != none then
      fail s!"Masked.runSeq out of scope {he env} {a.toNat} {b.toNat}" fails; fails := fails + 1
  -- `fnclex`: clears the flags, `ES` and `B`, keeps `C0`–`C3` and the control
  -- word, and lets the next instruction run
  for env in envs do
    let pend : X87.Env :=
      { env with sw := { env.sw with flags := { invalid := true, overflow := true }, es := true, b := true,
                                     c0 := true, c2 := true } }
    let e := pend.fnclex
    checked := checked + 3
    if e.fnstsw != pend.fnstsw &&& 0x4700#16 then fail s!"fnclex fnstsw {he env}" fails; fails := fails + 1
    if e.cw != pend.cw || e.sw.flags != {} || e.sw.es || e.sw.b then
      fail s!"fnclex fields {he env}" fails; fails := fails + 1
    if (execFld80 e 0).isSome != (pcOf env.cw).isSome then
      fail s!"fnclex then execFld80 {he env}" fails; fails := fails + 1
  -- `rcOfBits` against the rounding control of the control word (Intel SDM
  -- Vol. 1 §4.8.4: RC = 00 nearest, 01 down, 10 up, 11 toward zero)
  let rcAnswers : List (Bool × Bool × RoundingMode) :=
    [(false, false, .nearestEven), (true, false, .down), (false, true, .up), (true, true, .towardZero)]
  for (b10, b11, rm) in rcAnswers do
    let cw := mkCW 3 ((if b10 then 1 else 0) + (if b11 then 2 else 0)) 0x3F
    checked := checked + 1
    if rcOfBits b10 b11 != rm || rcMode cw != rm then
      fail s!"rcOfBits {b10} {b11}" fails; fails := fails + 1
  -- the instances: `default`, `DecidableEq` and `Repr` on known answers
  let s1 : Step Nat := ⟨some 3, { c1 := true }, true⟩
  let s2 : Step Nat := ⟨none, { c1 := true }, false⟩
  let reprS := toString (repr s1)
  let reprE := toString (repr ({ cw := 0x027F } : X87.Env))
  checked := checked + 7
  if (default : X87.Env) != X87.Env.default || (default : X87.Env).cw != 0x037F#16 then
    fail "instInhabitedEnv" fails; fails := fails + 1
  if (default : SW) != {} || (default : SW).toBits != 0#16 then fail "instInhabitedSW" fails; fails := fails + 1
  if !(decide (s1 = s1)) || decide (s1 = s2) || decide (s1 = { s1 with pops := false }) then
    fail "instDecidableEqStep" fails; fails := fails + 1
  if s1.map (· + 1) != ⟨some 4, { c1 := true }, true⟩ || s2.map (· + 1) != ⟨none, { c1 := true }, false⟩ then
    fail "Step.map" fails; fails := fails + 1
  unless reprS.startsWith "{ dest := some 3," && (reprS.splitOn "c1 := true").length == 2 &&
      (reprS.splitOn "pops := true").length == 2 do
    fail s!"instReprStep: {reprS}" fails; fails := fails + 1
  unless reprE.startsWith "{ cw := " && (reprE.splitOn "0x027f#16").length == 2 && (reprE.splitOn "sw := ").length == 2 do
    fail s!"instReprEnv: {reprE}" fails; fails := fails + 1
  if reprS == toString (repr s2) then fail "instReprStep distinct" fails; fails := fails + 1
  -- the 80-bit moves on known answers: `fld m80fp` and `fstp m80fp` copy
  -- the encoding unchanged, raise nothing and clear `C1` (Intel SDM, FLD and
  -- FST/FSTP: C1 is 0 when no stack fault occurs) and complete their stack
  -- operation (`pops`); the sticky flags and the other condition codes stay;
  -- with an unmasked exception pending they do not run
  let ready : X87.Env :=
    { cw := 0x037F, sw := { flags := { precision := true }, c1 := true, c0 := true, c3 := true } }
  let after : SW := { flags := { precision := true }, c1 := false, c0 := true, c3 := true }
  let pend : X87.Env := { cw := 0x037E, sw := { flags := { invalid := true }, es := true, b := true } }
  for x in [x80 0x3FFF 0x8000000000000000, x80 0x7FFF 0x8000000000000001, x80 0x0000 0x0000000000000001,
      x80 0x4000 0x4000000000000000, x80 0x8000 0] do
    let a := x.toBits
    let h := s!"{a.toNat}"
    checked := checked + 6
    if execFld80 ready a != some ⟨some a, after, true⟩ then fail s!"execFld80 known {h}" fails; fails := fails + 1
    if execFstp80 ready a != some ⟨some a, after, true⟩ then fail s!"execFstp80 known {h}" fails; fails := fails + 1
    if Ext.moveEnv ready x != some ⟨some x, after, true⟩ then fail s!"moveEnv known {h}" fails; fails := fails + 1
    if execFld80 pend a != none then fail s!"execFld80 pending {h}" fails; fails := fails + 1
    if execFstp80 pend a != none then fail s!"execFstp80 pending {h}" fails; fails := fails + 1
    if Ext.moveEnv pend x != none then fail s!"moveEnv pending {h}" fails; fails := fails + 1
  IO.println s!"x87-fast exec: {checked} checks, {fails} failures"
  return (checked, fails)

end X87ExecCheck
end HardwareFloatTest
