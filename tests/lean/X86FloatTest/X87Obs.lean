/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# The milestone 20d observation reports against the specification

A reader for the raw reports of `tests/hw/x87/observations/*/` (`pc.txt`,
`pcb.txt`, `unmasked.txt`, `c1.txt`; the format is in their header lines
and in `tests/hw/x87/obs.c`), and the check of one report line against
`X86Float.X87.exec…`.  Test code only.

The stubs push the operands (`a` is `ST(0)`, `b` is `ST(1)`, or the memory
operand), preset `C3 C1 C0` to 1, and record the status word at once
(`sw`), `TOP`, the physical registers `R7` and `R6`, the memory
destination and RFLAGS.  The check compares:

* the status word, without `TOP` (bits 11–13);
* whether a fault was delivered at the stub's `fwait` with `ES`;
* the destination: the written value, or the operand or sentinel left
  in place when the specification writes nothing;
* `TOP`, from the popping rule of the specification;
* for `fcomi`/`fucomi`, `ZF PF CF`.

`frndint` is out of scope (PLAN) and is counted as skipped.
-/

namespace X86FloatTest.X87Obs
open IEEEFloat X86Float X86Float.X87

def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexNat? (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.foldl (fun acc c => if c == ':' then acc else acc.bind fun a => (hexVal? c).map (a * 16 + ·)) (some 0)

/-- One observation: the instruction, the control word, the operands as
written in the report, and what the machine recorded. -/
structure Obs where
  op : String
  cw : Nat
  a : Option Nat
  b : Option Nat
  sw : Nat
  fault : Option Bool := none
  top : Option Nat := none
  r7 : Option Nat := none
  r6 : Option Nat := none
  mem : Option Nat := none
  rfl : Option Nat := none
  /-- `pc.txt`/`pcb.txt`: the destination register. -/
  dest : Option Nat := none
deriving Repr, Inhabited

/-- Parse a `pc.txt`/`pcb.txt` line (`op cw a b dest sw`) or an
`unmasked.txt`/`c1.txt` line (`[case] op key=value …`). -/
def parse? (line : String) : Option Obs := do
  let ws := (line.splitOn " ").filter (· ≠ "")
  match ws with
  | [] => none
  | w :: rest =>
    if w.startsWith "#" then none
    else if w.startsWith "[" then
      let op :: kvs := rest | none
      let get (k : String) : Option String :=
        (kvs.find? (·.startsWith (k ++ "="))).map (·.drop (k.length + 1) |>.toString)
      let num (k : String) : Option Nat := (get k).bind hexNat?
      some { op, cw := ← num "cw", a := num "a", b := num "b", sw := ← num "sw",
             fault := (get "fault").map (· == "1"), top := (get "top").bind String.toNat?,
             r7 := num "R7", r6 := num "R6", mem := num "mem", rfl := num "rfl" }
    else
      let [cw, a, b, d, sw] := rest | none
      some { op := w, cw := ← hexNat? cw, a := hexNat? a, b := hexNat? b, dest := hexNat? d,
             sw := ← hexNat? sw }

/-- The environment of a stub: the control word, `C3 C1 C0` preset. -/
def env0 (cw : Nat) : X87.Env := { cw := BitVec.ofNat 16 cw, sw := { c0 := true, c1 := true, c3 := true } }

/-- The outcome of checking one line. -/
inductive Verdict where
  | ok
  | skipped (why : String)
  /-- The specification leaves the case unspecified (`none`). -/
  | unspecified
  | mismatch (why : String)
deriving Repr, Inhabited

def f80 (n : Nat) : F80 := BitVec.ofNat 80 n

def hx (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- Compare a step's status word with the observed one, apart from `TOP`. -/
def swCheck (o : Obs) (sw : SW) : List String :=
  let mask := 0xFFFF - 0x3800
  let s := sw.toBits.toNat
  (if s &&& mask != o.sw &&& mask then [s!"sw spec={hx s} hw={hx o.sw}"] else []) ++
  (match o.fault with
   | some f => if f != sw.es then [s!"fault spec={sw.es} hw={f}"] else []
   | none => [])

def eqOpt (what : String) (spec : Nat) (hw : Option Nat) : List String :=
  match hw with
  | some h => if h != spec then [s!"{what} spec={hx spec} hw={hx h}"] else []
  | none => []

/-- The arithmetic forms: the op and the register form. -/
def arithOf? (s : String) : Option ArithOp :=
  match s with
  | "fadd" => some .add | "fsub" => some .sub | "fsubr" => some .subr
  | "fmul" => some .mul | "fdiv" => some .div | "fdivr" => some .divr
  | _ => none

/-- Check a step with a register destination: `reg` is which physical
register holds the destination (`7` or `6`) and `orig` the value it held. -/
def regCheck (o : Obs) (s : Step F80) (inR7 : Bool) (orig : Nat) (topIfPop topNoPop : Nat) : List String :=
  let d := match s.dest with | some v => v.toNat | none => orig
  (match o.dest with
   | some h => if h != d then [s!"dest spec={hx d} hw={hx h}"] else []
   | none => eqOpt "dest" d (if inR7 then o.r7 else o.r6)) ++
  (match o.top with
   | some t => let e := if s.pops then topIfPop else topNoPop
     if t != e then [s!"top spec={e} hw={t}"] else []
   | none => [])

def verdictOf (errs : List String) : Verdict :=
  if errs.isEmpty then .ok else .mismatch (", ".intercalate errs)

/-- The sentinel of a memory destination. -/
def memSentinel (w : Nat) : Nat :=
  match w with | 16 => 0x5a5a | 32 => 0x7f8a5a5a | _ => 0x7ff5a5a5a5a5a5a5

def memCheck {w : Nat} (o : Obs) (s : Step (BitVec w)) (popping : Bool) : List String :=
  let d := match s.dest with | some v => v.toNat | none => memSentinel w
  eqOpt "mem" d o.mem ++
  (match o.top with
   | some t => let e := if popping && s.pops then 0 else 7
     if t != e then [s!"top spec={e} hw={t}"] else []
   | none => [])

/-- Check a load: pushed exactly when written. -/
def fldCheck (o : Obs) (s : Step F80) : List String :=
  eqOpt "R7" (match s.dest with | some v => v.toNat | none => 0x7fffa5a5a5a5a5a5a5a5) o.r7 ++
    (match o.top with
     | some t => if t != (if s.dest.isSome then 7 else 0) then [s!"top hw={t}"] else []
     | none => [])

/-- Check one observation. -/
def check (o : Obs) : Verdict := Id.run do
  let env := env0 o.cw
  let a := f80 (o.a.getD 0)
  let b := o.b.getD 0
  let fin {α : Type} (r : Option (Step α)) (k : Step α → List String) : Verdict :=
    match r with
    | none => .unspecified
    | some s => verdictOf (swCheck o s.sw ++ k s)
  let op := o.op
  let parts := op.splitOn "_"
  -- the arithmetic
  let base := if op.endsWith "p" && (arithOf? (op.dropEnd 1).toString).isSome then (op.dropEnd 1).toString
    else parts.headD ""
  if let some aop := arithOf? base then
    if op.endsWith "p" then
      return fin (execArithReg env aop (f80 b) a) fun s => regCheck o s true b 7 6
    match parts.getD 1 "" with
    | "st0i" => return fin (execArithReg env aop a (f80 b)) fun s => regCheck o s false (a.toNat) 6 6
    | "sti0" => return fin (execArithReg env aop (f80 b) a) fun s => regCheck o s true b 6 6
    | "m32" => return fin (execArithM32 env aop a (BitVec.ofNat 32 b)) fun s => regCheck o s true a.toNat 7 7
    | "m64" => return fin (execArithM64 env aop a (BitVec.ofNat 64 b)) fun s => regCheck o s true a.toNat 7 7
    | "mi32" => return fin (execArithInt env aop 32 a (BitVec.ofNat 32 b)) fun s => regCheck o s true a.toNat 7 7
    | "mi16" => return fin (execArithInt env aop 16 a (BitVec.ofNat 16 b)) fun s => regCheck o s true a.toNat 7 7
    | _ => return .skipped op
  let cmpCheck (s : Step (Bool × Bool × Bool)) (pops : Nat) (zpc : Bool) : List String :=
    (match o.top with
     | some t => let e := (if s.pops then 6 + pops else 6) % 8
       if t != e then [s!"top spec={e} hw={t}"] else []
     | none => []) ++
    (if zpc then
      let r := match s.dest with
        | some (z, p, c) => (if z then 0x40 else 0) + (if p then 4 else 0) + (if c then 1 else 0)
        | none => 4
      eqOpt "rfl" r o.rfl
    else [])
  let cmp1Check (s : Step (Bool × Bool × Bool)) (pops : Nat) : List String :=
    match o.top with
    | some t => let e := (if s.pops then 7 + pops else 7) % 8
      if t != e then [s!"top spec={e} hw={t}"] else []
    | none => []
  match op with
  | "fsqrt" => return fin (execFsqrt env a) fun s => regCheck o s true a.toNat 7 7
  | "fld32" => return fin (execFld32 env (BitVec.ofNat 32 b)) (fldCheck o)
  | "fld64" => return fin (execFld64 env (BitVec.ofNat 64 b)) (fldCheck o)
  | "fild16" => return fin (execFild env 16 (BitVec.ofNat 16 b)) fun s => regCheck o s true 0x7fffa5a5a5a5a5a5a5a5 7 7
  | "fild32" => return fin (execFild env 32 (BitVec.ofNat 32 b)) fun s => regCheck o s true 0x7fffa5a5a5a5a5a5a5a5 7 7
  | "fild64" => return fin (execFild env 64 (BitVec.ofNat 64 b)) fun s => regCheck o s true 0x7fffa5a5a5a5a5a5a5a5 7 7
  | "fchs" => return fin (execFchs env a) fun s => regCheck o s true a.toNat 7 7
  | "fabs" => return fin (execFabs env a) fun s => regCheck o s true a.toNat 7 7
  | "fld80" => return fin (execFld80 env (f80 b)) (fldCheck o)
  | "fstp80" => return fin (execFstp80 env a) fun s => memCheck o s true
  | "frndint" => return .skipped "frndint (out of scope: PLAN)"
  | "fxam" => return fin (execFxam env a) fun _ => []
  | "fst32" => return fin (execFst32 env a) fun s => memCheck o s false
  | "fstp32" => return fin (execFst32 env a) fun s => memCheck o s true
  | "fst64" => return fin (execFst64 env a) fun s => memCheck o s false
  | "fstp64" => return fin (execFst64 env a) fun s => memCheck o s true
  | "fist16" => return fin (execFist env 16 a) fun s => memCheck o s false
  | "fist32" => return fin (execFist env 32 a) fun s => memCheck o s false
  | "fistp16" => return fin (execFist env 16 a) fun s => memCheck o s true
  | "fistp32" => return fin (execFist env 32 a) fun s => memCheck o s true
  | "fistp64" => return fin (execFist env 64 a) fun s => memCheck o s true
  | "fisttp16" => return fin (execFisttp env 16 a) fun s => memCheck o s true
  | "fisttp32" => return fin (execFisttp env 32 a) fun s => memCheck o s true
  | "fisttp64" => return fin (execFisttp env 64 a) fun s => memCheck o s true
  | "ftst" => return fin (execFtst env a) fun s => cmp1Check s 0
  | "fcom_m32" => return fin (execFcomM32 env a (BitVec.ofNat 32 b)) fun s => cmp1Check s 0
  | "fcom_m64" => return fin (execFcomM64 env a (BitVec.ofNat 64 b)) fun s => cmp1Check s 0
  | "fcom_st1" => return fin (execFcom env a (f80 b)) fun s => cmpCheck s 0 false
  | "fcomp_st1" => return fin (execFcom env a (f80 b)) fun s => cmpCheck s 1 false
  | "fcompp" => return fin (execFcom env a (f80 b)) fun s => cmpCheck s 2 false
  | "fucom_st1" => return fin (execFucom env a (f80 b)) fun s => cmpCheck s 0 false
  | "fucomp_st1" => return fin (execFucom env a (f80 b)) fun s => cmpCheck s 1 false
  | "fucompp" => return fin (execFucom env a (f80 b)) fun s => cmpCheck s 2 false
  | "fcomi" => return fin (execFcomi env a (f80 b)) fun s => cmpCheck s 0 true
  | "fcomip" => return fin (execFcomi env a (f80 b)) fun s => cmpCheck s 1 true
  | "fucomi" => return fin (execFucomi env a (f80 b)) fun s => cmpCheck s 0 true
  | "fucomip" => return fin (execFucomi env a (f80 b)) fun s => cmpCheck s 1 true
  | _ => return .skipped op

/-- Tallies of a run. -/
structure Tally where
  total : Nat := 0
  ok : Nat := 0
  skipped : Nat := 0
  unspecified : Nat := 0
  mismatch : Nat := 0
  firsts : Array String := #[]
  skippedOps : List String := []
deriving Inhabited

def Tally.add (t : Tally) (maxReport : Nat) (loc : String) (line : String) : Tally :=
  match parse? line with
  | none => t
  | some o =>
    let t := { t with total := t.total + 1 }
    match check o with
    | .ok => { t with ok := t.ok + 1 }
    | .skipped op =>
      let ops := if t.skippedOps.contains op then t.skippedOps else op :: t.skippedOps
      { t with skipped := t.skipped + 1, skippedOps := ops }
    | .unspecified => { t with unspecified := t.unspecified + 1 }
    | .mismatch why =>
      let fs := if t.firsts.size < maxReport then t.firsts.push s!"{loc}: {line}\n    {why}" else t.firsts
      { t with mismatch := t.mismatch + 1, firsts := fs }

end X86FloatTest.X87Obs
