/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# The x87 observation reports against the library

A reader for the raw reports of `tests/hw/x87/observations/*/` (`pc.txt`,
`pcb.txt`, `unmasked.txt`, `c1.txt`; the format is in their header lines
and in `tests/hw/x87/obs.c`), and the check of one report line against
the `…Exec` functions of `X86Float.X87.Ext` (each equal to its
specification `X86Float.X87.exec…`).  Test code only.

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
    else if w.startsWith "[" || rest.any (·.startsWith "cw=") then
      let (op, kvs) ← if w.startsWith "[" then
          match rest with | op :: kvs => some (op, kvs) | [] => none
        else some (w, rest)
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

def f80 (n : Nat) : Ext := Ext.ofBits (BitVec.ofNat 80 n)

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
def regCheck (o : Obs) (s : Step Ext) (inR7 : Bool) (orig : Nat) (topIfPop topNoPop : Nat) : List String :=
  let d := match s.dest with | some v => v.toBits.toNat | none => orig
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

/-- Check a store of a `w`-bit word, whose bits are `toN`. -/
def memCheck {α : Type} (w : Nat) (toN : α → Nat) (o : Obs) (s : Step α) (popping : Bool) :
    List String :=
  let d := match s.dest with | some v => toN v | none => memSentinel w
  eqOpt "mem" d o.mem ++
  (match o.top with
   | some t => let e := if popping && s.pops then 0 else 7
     if t != e then [s!"top spec={e} hw={t}"] else []
   | none => [])

/-- Check a load: pushed exactly when written. -/
def fldCheck (o : Obs) (s : Step Ext) : List String :=
  eqOpt "R7" (match s.dest with | some v => v.toBits.toNat | none => 0x7fffa5a5a5a5a5a5a5a5) o.r7 ++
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
      return fin (Ext.arithExec env aop (f80 b) a) fun s => regCheck o s true b 7 6
    match parts.getD 1 "" with
    | "st0i" => return fin (Ext.arithExec env aop a (f80 b)) fun s => regCheck o s false (a.toBits.toNat) 6 6
    | "sti0" => return fin (Ext.arithExec env aop (f80 b) a) fun s => regCheck o s true b 6 6
    | "m32" => return fin (Ext.arithF32Exec env aop a (.ofBits (BitVec.ofNat 32 b))) fun s => regCheck o s true a.toBits.toNat 7 7
    | "m64" => return fin (Ext.arithF64Exec env aop a (.ofBits (BitVec.ofNat 64 b))) fun s => regCheck o s true a.toBits.toNat 7 7
    | "mi32" => return fin (Ext.arithInt32Exec env aop a (Int32.ofBitVec (BitVec.ofNat 32 b))) fun s => regCheck o s true a.toBits.toNat 7 7
    | "mi16" => return fin (Ext.arithInt16Exec env aop a (Int16.ofBitVec (BitVec.ofNat 16 b))) fun s => regCheck o s true a.toBits.toNat 7 7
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
  | "fsqrt" => return fin (Ext.sqrtExec env a) fun s => regCheck o s true a.toBits.toNat 7 7
  | "fld32" => return fin (Ext.ofF32Exec env (.ofBits (BitVec.ofNat 32 b))) (fldCheck o)
  | "fld64" => return fin (Ext.ofF64Exec env (.ofBits (BitVec.ofNat 64 b))) (fldCheck o)
  | "fild16" => return fin (Ext.ofInt16Exec env (Int16.ofBitVec (BitVec.ofNat 16 b))) fun s => regCheck o s true 0x7fffa5a5a5a5a5a5a5a5 7 7
  | "fild32" => return fin (Ext.ofInt32Exec env (Int32.ofBitVec (BitVec.ofNat 32 b))) fun s => regCheck o s true 0x7fffa5a5a5a5a5a5a5a5 7 7
  | "fild64" => return fin (Ext.ofInt64Exec env (Int64.ofBitVec (BitVec.ofNat 64 b))) fun s => regCheck o s true 0x7fffa5a5a5a5a5a5a5a5 7 7
  | "fchs" => return fin (Ext.negExec env a) fun s => regCheck o s true a.toBits.toNat 7 7
  | "fabs" => return fin (Ext.absExec env a) fun s => regCheck o s true a.toBits.toNat 7 7
  | "fld80" => return fin (Ext.moveExec env (f80 b)) (fldCheck o)
  | "fstp80" => return fin (Ext.moveExec env a) fun s => memCheck 80 (·.toBits.toNat) o s true
  | "frndint" => return .skipped "frndint (out of scope: PLAN)"
  | "fxam" => return fin (Ext.fxamExec env a) fun _ => []
  | "fst32" => return fin (Ext.toF32Exec env a) fun s => memCheck 32 (·.toBits.toNat) o s false
  | "fstp32" => return fin (Ext.toF32Exec env a) fun s => memCheck 32 (·.toBits.toNat) o s true
  | "fst64" => return fin (Ext.toF64Exec env a) fun s => memCheck 64 (·.toBits.toNat) o s false
  | "fstp64" => return fin (Ext.toF64Exec env a) fun s => memCheck 64 (·.toBits.toNat) o s true
  | "fist16" => return fin (Ext.cvt16Exec env a) fun s => memCheck 16 (·.toUInt16.toNat) o s false
  | "fist32" => return fin (Ext.cvt32Exec env a) fun s => memCheck 32 (·.toUInt32.toNat) o s false
  | "fistp16" => return fin (Ext.cvt16Exec env a) fun s => memCheck 16 (·.toUInt16.toNat) o s true
  | "fistp32" => return fin (Ext.cvt32Exec env a) fun s => memCheck 32 (·.toUInt32.toNat) o s true
  | "fistp64" => return fin (Ext.cvt64Exec env a) fun s => memCheck 64 (·.toUInt64.toNat) o s true
  | "fisttp16" => return fin (Ext.cvtt16Exec env a) fun s => memCheck 16 (·.toUInt16.toNat) o s true
  | "fisttp32" => return fin (Ext.cvtt32Exec env a) fun s => memCheck 32 (·.toUInt32.toNat) o s true
  | "fisttp64" => return fin (Ext.cvtt64Exec env a) fun s => memCheck 64 (·.toUInt64.toNat) o s true
  | "ftst" => return fin (Ext.ftstExec env a) fun s => cmp1Check s 0
  | "fcom_m32" => return fin (Ext.fcomF32Exec env a (.ofBits (BitVec.ofNat 32 b))) fun s => cmp1Check s 0
  | "fcom_m64" => return fin (Ext.fcomF64Exec env a (.ofBits (BitVec.ofNat 64 b))) fun s => cmp1Check s 0
  | "fcom_st1" => return fin (Ext.fcomExec env a (f80 b)) fun s => cmpCheck s 0 false
  | "fcomp_st1" => return fin (Ext.fcomExec env a (f80 b)) fun s => cmpCheck s 1 false
  | "fcompp" => return fin (Ext.fcomExec env a (f80 b)) fun s => cmpCheck s 2 false
  | "fucom_st1" => return fin (Ext.fucomExec env a (f80 b)) fun s => cmpCheck s 0 false
  | "fucomp_st1" => return fin (Ext.fucomExec env a (f80 b)) fun s => cmpCheck s 1 false
  | "fucompp" => return fin (Ext.fucomExec env a (f80 b)) fun s => cmpCheck s 2 false
  | "fcomi" => return fin (Ext.fcomiExec env a (f80 b)) fun s => cmpCheck s 0 true
  | "fcomip" => return fin (Ext.fcomiExec env a (f80 b)) fun s => cmpCheck s 1 true
  | "fucomi" => return fin (Ext.fucomiExec env a (f80 b)) fun s => cmpCheck s 0 true
  | "fucomip" => return fin (Ext.fucomiExec env a (f80 b)) fun s => cmpCheck s 1 true
  | _ => return .skipped op


/-! ## `cwseq.txt`: `fldcw` after a masked flag -/

/-- One `cwseq` line: the case tag (which operation), the three control
words, the operands and the three status words read (`0xEEEE`: the step did
not run), whether and where a fault arrived, and the fault context's or the
final image's control and status words. -/
structure CwObs where
  tag : String
  cws : List Nat
  a : Nat
  b : Nat
  sws : List Nat
  fault : Bool
  at? : Option Nat
  fcw : Nat
  fsw : Nat
deriving Repr, Inhabited

def parseCwseq? (line : String) : Option CwObs := do
  let ws := (line.splitOn " ").filter (· ≠ "")
  let tag :: "cwseq" :: _ :: kvs := ws | none
  let get (k : String) : Option String :=
    (kvs.find? (·.startsWith (k ++ "="))).map (·.drop (k.length + 1) |>.toString)
  let num (k : String) : Option Nat := (get k).bind hexNat?
  some { tag := (tag.drop 1).dropEnd 1 |>.toString,
         cws := [← num "cw0", ← num "cw1", ← num "cw2"], a := ← num "a", b := ← num "b",
         sws := [← num "sw0", ← num "sw1", ← num "sw2"], fault := (← get "fault") == "1",
         at? := num "at", fcw := ← num "fcw", fsw := ← num "fsw" }

/-- Check a `cwseq` line: the operation (`fdiv` or `fmul` of `ST(0) = a` by
`ST(1) = b`) under `cw0` from `fninit`, then `Env.fldcw` of `cw1` and `cw2`.
An `fldcw` with a fault pending (`Env.pending`) delivers it instead of
running (opcode `d9`), and the final `fwait` delivers a fault pending then
(`9b`).  `TOP` is masked out of the status words. -/
def checkCwseq (o : CwObs) : Verdict := Id.run do
  let aop ← match o.tag with
    | "IE" | "ZE" | "PE" => pure ArithOp.div
    | "DE" | "OE" | "UE" | "none" => pure ArithOp.mul
    | t => return .mismatch s!"unknown case {t}"
  let env : X87.Env := { cw := BitVec.ofNat 16 (o.cws.getD 0 0x37f) }
  let some s := Ext.arithExec env aop (f80 o.a) (f80 o.b) | return .unspecified
  let mask := 0xFFFF - 0x3800
  let mut e := env.after s
  let mut errs : List String := []
  let mut expect : List Nat := [e.sw.toBits.toNat]
  let mut faultAt : Option Nat := none
  for cw in o.cws.drop 1 do
    if faultAt.isSome then expect := expect ++ [0xeeee]
    else if e.pending then faultAt := some 0xd9; expect := expect ++ [0xeeee]
    else e := e.fldcw (BitVec.ofNat 16 cw); expect := expect ++ [e.sw.toBits.toNat]
  if faultAt.isNone && e.pending then faultAt := some 0x9b
  for (x, y, i) in expect.zip (o.sws.zip [0, 1, 2]) do
    let ok := if x == 0xeeee then y == 0xeeee else x &&& mask == y &&& mask
    if !ok then errs := errs ++ [s!"sw{i} spec={hx x} hw={hx y}"]
  if faultAt.isSome != o.fault then errs := errs ++ [s!"fault spec={faultAt.isSome} hw={o.fault}"]
  else if o.fault && faultAt != o.at? then errs := errs ++ [s!"fault at spec={faultAt.map hx} hw={o.at?.map hx}"]
  if e.cw.toNat != o.fcw then errs := errs ++ [s!"fcw spec={hx e.cw.toNat} hw={hx o.fcw}"]
  if e.sw.toBits.toNat &&& mask != o.fsw &&& mask then errs := errs ++ [s!"fsw spec={hx e.sw.toBits.toNat} hw={hx o.fsw}"]
  return verdictOf errs

/-- Tallies of a run. -/
structure Tally where
  total : Nat := 0
  ok : Nat := 0
  skipped : Nat := 0
  unspecified : Nat := 0
  mismatch : Nat := 0
  /-- Data rows (not blank, not `#`) that neither parser reads. -/
  unparsed : Nat := 0
  /-- Skips of anything but `frndint`, the one instruction out of scope. -/
  badSkips : Nat := 0
  firsts : Array String := #[]
  skippedOps : List String := []
deriving Inhabited

/-- The one expected skip. -/
def expectedSkip (why : String) : Bool := why.startsWith "frndint"

def Tally.note (t : Tally) (maxReport : Nat) (msg : String) : Tally :=
  if t.firsts.size < maxReport then { t with firsts := t.firsts.push msg } else t

def Tally.add (t : Tally) (maxReport : Nat) (loc : String) (line : String) : Tally :=
  let trimmed := line.trimAscii.toString
  let verdict? : Option Verdict :=
    if trimmed.isEmpty || trimmed.startsWith "#" then none
    else match parseCwseq? line with
      | some c => some (checkCwseq c)
      | none => match parse? line with
        | some o => some (check o)
        | none => some (.mismatch "unparsed")
  match verdict? with
  | none => t
  | some (.mismatch "unparsed") =>
    ({ t with unparsed := t.unparsed + 1 }).note maxReport s!"{loc}: {line}\n    unparsed data row"
  | some v =>
    let t := { t with total := t.total + 1 }
    match v with
    | .ok => { t with ok := t.ok + 1 }
    | .skipped op =>
      let ops := if t.skippedOps.contains op then t.skippedOps else op :: t.skippedOps
      let t := { t with skipped := t.skipped + 1, skippedOps := ops }
      if expectedSkip op then t
      else ({ t with badSkips := t.badSkips + 1 }).note maxReport s!"{loc}: {line}\n    unexpected skip ({op})"
    | .unspecified =>
      ({ t with unspecified := t.unspecified + 1 }).note maxReport s!"{loc}: {line}\n    unspecified (none)"
    | .mismatch why =>
      ({ t with mismatch := t.mismatch + 1 }).note maxReport s!"{loc}: {line}\n    {why}"

/-- Does the report fail?  A mismatch, an unparsed data row, a skip other
than `frndint`, an unspecified outcome, or no case checked at all. -/
def Tally.failed (t : Tally) : Bool :=
  t.mismatch > 0 || t.unparsed > 0 || t.badSkips > 0 || t.unspecified > 0 || t.ok == 0

end X86FloatTest.X87Obs
