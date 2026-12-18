/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87Paths
import HardwareFloatTest.X87ArithHw

/-!
# Which inputs reach the x87 fallbacks (block `x87-paths`)

Test code only.  The path classifiers of `X87Paths.lean` say, for each
input of a compiled x87 dispatch, which fallbacks run; each classifier is
pinned to the dispatch by a theorem there (`_pin`/`_in`, with the skeleton
equal to the code by `rfl`).  This block evaluates them over the x87 edge
corpus and the random operands of the hardware differential test
(`X87ArithHw.corpusFor`, `randArgs`), in the four rounding modes, plus a few
targeted inputs, and fails when:

* a fallback runs on an input outside its documented classes (each class is
  a predicate on the operands, written from the encodings and the exact
  values, not from the classifier);
* an input whose operands are all normal reaches a fallback outside the
  classes that normal operands can have (a result just below the normal
  range or a rounding carry for `rndSlow`, an exact zero for `arithRef`
  and the memory operands, the all-ones root for `sqrtRef`, the `fma` cancellation or an exact zero for
  `fmaSlow`);
* a documented class is never exercised (a coverage gap).

The documented classes, per fallback:

* `rndSlow`: `R1` the result exponent `⌊log₂ c⌋ + j` is -16384 or -16383;
  `R2` the 64-bit truncation is all ones and the exponent is in the normal
  range (the rounding may carry into the next binade).
* `arithRef`: `A1` an operand is a zero, an infinity or a NaN (for the
  operand form `opB`, also a marked or unsupported operand); `A2` the exact
  result is zero (`x + (-x)`).
* `mem32`, `mem64`: `M1` a zero, subnormal, infinite or NaN memory operand
  with a supported register; `M2` a normal memory operand with a supported
  register and an `A1`/`A2` pair; `M3` (`fcom m32fp`/`m64fp`) a normal
  memory operand against a register that is not normal.
* `memInt`: `M2` on the loaded integer.
* `sqrtRef`: `S1` a supported zero, infinite, NaN or denormal register;
  `S2` (operand form) a marked or unsupported operand; `S3` a positive
  normal register with an even biased exponent and a significand of all
  ones, whose root `⌊√N⌋` is `2^64 - 1` (the kernel declines it).
* `fmaSlow`: `F1` a zero, infinite, NaN or unsupported operand (from the
  encodings, not from `finW`); `F2` the cancellation: addend 65 quanta above the product,
  opposite signs; `F3` an exact zero result.
* `compare`: `C1` a register (or operand) that is not normal (or is
  marked).
* `fcomM32`, `fcomM64`: `D1` a zero, subnormal, infinite or NaN memory
  operand.
* `Ref.fist`: `W1` a width outside `[1, 64]`.
* `Ref.ofInt`: `I1` a magnitude of at least `2^128`.
-/

namespace HardwareFloatTest.X87PathCount

open IEEEFloat IEEEFloat.Fast X86Float X86Float.X87 X86Float.X87.Fast
open HardwareFloatTest.X87Paths HardwareFloatTest.X87Hw HardwareFloatTest.X87Arith

/-! ## Encoding classes (from the bits) -/

def beOf (x : F80) : Nat := (x.toNat >>> 64) % 2 ^ 15
def jOf (x : F80) : Bool := x.toNat.testBit 63
def mOf (x : F80) : Nat := x.toNat % 2 ^ 64
def fracOf (x : F80) : Nat := x.toNat % 2 ^ 63

def isUnsupported (x : F80) : Bool := beOf x != 0 && !jOf x
def isZero (x : F80) : Bool := beOf x == 0 && mOf x == 0
def isDenormal (x : F80) : Bool := beOf x == 0 && !jOf x && mOf x != 0
def isNormal (x : F80) : Bool := beOf x != 0 && beOf x != 0x7FFF && jOf x
def isInfNaN (x : F80) : Bool := beOf x == 0x7FFF && jOf x
/-- A zero, an infinity or a NaN (supported). -/
def isSpecial (x : F80) : Bool := isZero x || isInfNaN x

def bin32Special (m : BitVec 32) : Bool := let be := (m.toNat >>> 23) % 256; be == 0 || be == 255
def bin64Special (m : BitVec 64) : Bool := let be := (m.toNat >>> 52) % 2048; be == 0 || be == 2047

/-- `R1`/`R2` of a rounding input. -/
def rndClass (c : U128) (j : Int) : Option String :=
  let n := c.toNat
  let L := Nat.log2 n
  let E : Int := (L : Int) + j
  if n == 0 then none
  else if E == -16384 || E == -16383 then some "R1"
  else if 64 ≤ L && n / 2 ^ (L - 63) == 2 ^ 64 - 1 && -16382 ≤ E && E ≤ 16383 then some "R2"
  else none

def twoIn (op : ArithOp) (x y : F80) : Option (Bool × U128 × Int) :=
  match finW (Ext.ofBits x), finW (Ext.ofBits y) with
  | some (s1, e1, m1, _), some (s2, e2, m2, _) => opIn op s1 e1 m1 s2 e2 m2
  | _, _ => none

def fmaInOf (x y z : F80) : Option (Bool × U128 × Int) :=
  match finW (Ext.ofBits x), finW (Ext.ofBits y), finW (Ext.ofBits z) with
  | some (s1, e1, m1, _), some (s2, e2, m2, _), some (s3, e3, m3, _) =>
    fmaIn s1 e1 m1 s2 e2 m2 s3 e3 m3
  | _, _, _ => none

def rndOf (i : Option (Bool × U128 × Int)) : Option String :=
  i.bind fun (_, c, j) => rndClass c j

/-- The normalized exponent and significand of a finite nonzero register:
`m · 2^(e - 16446)` with `2^63 ≤ m < 2^64`. -/
def normParts (x : F80) : Option (Bool × Int × Nat) :=
  if isNormal x || isDenormal x || (beOf x == 0 && jOf x) then
    let m := mOf x
    let k := 63 - Nat.log2 m
    some (x.toNat.testBit 79, (max (beOf x) 1 : Nat) - (k : Int), m * 2 ^ k)
  else none

/-- The exact result of an arithmetic operation on two finite nonzero
registers is zero: equal magnitudes, and opposite signs for a sum. -/
def exactZero (op : ArithOp) (x y : F80) : Bool :=
  match normParts x, normParts y with
  | some (s1, e1, m1), some (s2, e2, m2) =>
    e1 == e2 && m1 == m2 &&
      match op with
      | .add => s1 != s2
      | .sub | .subr => s1 == s2
      | _ => false
  | _, _ => false

/-- `x · y + z = 0` exactly, for finite nonzero registers. -/
def fmaZero (x y z : F80) : Bool :=
  match normParts x, normParts y, normParts z with
  | some (s1, e1, m1), some (s2, e2, m2), some (s3, e3, m3) =>
    let qp := e1 + e2 - 32892
    let q3 := e3 - 16446
    let k := min qp q3
    (s1 != s2) != s3 && m1 * m2 * 2 ^ (qp - k).toNat == m3 * 2 ^ (q3 - k).toNat
  | _, _, _ => false

/-- `F2`: the addend 65 quanta above the product, with the opposite sign. -/
def fmaCancel (x y z : F80) : Bool :=
  match normParts x, normParts y, normParts z with
  | some (s1, e1, _), some (s2, e2, _), some (s3, e3, _) =>
    (s1 != s2) != s3 && (e3 - 16446) - (e1 + e2 - 32892) == 65
  | _, _, _ => false

/-! ## The tally -/

structure Tally where
  counts : Std.HashMap (String × String) Nat := {}
  fails : Nat := 0
  log : Array String := #[]
  /-- The failures by kind (a fallback and how it failed). -/
  kinds : Std.HashMap String Nat := {}
  evals : Nat := 0

def Tally.note (t : Tally) (fb klass : String) : Tally :=
  { t with counts := t.counts.insert (fb, klass) (t.counts.getD (fb, klass) 0 + 1) }

/-- A failure of kind `kind`; the first five of each kind are logged. -/
def Tally.fail (t : Tally) (kind msg : String) : Tally :=
  let n := t.kinds.getD kind 0
  { t with fails := t.fails + 1, kinds := t.kinds.insert kind (n + 1),
           log := if n < 5 then t.log.push s!"{kind}: {msg}" else t.log }

/-- Record that fallback `fb` ran on an input of class `klass?` (`none`:
outside every documented class); `normal`: all operands normal, where only
`normalOk` classes may occur. -/
def Tally.hit (t : Tally) (fb : String) (klass? : Option String) (normal : Bool) (what : String) :
    Tally :=
  match klass? with
  | none =>
    t.fail s!"{fb} runs outside its documented classes{if normal then " on normal operands" else ""}"
      what
  | some klass =>
    let t := t.note fb klass
    if normal && !["R1", "R2", "A2", "M2", "S3", "F2", "F3"].contains klass then
      t.fail s!"{fb} ({klass}) runs on normal operands" what
    else t

/-- The documented classes, per fallback; each must be exercised. -/
def documented : List (String × String) :=
  [("rndSlow", "R1"), ("rndSlow", "R2"), ("arithRef", "A1"), ("arithRef", "A2"),
   ("mem32", "M1"), ("mem32", "M2"), ("mem32", "M3"), ("mem64", "M1"), ("mem64", "M2"),
   ("mem64", "M3"), ("memInt", "M2"),
   ("sqrtRef", "S1"), ("sqrtRef", "S2"), ("sqrtRef", "S3"),
   ("fmaSlow", "F1"), ("fmaSlow", "F2"), ("fmaSlow", "F3"),
   ("compare", "C1"), ("fcomM32", "D1"), ("fcomM64", "D1"), ("Ref.fist", "W1"), ("Ref.ofInt", "I1")]

def modes : List RoundingMode := [.nearestEven, .down, .up, .towardZero]

/-! ## The sites -/

/-- `arithReg` and the operand form `opB` on two registers. -/
def regArith (t : Tally) (op : ArithOp) (rm : RoundingMode) (x y : F80) : Tally := Id.run do
  let what := s!"{repr op} {repr rm} {x.toNat} {y.toNat}"
  let normal := isNormal x && isNormal y
  let a1 := isSpecial x || isSpecial y
  let klass := fun (_ : Unit) => if a1 then some "A1" else if exactZero op x y then some "A2" else none
  let mut t := { t with evals := t.evals + 1 }
  if twoRndCls op rm (.ofBits x) (.ofBits y) then t := t.hit "rndSlow" (rndOf (twoIn op x y)) normal what
  if arithRegRefCls op rm (.ofBits x) (.ofBits y) then t := t.hit "arithRef" (klass ()) normal what
  -- the operand form
  let ox := reg x
  let oy := reg y
  let marked := match ox, oy with | some (_, false), some (_, false) => false | _, _ => true
  if opBRndCls op rm ox oy then t := t.hit "rndSlow" (rndOf (twoIn op x y)) normal what
  if opBCls op rm ox oy then
    t := t.hit "arithRef" (if a1 || marked then some "A1" else if exactZero op x y then some "A2" else none)
      normal s!"opB {what}"
  return t

def memArith32 (t : Tally) (op : ArithOp) (rm : RoundingMode) (x : F80) (m : BitVec 32) : Tally :=
  Id.run do
  let what := s!"m32 {repr op} {repr rm} {x.toNat} {m.toNat}"
  let y := (Fast.fld32 (.ofBits m)).1.toBits
  let normal := isNormal x && !bin32Special m
  let mut t := { t with evals := t.evals + 1 }
  if m32RndCls op rm (.ofBits x) (.ofBits m) then t := t.hit "rndSlow" (rndOf (twoIn op x y)) normal what
  if m32Cls op rm (.ofBits x) (.ofBits m) then
    let klass := if isUnsupported x then none
      else if bin32Special m then some "M1"
      else if isSpecial x || exactZero op x y then some "M2" else none
    t := t.hit "mem32" klass normal what
    t := t.hit "arithRef" (if isSpecial x || bin32Special m then some "A1"
      else if exactZero op x y then some "A2" else none) normal what
  return t

def memArith64 (t : Tally) (op : ArithOp) (rm : RoundingMode) (x : F80) (m : BitVec 64) : Tally :=
  Id.run do
  let what := s!"m64 {repr op} {repr rm} {x.toNat} {m.toNat}"
  let y := (Fast.fld64 (.ofBits m)).1.toBits
  let normal := isNormal x && !bin64Special m
  let mut t := { t with evals := t.evals + 1 }
  if m64RndCls op rm (.ofBits x) (.ofBits m) then t := t.hit "rndSlow" (rndOf (twoIn op x y)) normal what
  if m64Cls op rm (.ofBits x) (.ofBits m) then
    let klass := if isUnsupported x then none
      else if bin64Special m then some "M1"
      else if isSpecial x || exactZero op x y then some "M2" else none
    t := t.hit "mem64" klass normal what
    t := t.hit "arithRef" (if isSpecial x || bin64Special m then some "A1"
      else if exactZero op x y then some "A2" else none) normal what
  return t

def intArith (t : Tally) (op : ArithOp) (rm : RoundingMode) (w : Nat) (x : F80) (n : BitVec w) :
    Tally := Id.run do
  let what := s!"i{w} {repr op} {repr rm} {x.toNat} {n.toNat}"
  let y := (Fast.fild w n).1.toBits
  let normal := isNormal x && n.toInt != 0
  let mut t := { t with evals := t.evals + 1 }
  if intRndClsW prod op rm w (.ofBits x) n then
    t := t.hit "rndSlow" ((rndOf (twoIn op x y)).orElse fun _ =>
      if w ≤ 64 then none else rndClass (u128Of n.toInt.natAbs) 0) normal what
  if intClsW prod op rm w (.ofBits x) n then
    let a1 := isSpecial x || isSpecial y
    let a2 := exactZero op x y
    t := t.hit "memInt" (if !isUnsupported x && (a1 || a2) then some "M2" else none) normal what
    t := t.hit "arithRef" (if a1 then some "A1" else if a2 then some "A2" else none) normal what
  if fildRefCls w n then
    t := t.hit "Ref.ofInt" (if 2 ^ 128 ≤ n.toInt.natAbs then some "I1" else none) false what
  return t

def sqrtSite (t : Tally) (rm : RoundingMode) (x : F80) : Tally := Id.run do
  let what := s!"sqrt {repr rm} {x.toNat}"
  let mut t := { t with evals := t.evals + 1 }
  let s1 := isSpecial x || isDenormal x
  let s3 := isNormal x && !x.toNat.testBit 79 && beOf x % 2 == 0 && mOf x == 2 ^ 64 - 1
  if fsqrtCls rm (.ofBits x) then
    t := t.hit "sqrtRef" (if s1 then some "S1" else if s3 then some "S3" else none) (isNormal x) what
  if sqrtOpCls rm (reg x) then
    let s2 := match reg x with | some (_, false) => false | _ => true
    t := t.hit "sqrtRef" (if s1 then some "S1" else if s2 then some "S2"
      else if s3 then some "S3" else none) (isNormal x)
      s!"operand {what}"
  return t

def fmaSite (t : Tally) (rm : RoundingMode) (x y z : F80) : Tally := Id.run do
  let what := s!"fma {repr rm} {x.toNat} {y.toNat} {z.toNat}"
  let normal := isNormal x && isNormal y && isNormal z
  let mut t := { t with evals := t.evals + 1 }
  if fmaRndCls rm (.ofBits x) (.ofBits y) (.ofBits z) then t := t.hit "rndSlow" (rndOf (fmaInOf x y z)) normal what
  if fmaCls rm (.ofBits x) (.ofBits y) (.ofBits z) then
    -- from the encodings, not from the kernel's own test `finW`
    let sp (a : F80) := isZero a || isInfNaN a || isUnsupported a
    let f1 := sp x || sp y || sp z
    let f3 := fmaZero x y z
    t := t.hit "fmaSlow" (if f1 then some "F1" else if fmaCancel x y z then some "F2"
      else if f3 then some "F3" else none) normal what
  return t

def cmpSite (t : Tally) (x y : F80) : Tally := Id.run do
  let what := s!"cmp {x.toNat} {y.toNat}"
  let mut t := { t with evals := t.evals + 1 }
  let c1 := !isNormal x || !isNormal y
  if cmpCls (.ofBits x) (.ofBits y) then t := t.hit "compare" (if c1 then some "C1" else none) (!c1) what
  if compareCls (reg x) (reg y) then
    let marked := match reg x, reg y with | some (_, false), some (_, false) => false | _, _ => true
    t := t.hit "compare" (if c1 || marked then some "C1" else none) (!c1) s!"operand {what}"
  return t

def fcom32Site (t : Tally) (x : F80) (m : BitVec 32) : Tally := Id.run do
  let what := s!"fcom m32 {x.toNat} {m.toNat}"
  let mut t := { t with evals := t.evals + 1 }
  let normal := isNormal x && !bin32Special m
  if fcomM32Cls (.ofBits m) then t := t.hit "fcomM32" (if bin32Special m then some "D1" else none) normal what
  if fcomM32CmpCls (.ofBits x) (.ofBits m) then
    t := t.hit "compare" (if !isNormal x then some "C1" else none) normal what
    t := t.hit "mem32" (if !isNormal x && !bin32Special m then some "M3" else none) normal what
  return t

def fcom64Site (t : Tally) (x : F80) (m : BitVec 64) : Tally := Id.run do
  let what := s!"fcom m64 {x.toNat} {m.toNat}"
  let mut t := { t with evals := t.evals + 1 }
  let normal := isNormal x && !bin64Special m
  if fcomM64Cls (.ofBits m) then t := t.hit "fcomM64" (if bin64Special m then some "D1" else none) normal what
  if fcomM64CmpCls (.ofBits x) (.ofBits m) then
    t := t.hit "compare" (if !isNormal x then some "C1" else none) normal what
    t := t.hit "mem64" (if !isNormal x && !bin64Special m then some "M3" else none) normal what
  return t

def fistSite (t : Tally) (w : Nat) : Tally :=
  let t := { t with evals := t.evals + 1 }
  if fistCls w then t.hit "Ref.fist" (if w = 0 ∨ 64 < w then some "W1" else none) false s!"fist {w}"
  else t

def ofIntSite (t : Tally) (rm : RoundingMode) (n : Int) : Tally := Id.run do
  let what := s!"ofInt {repr rm} {n}"
  let mut t := { t with evals := t.evals + 1 }
  if ofIntRefCls n then t := t.hit "Ref.ofInt" (if 2 ^ 128 ≤ n.natAbs then some "I1" else none) false what
  if ofIntKRndCls rm n then
    t := t.hit "rndSlow" (if 2 ^ 64 ≤ n.natAbs then rndClass (u128Of n.natAbs) 0 else none) true what
  return t

/-! ## The inputs -/

def f (x : Nat) : F80 := BitVec.ofNat 80 x

/-- Run every site on one hardware op's operand tuple. -/
def runOp (t : Tally) (op : X87Arith.Op) (rm : RoundingMode) (v : Array Nat) : Tally :=
  let a := f (v[0]?.getD 0)
  let b := v[1]?.getD 0
  match op.family, op.args with
  | "arith", [.f80, k] =>
    (([ArithOp.add, .sub, .subr, .mul, .div, .divr].find? fun o =>
        Form.all.any fun fm => fm.opName o == op.name).map fun o =>
      match k with
      | .f80 => regArith t o rm a (f b)
      | .f32 => memArith32 t o rm a (BitVec.ofNat 32 b)
      | .f64 => memArith64 t o rm a (BitVec.ofNat 64 b)
      | .int w => intArith t o rm w a (BitVec.ofNat w b)).getD t
  | "sqrt", _ | "lib", [.f80] => sqrtSite t rm a
  | "cmp", [.f80, .f80] => cmpSite t a (f b)
  | "cmp", [.f80, .f32] => fcom32Site t a (BitVec.ofNat 32 b)
  | "cmp", [.f80, .f64] => fcom64Site t a (BitVec.ofNat 64 b)
  | "lib", [.f80, .f80, .f80] => fmaSite t rm a (f b) (f (v[2]?.getD 0))
  | _, _ => t

/-- Targeted inputs: the widths and magnitudes the hardware corpus does not
have, and one representative of each documented class. -/
def targeted (t : Tally) : Tally := Id.run do
  let one := f (mk80 false 16383 true 0)
  let mone := f (mk80 true 16383 true 0)
  let mut t := t
  for w in [0, 1, 16, 32, 64, 65, 100, 128] do t := fistSite t w
  for rm in modes do
    for n in [(2 : Int) ^ 64, 2 ^ 66 - 1, -(2 ^ 66 - 1), 2 ^ 127 + 2 ^ 63 + 1, 2 ^ 128, -(2 ^ 130), 2 ^ 200] do
      t := ofIntSite t rm n
    for w in [100, 128, 200] do
      for n in [(2 : Int) ^ 66 - 1, 2 ^ 99 + 7, -(2 ^ 99), 3] do
        t := intArith t .add rm w one (BitVec.ofInt w n)
    t := intArith t .add rm 200 one (BitVec.ofInt 200 (2 ^ 150 + 1))
    -- x + (-x), 1 · 1 - 4 (the cancellation), 1 · 1 - 1
    t := regArith t .add rm one mone
    t := fmaSite t rm one one (f (mk80 true 16385 true 0))
    t := fmaSite t rm one one mone
    -- an unsupported register (biased exponent 1, integer bit clear) with a
    -- memory operand: the memory operand is never read (`slowO` forces it
    -- only for a supported register), so no memory fallback runs
    let uns := f (mk80 false 1 false (2 ^ 62))
    let only (t' : Tally) (what : String) : Tally :=
      if t'.counts.isEmpty && t'.fails == 0 then t
      else t.fail "a fallback runs on an unsupported register" what
    t := only (memArith32 {} .add rm uns 0x3F800000#32) "binary32 1.0 + unsupported"
    t := only (memArith64 {} .add rm uns 0x3FF0000000000000#64) "binary64 1.0 + unsupported"
    t := only (intArith {} .add rm 16 uns 1#16) "m16int 1 + unsupported"
    -- a 130-bit integer of magnitude at least 2^128 takes the reference
    -- conversion only, never the rounding
    let big : BitVec 130 := BitVec.ofInt 130 (2 ^ 128 + 2 ^ 66 - 1)
    if fildRndCls 130 big || !fildRefCls 130 big then
      t := t.fail "fild of 2^128 + 2^66 - 1 (130 bits) is not the reference alone" ""
    t := intArith t .add rm 130 one big
  return t

def run (n : Nat) (seed : UInt64) : Tally := Id.run do
  let mut t : Tally := targeted {}
  let mut g := Rng.ofSeed seed
  let mut seen : List String := []
  for op in X87Arith.opTable do
    unless ["arith", "sqrt", "cmp", "lib"].contains op.family do continue
    -- the register forms of one operation (and the comparison instructions
    -- on one operand kind) run the same sites
    let a := [ArithOp.add, .sub, .subr, .mul, .div, .divr].find? fun o =>
      Form.all.any fun fm => fm.opName o == op.name
    let key := s!"{op.family} {repr op.args} {repr a}"
    if seen.contains key then continue
    seen := key :: seen
    for v in corpusFor op do
      for rm in modes do t := runOp t op rm v
    for i in [0:n] do
      let (v, g') := (randArgs op).run g
      g := g'
      t := runOp t op (modes[i % 4]!) v
  return t

def check (n : Nat := 2000) : IO (Nat × Nat) := do
  let t := run n 0x87
  let mut fails := t.fails
  for l in t.log do IO.println s!"FAIL x87-paths {l}"
  for (kind, n) in t.kinds.toList do IO.println s!"FAIL x87-paths {n} inputs: {kind}"
  for (fb, klass) in documented do
    if t.counts.getD (fb, klass) 0 == 0 then
      fails := fails + 1
      IO.println s!"FAIL x87-paths coverage gap: {fb} class {klass} is never exercised"
  for ((fb, klass), _) in t.counts.toList do
    if !documented.contains (fb, klass) then
      fails := fails + 1; IO.println s!"FAIL x87-paths {fb} class {klass} is not documented"
  let summary := documented.map fun (fb, klass) => s!"{fb}/{klass} {t.counts.getD (fb, klass) 0}"
  IO.println s!"x87-paths: {t.evals} site evaluations; {", ".intercalate summary}"
  return (t.evals, fails)

end HardwareFloatTest.X87PathCount
