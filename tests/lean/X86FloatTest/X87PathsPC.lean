/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86FloatTest.X87Paths

/-!
# The x87 dispatch under precision control, with its fallbacks as parameters

Test code only; the milestone 20d counterpart of `X87Paths.lean`.  The
fallbacks of the compiled precision-control and `exec…` entry points are
the fields of `FBP`: the 20c fallbacks (`base`, read at precision control
extended, where the PC entry points are the 20c dispatch, and by the
memory operands), and the new ones: the reference rounding at single and
double `Fast.rndSlowP`, `Fast.arithRefP`, `Fast.sqrtRefP`, the reference
tininess test `Fast.tinySlow`, the specification's tininess and
bias-adjusted results `Fast.tinyRef`, `Fast.rebiasRef`, and
`Fast.storeTinyRef`.  Each dispatch has a skeleton reading its fallbacks
from an `FBP`; `prodP` holds the real ones and the `_k` theorems state that
the code is its skeleton at `prodP`.  Each fallback has a classifier and a
pin theorem (`_pin`, `_ref`, `_rnd`, …): when the classifier is `false`
the skeleton's result does not depend on that fallback.

At the `exec…` level the classifiers follow `resolveF`: the tininess
thunk is forced only past the invalid, zero-divide, denormal and overflow
exceptions with underflow unmasked (`tinyForced`), and the bias-adjusted
result only for an unmasked overflow (`ovfBranch`, shift `-24576`) or an
unmasked underflow on a tiny result (shift `+24576`); `resolveF_congr`
states that nothing else is read.

`X87PathCountPC.lean` evaluates the classifiers over the 20d corpus.
-/

namespace X86FloatTest.X87PathsPC

open IEEEFloat IEEEFloat.Fast X86Float X86Float.X87 X86Float.X87.Fast X86FloatTest.X87Paths

/-- The fallbacks under precision control. -/
structure FBP where
  base : FB
  rndSlowP : Precision → RoundingMode → Bool → U128 → Int → F80 × Status
  arithRefP : ArithOp → Precision → RoundingMode → Operand → Operand → F80 × Status
  sqrtRefP : Precision → RoundingMode → Operand → F80 × Status
  tinySlow : Format → RoundingMode → Bool → U128 → Int → Bool
  tinyRef : ArithOp → Precision → RoundingMode → Operand → Operand → Bool
  rebiasRef : ArithOp → Precision → RoundingMode → Operand → Operand → Option (Bool → F80 × Status)
  storeTinyRef : Format → RoundingMode → F80 → Bool

/-- The fallbacks of the compiled code. -/
def prodP : FBP :=
  ⟨prod, Fast.rndSlowP, Fast.arithRefP, Fast.sqrtRefP, Fast.tinySlow, Fast.tinyRef, Fast.rebiasRef,
    Fast.storeTinyRef⟩

/-- Precision control extended (the 20c dispatch). -/
def isExt : Precision → Bool
  | .extended => true
  | _ => false

/-! ## The rounding: `rndSlowP` -/

def rndXPk (fb : FBP) (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    Option (F80 × Status) :=
  match rndP pc rm neg c j with
  | some r => some r
  | none => if c.hi == 0 && c.lo == 0 then none else some (fb.rndSlowP pc rm neg c j)

theorem rndXP_k (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    rndXP pc rm neg c j = rndXPk prodP pc rm neg c j := rfl

/-- `rndSlowP` runs: the normal path declines (`rndP` is `none`) and `c` is
not zero. -/
def rndPCls (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) : Bool :=
  (rndP pc rm neg c j).isNone && !(c.hi == 0 && c.lo == 0)

theorem rndXPk_pin (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int)
    (h : rndPCls pc rm neg c j = false) :
    rndXPk { fb with rndSlowP := g } pc rm neg c j = rndXPk fb pc rm neg c j := by
  unfold rndPCls at h
  unfold rndXPk
  split
  · rfl
  · rename_i hr
    rw [hr, Option.isNone_none, Bool.true_and, Bool.not_eq_false'] at h
    simp only [h, ite_true]

theorem rndXPk_in (fb : FBP) (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int)
    (h : rndPCls pc rm neg c j = true) : rndXPk fb pc rm neg c j = some (fb.rndSlowP pc rm neg c j) := by
  unfold rndPCls at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  unfold rndXPk
  rw [h.1]
  simp only [h.2, Bool.false_eq_true, ite_false]

theorem rndXPk_isNone (fb fb' : FBP) (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128)
    (j : Int) : (rndXPk fb pc rm neg c j).isNone = (rndXPk fb' pc rm neg c j).isNone := by
  unfold rndXPk; split
  · rfl
  · split <;> rfl

/-- The rounding under precision control (`rndXA`): the 20c `rndX` at
extended. -/
def rndXAk (fb : FBP) (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    Option (F80 × Status) :=
  match pc with
  | .extended => rndXk fb.base rm neg c j
  | .single => rndXPk fb .single rm neg c j
  | .double => rndXPk fb .double rm neg c j

theorem rndXA_k (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    rndXA pc rm neg c j = rndXAk prodP pc rm neg c j := by
  cases pc <;> rfl

/-- The reference rounding of `rndXA` runs: `rndSlow` at extended,
`rndSlowP` at single and double. -/
def rndACls (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) : Bool :=
  if isExt pc then rndCls rm neg c j else rndPCls pc rm neg c j

theorem rndXAk_pin (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int)
    (h : (!isExt pc && rndACls pc rm neg c j) = false) :
    rndXAk { fb with rndSlowP := g } pc rm neg c j = rndXAk fb pc rm neg c j := by
  cases pc <;> simp only [isExt, rndACls, Bool.not_false, Bool.true_and, Bool.false_eq_true,
    ite_false] at h <;> simp only [rndXAk]
  · exact rndXPk_pin fb g _ rm neg c j h
  · exact rndXPk_pin fb g _ rm neg c j h

theorem rndXAk_base (fb : FBP) (g : RoundingMode → Bool → U128 → Int → F80 × Status)
    (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int)
    (h : (isExt pc && rndACls pc rm neg c j) = false) :
    rndXAk { fb with base := { fb.base with rndSlow := g } } pc rm neg c j = rndXAk fb pc rm neg c j := by
  cases pc <;> simp only [isExt, rndACls, Bool.true_and, ite_true] at h <;> simp only [rndXAk]
  · rfl
  · rfl
  · exact rndXk_pin fb.base g rm neg c j h

/-! ## The kernels at single and double -/

def roundInP (fb : FBP) (pc : Precision) (rm : RoundingMode) :
    Option (Bool × U128 × Int) → Option (F80 × Status)
  | some (n, c, j) => rndXPk fb pc rm n c j
  | none => none

def opWPk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (s1 : Bool) (e1 : Nat)
    (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) : Option (F80 × Status) :=
  roundInP fb pc rm (opInP op s1 e1 m1 s2 e2 m2)

theorem divWP_k (pc : Precision) (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool)
    (e2 : Nat) (m2 : UInt64) : divWP pc rm s1 e1 m1 s2 e2 m2 = roundInP prodP pc rm (divInP s1 e1 m1 s2 e2 m2) := by
  unfold divWP
  rcases divInP s1 e1 m1 s2 e2 m2 with _ | ⟨n, c, j⟩ <;> rfl

theorem opWP_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64)
    (s2 : Bool) (e2 : Nat) (m2 : UInt64) :
    opWP op pc rm s1 e1 m1 s2 e2 m2 = opWPk prodP op pc rm s1 e1 m1 s2 e2 m2 := by
  cases op <;> simp only [opWP, opWPk, opInP, divWP_k] <;> rfl

/-- `rndSlowP` runs in a kernel given its rounding input. -/
def inClsP (pc : Precision) (rm : RoundingMode) : Option (Bool × U128 × Int) → Bool
  | some (n, c, j) => rndPCls pc rm n c j
  | none => false

theorem roundInP_pin (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (pc : Precision) (rm : RoundingMode) (i : Option (Bool × U128 × Int)) (h : inClsP pc rm i = false) :
    roundInP { fb with rndSlowP := g } pc rm i = roundInP fb pc rm i := by
  rcases i with _ | ⟨n, c, j⟩
  · rfl
  · exact rndXPk_pin fb g pc rm n c j h

theorem roundInP_isNone (fb fb' : FBP) (pc : Precision) (rm : RoundingMode) (i : Option (Bool × U128 × Int)) :
    (roundInP fb pc rm i).isNone = (roundInP fb' pc rm i).isNone := by
  rcases i with _ | ⟨n, c, j⟩
  · rfl
  · exact rndXPk_isNone fb fb' pc rm n c j

/-! ## Two registers: `twoWP` -/

def twoWPk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow : Unit → F80 × Status) : F80 × Status :=
  match finW x, finW y with
  | some (s1, e1, m1, d1), some (s2, e2, m2, d2) =>
    match opWPk fb op pc rm s1 e1 m1 s2 e2 m2 with
    | some r => markR (d1 || d2) (orDE (decide (m1 < 0x8000000000000000) || decide (m2 < 0x8000000000000000)) r)
    | none => slow ()
  | _, _ => slow ()

theorem twoWP_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80) (slow : Unit → F80 × Status) :
    twoWP op pc rm x y slow = twoWPk prodP op pc rm x y slow := by
  unfold twoWP twoWPk
  simp only [opWP_k]
  rfl

/-- `twoWP` runs its slow path. -/
def twoPCls (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80) : Bool :=
  match finW x, finW y with
  | some (s1, e1, m1, _), some (s2, e2, m2, _) => (roundInP prodP pc rm (opInP op s1 e1 m1 s2 e2 m2)).isNone
  | _, _ => true

/-- `rndSlowP` runs in `twoWP`. -/
def twoPRndCls (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80) : Bool :=
  match finW x, finW y with
  | some (s1, e1, m1, _), some (s2, e2, m2, _) => inClsP pc rm (opInP op s1 e1 m1 s2 e2 m2)
  | _, _ => false

theorem twoWPk_slow (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow slow' : Unit → F80 × Status) (h : twoPCls op pc rm x y = false) :
    twoWPk fb op pc rm x y slow = twoWPk fb op pc rm x y slow' := by
  unfold twoPCls at h
  unfold twoWPk
  split
  · rename_i s1 e1 m1 d1 s2 e2 m2 d2 hx hy
    rw [hx, hy] at h
    simp only at h
    unfold opWPk
    rw [roundInP_isNone prodP fb] at h
    split
    · rfl
    · rename_i hn; rw [hn] at h; cases h
  · rename_i hxy
    split at h
    · rename_i hx hy; exact absurd hy (hxy _ _ _ _ _ _ _ _ hx)
    · cases h

theorem twoWPk_in (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow : Unit → F80 × Status) (h : twoPCls op pc rm x y = true) : twoWPk fb op pc rm x y slow = slow () := by
  unfold twoPCls at h
  unfold twoWPk
  split
  · rename_i s1 e1 m1 d1 s2 e2 m2 d2 hx hy
    rw [hx, hy] at h
    simp only at h
    unfold opWPk
    rw [roundInP_isNone prodP fb] at h
    split
    · rename_i r hr; rw [hr] at h; cases h
    · rfl
  · rfl

theorem twoWPk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80) (slow : Unit → F80 × Status)
    (h : twoPRndCls op pc rm x y = false) :
    twoWPk { fb with rndSlowP := g } op pc rm x y slow = twoWPk fb op pc rm x y slow := by
  unfold twoPRndCls at h
  unfold twoWPk
  split
  · rename_i s1 e1 m1 d1 s2 e2 m2 d2 hx hy
    rw [hx, hy] at h
    simp only at h
    unfold opWPk
    rw [roundInP_pin fb g pc rm _ h]
  · rfl

/-- A skeleton reads `rndSlowP` only through the kernels. -/
theorem twoWPk_other (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow : Unit → F80 × Status) (fb' : FBP) (h : fb'.rndSlowP = fb.rndSlowP) :
    twoWPk fb' op pc rm x y slow = twoWPk fb op pc rm x y slow := by
  cases fb; cases fb'; simp only at h; subst h; rfl

/-- The pin of a form whose slow path alone reads a field. -/
theorem guardP_pin (fb fb' : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 y : F80)
    (guard : Bool) (s s' : F80 × Status) (hr : fb'.rndSlowP = fb.rndSlowP)
    (h : (!guard || twoPCls op pc rm st0 y) = false) :
    (if guard = true then twoWPk fb' op pc rm st0 y (fun _ => s') else s') =
    (if guard = true then twoWPk fb op pc rm st0 y (fun _ => s) else s) := by
  rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  rw [ite_eq_left h.1, ite_eq_left h.1, twoWPk_other fb op pc rm st0 y _ fb' hr]
  exact twoWPk_slow fb op pc rm st0 y _ _ h.2

/-! ## The operand forms at single and double -/

def arithRegPk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : F80) :
    F80 × Status :=
  twoWPk fb op pc rm dst src (fun _ => fb.arithRefP op pc rm (reg dst) (reg src))

theorem arithRegP_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : F80) :
    arithRegP op pc rm dst src = arithRegPk prodP op pc rm dst src := by
  unfold arithRegP arithRegPk; rw [twoWP_k]; rfl

def arithM32Pk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) :
    F80 × Status :=
  if (bexp32W m != 0 && bexp32W m != 255) = true then
    twoWPk fb op pc rm st0 (Fast.fld32 m).1 (fun _ => fb.arithRefP op pc rm (reg st0) (fb.base.mem32 m))
  else fb.arithRefP op pc rm (reg st0) (fb.base.mem32 m)

def arithM64Pk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) :
    F80 × Status :=
  if (bexp64W m != 0 && bexp64W m != 2047) = true then
    twoWPk fb op pc rm st0 (Fast.fld64 m).1 (fun _ => fb.arithRefP op pc rm (reg st0) (fb.base.mem64 m))
  else fb.arithRefP op pc rm (reg st0) (fb.base.mem64 m)

theorem arithM32P_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) :
    arithM32P op pc rm st0 m = arithM32Pk prodP op pc rm st0 m := by
  unfold arithM32P arithM32Pk; simp only [twoWP_k]; rfl

theorem arithM64P_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) :
    arithM64P op pc rm st0 m = arithM64Pk prodP op pc rm st0 m := by
  unfold arithM64P arithM64Pk; simp only [twoWP_k]; rfl

def arithIntPk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80)
    (n : BitVec w) : F80 × Status :=
  twoWPk fb op pc rm st0 (fildK fb.base w n).1 (fun _ => fb.arithRefP op pc rm (reg st0) (fb.base.memInt w n))

theorem arithIntP_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w) :
    arithIntP op pc rm w st0 n = arithIntPk prodP op pc rm w st0 n := by
  unfold arithIntP arithIntPk; rw [twoWP_k]; rfl

def opBPk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  match x, y with
  | some (a, false), some (b, false) =>
    twoWPk fb op pc rm (ofCanon a) (ofCanon b) (fun _ => fb.arithRefP op pc rm x y)
  | _, _ => fb.arithRefP op pc rm x y

theorem opBP_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) :
    opBP op pc rm x y = opBPk prodP op pc rm x y := by
  unfold opBP opBPk; split <;> simp only [twoWP_k] <;> rfl

/-- The memory form `m32fp` runs `arithRefP` (and the memory operand): the
operand is outside the fast load, or `twoWP` declines. -/
def m32PCls (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) : Bool :=
  !(bexp32W m != 0 && bexp32W m != 255) || twoPCls op pc rm st0 (Fast.fld32 m).1

def m64PCls (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) : Bool :=
  !(bexp64W m != 0 && bexp64W m != 2047) || twoPCls op pc rm st0 (Fast.fld64 m).1

def m32PRndCls (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) : Bool :=
  (bexp32W m != 0 && bexp32W m != 255) && twoPRndCls op pc rm st0 (Fast.fld32 m).1

def m64PRndCls (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) : Bool :=
  (bexp64W m != 0 && bexp64W m != 2047) && twoPRndCls op pc rm st0 (Fast.fld64 m).1

/-- `arithRefP` (and `memInt`) runs in the integer form: `twoWP` declines
(stated for any `fb`; the classifier is at `prodP`). -/
def intPClsW (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80)
    (n : BitVec w) : Bool :=
  twoPCls op pc rm st0 (fildK fb.base w n).1

def intPRndClsW (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80)
    (n : BitVec w) : Bool :=
  twoPRndCls op pc rm st0 (fildK fb.base w n).1

def opBPCls (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) : Bool :=
  match x, y with
  | some (a, false), some (b, false) => twoPCls op pc rm (ofCanon a) (ofCanon b)
  | _, _ => true

def opBPRndCls (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) : Bool :=
  match x, y with
  | some (a, false), some (b, false) => twoPRndCls op pc rm (ofCanon a) (ofCanon b)
  | _, _ => false

theorem arithRegPk_ref (fb : FBP) (g : ArithOp → Precision → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80) (h : twoPCls op pc rm x y = false) :
    arithRegPk { fb with arithRefP := g } op pc rm x y = arithRegPk fb op pc rm x y := by
  unfold arithRegPk
  rw [twoWPk_other fb op pc rm x y _ { fb with arithRefP := g } rfl]
  exact twoWPk_slow fb op pc rm x y _ _ h

theorem arithRegPk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80) (h : twoPRndCls op pc rm x y = false) :
    arithRegPk { fb with rndSlowP := g } op pc rm x y = arithRegPk fb op pc rm x y :=
  twoWPk_rnd fb g op pc rm x y _ h

theorem arithM32Pk_ref (fb : FBP) (g : ArithOp → Precision → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32)
    (h : m32PCls op pc rm st0 m = false) :
    arithM32Pk { fb with arithRefP := g } op pc rm st0 m = arithM32Pk fb op pc rm st0 m :=
  guardP_pin fb _ op pc rm st0 _ _ _ _ rfl h

theorem arithM32Pk_mem (fb : FBP) (g : BitVec 32 → Operand)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32)
    (h : m32PCls op pc rm st0 m = false) :
    arithM32Pk { fb with base := { fb.base with mem32 := g } } op pc rm st0 m = arithM32Pk fb op pc rm st0 m :=
  guardP_pin fb _ op pc rm st0 _ _ _ _ rfl h

theorem arithM64Pk_ref (fb : FBP) (g : ArithOp → Precision → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64)
    (h : m64PCls op pc rm st0 m = false) :
    arithM64Pk { fb with arithRefP := g } op pc rm st0 m = arithM64Pk fb op pc rm st0 m :=
  guardP_pin fb _ op pc rm st0 _ _ _ _ rfl h

theorem arithM64Pk_mem (fb : FBP) (g : BitVec 64 → Operand)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64)
    (h : m64PCls op pc rm st0 m = false) :
    arithM64Pk { fb with base := { fb.base with mem64 := g } } op pc rm st0 m = arithM64Pk fb op pc rm st0 m :=
  guardP_pin fb _ op pc rm st0 _ _ _ _ rfl h

theorem arithM32Pk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32)
    (h : m32PRndCls op pc rm st0 m = false) :
    arithM32Pk { fb with rndSlowP := g } op pc rm st0 m = arithM32Pk fb op pc rm st0 m := by
  unfold arithM32Pk m32PRndCls at *
  split
  · rename_i hg; rw [hg, Bool.true_and] at h; exact twoWPk_rnd fb g op pc rm st0 _ _ h
  · rfl

theorem arithM64Pk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64)
    (h : m64PRndCls op pc rm st0 m = false) :
    arithM64Pk { fb with rndSlowP := g } op pc rm st0 m = arithM64Pk fb op pc rm st0 m := by
  unfold arithM64Pk m64PRndCls at *
  split
  · rename_i hg; rw [hg, Bool.true_and] at h; exact twoWPk_rnd fb g op pc rm st0 _ _ h
  · rfl

theorem arithIntPk_ref (fb : FBP) (g : ArithOp → Precision → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w)
    (h : intPClsW fb op pc rm w st0 n = false) :
    arithIntPk { fb with arithRefP := g } op pc rm w st0 n = arithIntPk fb op pc rm w st0 n := by
  unfold arithIntPk
  rw [twoWPk_other fb op pc rm st0 _ _ { fb with arithRefP := g } rfl]
  exact twoWPk_slow fb op pc rm st0 _ _ _ h

theorem arithIntPk_mem (fb : FBP) (g : (w : Nat) → BitVec w → Operand)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w)
    (h : intPClsW fb op pc rm w st0 n = false) :
    arithIntPk { fb with base := { fb.base with memInt := g } } op pc rm w st0 n =
      arithIntPk fb op pc rm w st0 n := by
  unfold arithIntPk
  rw [twoWPk_other fb op pc rm st0 _ _ { fb with base := { fb.base with memInt := g } } rfl]
  exact twoWPk_slow fb op pc rm st0 _ _ _ h

theorem arithIntPk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w)
    (h : intPRndClsW fb op pc rm w st0 n = false) :
    arithIntPk { fb with rndSlowP := g } op pc rm w st0 n = arithIntPk fb op pc rm w st0 n :=
  twoWPk_rnd fb g op pc rm st0 _ _ h

theorem opBPk_ref (fb : FBP) (g : ArithOp → Precision → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) (h : opBPCls op pc rm x y = false) :
    opBPk { fb with arithRefP := g } op pc rm x y = opBPk fb op pc rm x y := by
  rcases x with _ | ⟨a, _ | _⟩ <;> rcases y with _ | ⟨b, _ | _⟩ <;>
    simp only [opBPCls, Bool.true_eq_false] at h
  simp only [opBPk]
  rw [twoWPk_other fb op pc rm _ _ _ { fb with arithRefP := g } rfl]
  exact twoWPk_slow fb op pc rm _ _ _ _ h

theorem opBPk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) (h : opBPRndCls op pc rm x y = false) :
    opBPk { fb with rndSlowP := g } op pc rm x y = opBPk fb op pc rm x y := by
  unfold opBPRndCls at h
  unfold opBPk
  split
  · simp only at h; exact twoWPk_rnd fb g op pc rm _ _ _ h
  · rfl

/-! ## The dispatch on precision control -/

def arithRegPCk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : F80) :
    F80 × Status :=
  match pc with
  | .extended => arithRegK fb.base op rm dst src
  | .single => arithRegPk fb op .single rm dst src
  | .double => arithRegPk fb op .double rm dst src

def arithM32PCk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) :
    F80 × Status :=
  match pc with
  | .extended => arithM32K fb.base op rm st0 m
  | .single => arithM32Pk fb op .single rm st0 m
  | .double => arithM32Pk fb op .double rm st0 m

def arithM64PCk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) :
    F80 × Status :=
  match pc with
  | .extended => arithM64K fb.base op rm st0 m
  | .single => arithM64Pk fb op .single rm st0 m
  | .double => arithM64Pk fb op .double rm st0 m

def arithIntPCk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80)
    (n : BitVec w) : F80 × Status :=
  match pc with
  | .extended => arithIntK fb.base op rm w st0 n
  | .single => arithIntPk fb op .single rm w st0 n
  | .double => arithIntPk fb op .double rm w st0 n

def arithPCk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  match pc with
  | .extended => opBK fb.base op rm x y
  | .single => opBPk fb op .single rm x y
  | .double => opBPk fb op .double rm x y

theorem arithRegPC_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : F80) :
    Fast.arithRegPC op pc rm dst src = arithRegPCk prodP op pc rm dst src := by
  cases pc <;> simp only [Fast.arithRegPC, arithRegPCk, arithRegP_k, arithReg_k] <;> rfl

theorem arithM32PC_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) :
    Fast.arithM32PC op pc rm st0 m = arithM32PCk prodP op pc rm st0 m := by
  cases pc <;> simp only [Fast.arithM32PC, arithM32PCk, arithM32P_k, arithM32_k] <;> rfl

theorem arithM64PC_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) :
    Fast.arithM64PC op pc rm st0 m = arithM64PCk prodP op pc rm st0 m := by
  cases pc <;> simp only [Fast.arithM64PC, arithM64PCk, arithM64P_k, arithM64_k] <;> rfl

theorem arithIntPC_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w) :
    Fast.arithIntPC op pc rm w st0 n = arithIntPCk prodP op pc rm w st0 n := by
  cases pc <;> simp only [Fast.arithIntPC, arithIntPCk, arithIntP_k, arithInt_k] <;> rfl

theorem arithPC_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand) :
    Fast.arithPC op pc rm x y = arithPCk prodP op pc rm x y := by
  cases pc <;> simp only [Fast.arithPC, arithPCk, opBP_k, Fast.arith, opB_k] <;> rfl

/-! ## Square root: `oneWP`, `fsqrtP`, `sqrtBP` -/

/-- `oneWP` runs its slow path. -/
def onePCls (pc : Precision) (rm : RoundingMode) (x : F80) : Bool :=
  match markW x with
  | some (false, e, m, _) => (sqrtWP pc rm e m).isNone
  | some (true, _, _, _) => false
  | none => true

theorem oneWP_slow (pc : Precision) (rm : RoundingMode) (x : F80) (slow slow' : Unit → F80 × Status)
    (h : onePCls pc rm x = false) : oneWP pc rm x slow = oneWP pc rm x slow' := by
  unfold onePCls at h
  unfold oneWP
  rcases hm : markW x with _ | ⟨_ | _, e, m, d⟩ <;> rw [hm] at h <;> simp only at h ⊢
  · cases h
  · cases hs : sqrtWP pc rm e m
    · rw [hs] at h; cases h
    · rfl

def fsqrtPk (fb : FBP) (pc : Precision) (rm : RoundingMode) (x : F80) : F80 × Status :=
  oneWP pc rm x (fun _ => fb.sqrtRefP pc rm (reg x))

def sqrtBPk (fb : FBP) (pc : Precision) (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match x with
  | some (a, false) => oneWP pc rm (ofCanon a) (fun _ => fb.sqrtRefP pc rm x)
  | _ => fb.sqrtRefP pc rm x

def fsqrtPCk (fb : FBP) (pc : Precision) (rm : RoundingMode) (x : F80) : F80 × Status :=
  match pc with
  | .extended => fsqrtK fb.base rm x
  | .single => fsqrtPk fb .single rm x
  | .double => fsqrtPk fb .double rm x

def sqrtPCk (fb : FBP) (pc : Precision) (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match pc with
  | .extended => sqrtK fb.base rm x
  | .single => sqrtBPk fb .single rm x
  | .double => sqrtBPk fb .double rm x

theorem fsqrtPC_k (pc : Precision) (rm : RoundingMode) (x : F80) :
    Fast.fsqrtPC pc rm x = fsqrtPCk prodP pc rm x := by
  cases pc <;> rfl

theorem sqrtPC_k (pc : Precision) (rm : RoundingMode) (x : Operand) :
    Fast.sqrtPC pc rm x = sqrtPCk prodP pc rm x := by
  cases pc <;> rfl

def sqrtBPCls (pc : Precision) (rm : RoundingMode) (x : Operand) : Bool :=
  match x with
  | some (a, false) => onePCls pc rm (ofCanon a)
  | _ => true

theorem fsqrtPk_ref (fb : FBP) (g : Precision → RoundingMode → Operand → F80 × Status) (pc : Precision)
    (rm : RoundingMode) (x : F80) (h : onePCls pc rm x = false) :
    fsqrtPk { fb with sqrtRefP := g } pc rm x = fsqrtPk fb pc rm x :=
  oneWP_slow pc rm x _ _ h

theorem sqrtBPk_ref (fb : FBP) (g : Precision → RoundingMode → Operand → F80 × Status) (pc : Precision)
    (rm : RoundingMode) (x : Operand) (h : sqrtBPCls pc rm x = false) :
    sqrtBPk { fb with sqrtRefP := g } pc rm x = sqrtBPk fb pc rm x := by
  rcases x with _ | ⟨a, _ | _⟩ <;> simp only [sqrtBPCls, Bool.true_eq_false] at h
  simp only [sqrtBPk]
  exact oneWP_slow pc rm _ _ _ h

/-! ## Tininess: `tinySlow`, `tinyRef` -/

def tinyAk (fb : FBP) (f : Format) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) : Bool :=
  if c.hi == 0 && c.lo == 0 then false else
  let E : Int := (U128.log2 c : Int) + j
  if E < f.emin - 1 then true else if f.emin ≤ E then false else fb.tinySlow f rm neg c j

theorem tinyA_k (f : Format) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    tinyA f rm neg c j = tinyAk prodP f rm neg c j := rfl

/-- `tinySlow` runs: `c` is not zero and the exponent is `emin - 1`. -/
def tinyACls (f : Format) (c : U128) (j : Int) : Bool :=
  !(c.hi == 0 && c.lo == 0) && !decide ((U128.log2 c : Int) + j < f.emin - 1) &&
    !decide (f.emin ≤ (U128.log2 c : Int) + j)

theorem tinyAk_pin (fb : FBP) (g : Format → RoundingMode → Bool → U128 → Int → Bool) (f : Format)
    (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (h : tinyACls f c j = false) :
    tinyAk { fb with tinySlow := g } f rm neg c j = tinyAk fb f rm neg c j := by
  unfold tinyACls at h
  unfold tinyAk
  split
  · rfl
  · rename_i hz
    simp only [hz, Bool.not_false, Bool.true_and, Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not,
      Bool.not_false, decide_eq_true_eq] at h ⊢
    split
    · rfl
    · split
      · rfl
      · rcases h with h | h <;> contradiction

/-- Tininess on two registers (`tinyW`). -/
def tinyWk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80) (slow : Unit → Bool) :
    Bool :=
  match exInW op x y with
  | some (neg, c, j) => tinyAk fb pc.fmt rm neg c j
  | none => slow ()

theorem tinyW_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80) (slow : Unit → Bool) :
    tinyW op pc rm x y slow = tinyWk prodP op pc rm x y slow := rfl

/-- `tinyW` (and `rebiasW`) runs its slow path: the exact result has no
rounding input. -/
def exNone (op : ArithOp) (x y : F80) : Bool := (exInW op x y).isNone

def tinyWCls (op : ArithOp) (pc : Precision) (x y : F80) : Bool :=
  match exInW op x y with
  | some (_, c, j) => tinyACls pc.fmt c j
  | none => false

theorem tinyWk_slow (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow slow' : Unit → Bool) (h : exNone op x y = false) :
    tinyWk fb op pc rm x y slow = tinyWk fb op pc rm x y slow' := by
  unfold exNone at h
  unfold tinyWk
  split
  · rfl
  · rename_i hn; rw [hn] at h; cases h

theorem tinyWk_tiny (fb : FBP) (g : Format → RoundingMode → Bool → U128 → Int → Bool) (op : ArithOp)
    (pc : Precision) (rm : RoundingMode) (x y : F80) (slow : Unit → Bool) (h : tinyWCls op pc x y = false) :
    tinyWk { fb with tinySlow := g } op pc rm x y slow = tinyWk fb op pc rm x y slow := by
  unfold tinyWCls at h
  unfold tinyWk
  split
  · rename_i neg c j hi; rw [hi] at h; exact tinyAk_pin fb g _ rm neg c j h
  · rfl

/-! ## The bias-adjusted result: `rebiasRef` -/

def rebiasWk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow : Unit → Option (Bool → F80 × Status)) : Option (Bool → F80 × Status) :=
  match exInW op x y with
  | some (neg, c, j) =>
    if c.hi == 0 && c.lo == 0 then slow () else
    some fun ovf =>
      match rndXAk fb pc rm neg c (j + rebiasShift ovf) with
      | some r => r
      | none => unsupportedResult
  | none => slow ()

theorem rebiasW_k (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow : Unit → Option (Bool → F80 × Status)) :
    rebiasW op pc rm x y slow = rebiasWk prodP op pc rm x y slow := by
  unfold rebiasW rebiasWk
  simp only [rndXA_k]
  rfl

/-- `rebiasW` runs its slow path: no rounding input, or an exact zero. -/
def rebiasSlowCls (op : ArithOp) (x y : F80) : Bool :=
  match exInW op x y with
  | some (_, c, _) => c.hi == 0 && c.lo == 0
  | none => true

/-- The reference rounding runs in the bias-adjusted result for `ovf`. -/
def rebiasRndCls (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80) (ovf : Bool) : Bool :=
  match exInW op x y with
  | some (neg, c, j) => !(c.hi == 0 && c.lo == 0) && rndACls pc rm neg c (j + rebiasShift ovf)
  | none => false

theorem rebiasWk_slow (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow slow' : Unit → Option (Bool → F80 × Status)) (h : rebiasSlowCls op x y = false) :
    rebiasWk fb op pc rm x y slow = rebiasWk fb op pc rm x y slow' := by
  unfold rebiasSlowCls at h
  unfold rebiasWk
  split
  · rename_i neg c j hi; rw [hi] at h; simp only at h; simp only [h, Bool.false_eq_true, ite_false]
  · rename_i hn; rw [hn] at h; cases h

/-- The bias-adjusted result for `ovf` depends on the rounding only at
`j + rebiasShift ovf`. -/
theorem rebiasWk_congr (fb fb' : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow : Unit → Option (Bool → F80 × Status)) (ovf : Bool)
    (h : ∀ neg c j, exInW op x y = some (neg, c, j) →
      rndXAk fb' pc rm neg c (j + rebiasShift ovf) = rndXAk fb pc rm neg c (j + rebiasShift ovf)) :
    (rebiasWk fb' op pc rm x y slow).map (· ovf) = (rebiasWk fb op pc rm x y slow).map (· ovf) := by
  unfold rebiasWk
  split
  · rename_i neg c j hi
    split
    · rfl
    · simp only [Option.map_some, h neg c j hi]
  · rfl

theorem rebiasWk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow : Unit → Option (Bool → F80 × Status)) (ovf : Bool)
    (h : (!isExt pc && rebiasRndCls op pc rm x y ovf) = false) :
    (rebiasWk { fb with rndSlowP := g } op pc rm x y slow).map (· ovf) =
      (rebiasWk fb op pc rm x y slow).map (· ovf) := by
  apply rebiasWk_congr
  intro neg c j hi
  unfold rebiasRndCls at h
  rw [hi] at h
  simp only at h
  by_cases hz : (c.hi == 0 && c.lo == 0) = true
  · have hc : rndPCls pc rm neg c (j + rebiasShift ovf) = false := by
      unfold rndPCls; rw [hz]; simp
    cases pc
    · exact rndXPk_pin fb g _ rm neg c _ hc
    · exact rndXPk_pin fb g _ rm neg c _ hc
    · rfl
  · rw [Bool.not_eq_true] at hz
    rw [hz, Bool.not_false, Bool.true_and] at h
    exact rndXAk_pin fb g pc rm neg c _ h

theorem rebiasWk_base (fb : FBP) (g : RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (slow : Unit → Option (Bool → F80 × Status)) (ovf : Bool)
    (h : (isExt pc && rebiasRndCls op pc rm x y ovf) = false) :
    (rebiasWk { fb with base := { fb.base with rndSlow := g } } op pc rm x y slow).map (· ovf) =
      (rebiasWk fb op pc rm x y slow).map (· ovf) := by
  apply rebiasWk_congr
  intro neg c j hi
  unfold rebiasRndCls at h
  rw [hi] at h
  simp only at h
  by_cases hz : (c.hi == 0 && c.lo == 0) = true
  · have hc : rndCls rm neg c (j + rebiasShift ovf) = false := by
      unfold rndCls; rw [hz]; simp
    cases pc
    · rfl
    · rfl
    · exact rndXk_pin fb.base g rm neg c _ hc
  · rw [Bool.not_eq_true] at hz
    rw [hz, Bool.not_false, Bool.true_and] at h
    exact rndXAk_base fb g pc rm neg c _ h

/-! ## Stores: `storeTinyRef` -/

def storeTinyWk (fb : FBP) (dst : Format) (rm : RoundingMode) (x : F80) : Bool :=
  match finW x with
  | some (s, e, m, _) => tinyAk fb dst rm s ⟨0, m⟩ ((e : Int) - 16446)
  | none => fb.storeTinyRef dst rm x

theorem storeTinyW_k (dst : Format) (rm : RoundingMode) (x : F80) :
    storeTinyW dst rm x = storeTinyWk prodP dst rm x := rfl

/-- `storeTinyRef` runs: the register is not finite and nonzero. -/
def storeRefCls (x : F80) : Bool := (finW x).isNone

/-- `tinySlow` runs in a store. -/
def storeTinyCls (dst : Format) (x : F80) : Bool :=
  match finW x with
  | some (_, e, m, _) => tinyACls dst ⟨0, m⟩ ((e : Int) - 16446)
  | none => false

theorem storeTinyWk_ref (fb : FBP) (g : Format → RoundingMode → F80 → Bool) (dst : Format)
    (rm : RoundingMode) (x : F80) (h : storeRefCls x = false) :
    storeTinyWk { fb with storeTinyRef := g } dst rm x = storeTinyWk fb dst rm x := by
  unfold storeRefCls at h
  unfold storeTinyWk
  split
  · rfl
  · rename_i hn; rw [hn] at h; cases h

theorem storeTinyWk_tiny (fb : FBP) (g : Format → RoundingMode → Bool → U128 → Int → Bool) (dst : Format)
    (rm : RoundingMode) (x : F80) (h : storeTinyCls dst x = false) :
    storeTinyWk { fb with tinySlow := g } dst rm x = storeTinyWk fb dst rm x := by
  unfold storeTinyCls at h
  unfold storeTinyWk
  split
  · rename_i s e m d hx; rw [hx] at h; exact tinyAk_pin fb g dst rm s _ _ h
  · rfl

/-! ## Resolution: which thunks `resolveF` forces -/

/-- `resolveF` reaches its overflow branch with overflow unmasked (the
bias-adjusted result is forced with `ovf = true`). -/
def ovfBranch (cw : BitVec 16) (fl : Flags) : Bool :=
  let m := masksOf cw
  !(fl.invalid && !m.invalid) && !(fl.divByZero && !m.divByZero) && !(fl.denormal && !m.denormal) &&
    (fl.overflow && !m.overflow)

/-- `resolveF` forces the tininess thunk. -/
def tinyForced (cw : BitVec 16) (fl : Flags) : Bool :=
  let m := masksOf cw
  !(fl.invalid && !m.invalid) && !(fl.divByZero && !m.divByZero) && !(fl.denormal && !m.denormal) &&
    !(fl.overflow && !m.overflow) && !m.underflow

/-- `resolveF` forces the bias-adjusted result and reads it at `ovf`. -/
def rebiasAt (cw : BitVec 16) (fl : Flags) (tiny : Bool) (ovf : Bool) : Bool :=
  if ovf then ovfBranch cw fl else tinyForced cw fl && tiny

/-- **`resolveF` reads its thunks only where forced.** -/
theorem resolveF_congr {α : Type} (cw : BitVec 16) (sw : SW) (r : α × Status) (d : Bool)
    (t1 t2 : Unit → Bool) (b1 b2 : Unit → Option (Bool → α × Status))
    (ht : tinyForced cw r.2.flags = true → t1 () = t2 ())
    (hb : ∀ ovf, rebiasAt cw r.2.flags (t2 ()) ovf = true → (b1 ()).map (· ovf) = (b2 ()).map (· ovf)) :
    resolveF cw sw r d t1 b1 = resolveF cw sw r d t2 b2 := by
  have hm : ∀ ovf, rebiasAt cw r.2.flags (t2 ()) ovf = true → ∀ {β : Type} (k : (α × Status) → β) (z : β),
      (match b1 () with | some g => k (g ovf) | none => z) =
      (match b2 () with | some g => k (g ovf) | none => z) := by
    intro ovf h β k z
    have := hb ovf h
    rcases e1 : b1 () with _ | g1 <;> rcases e2 : b2 () with _ | g2 <;> rw [e1, e2] at this <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at this ⊢
    rw [this]
  unfold resolveF
  simp only []
  unfold rebiasAt ovfBranch tinyForced at hm
  unfold tinyForced at ht
  simp only [] at hm ht
  split
  · rfl
  rename_i h1
  split
  · rfl
  rename_i h2
  split
  · rfl
  rename_i h3
  rw [Bool.not_eq_true] at h1 h2 h3
  split
  · rename_i h4
    exact hm true (by simp only [ite_true, h1, h2, h3, h4, Bool.not_false, Bool.true_and])
      (fun r' => (⟨some r'.1, sw.raise cw ({ denormal := r.2.flags.denormal, overflow := true } ||| r'.2.flags)
        r'.2.c1, (some r'.1).isSome⟩ : Step α)) _
  rename_i h4
  rw [Bool.not_eq_true] at h4
  by_cases hu : (masksOf cw).underflow = true
  · simp only [hu, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
  · rw [Bool.not_eq_true] at hu
    have ht' := ht (by simp only [h1, h2, h3, h4, hu, Bool.not_false, Bool.true_and])
    rw [ht']
    split
    · rename_i h5
      rw [hu, Bool.not_false, Bool.true_and] at h5
      exact hm false (by simp only [h1, h2, h3, h4, hu, Bool.not_false, Bool.true_and, h5,
        Bool.false_eq_true, ite_false])
        (fun r' => (⟨some r'.1, sw.raise cw ({ denormal := r.2.flags.denormal, underflow := true } ||| r'.2.flags)
          r'.2.c1, (some r'.1).isSome⟩ : Step α)) _
    · rfl

/-! ## The pins of the dispatch on precision control -/

/-- The dispatch pins: a PC fallback runs only off extended, a 20c one only
at extended. -/
theorem arithRegPCk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (h : (!isExt pc && twoPRndCls op pc rm x y) = false) :
    arithRegPCk { fb with rndSlowP := g } op pc rm x y = arithRegPCk fb op pc rm x y := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [arithRegPCk]
  · exact arithRegPk_rnd fb g op _ rm x y h
  · exact arithRegPk_rnd fb g op _ rm x y h

theorem arithRegPCk_ref (fb : FBP) (g : ArithOp → Precision → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (h : (!isExt pc && twoPCls op pc rm x y) = false) :
    arithRegPCk { fb with arithRefP := g } op pc rm x y = arithRegPCk fb op pc rm x y := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [arithRegPCk]
  · exact arithRegPk_ref fb g op _ rm x y h
  · exact arithRegPk_ref fb g op _ rm x y h

theorem arithRegPCk_baseRnd (fb : FBP) (g : RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (h : (isExt pc && twoRndCls op rm x y) = false) :
    arithRegPCk { fb with base := { fb.base with rndSlow := g } } op pc rm x y = arithRegPCk fb op pc rm x y := by
  cases pc <;> simp only [isExt, Bool.true_and] at h <;> simp only [arithRegPCk]
  · rfl
  · rfl
  · exact arithRegK_rnd fb.base g op rm x y h

theorem arithRegPCk_baseRef (fb : FBP) (g : ArithOp → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : F80)
    (h : (isExt pc && arithRegRefCls op rm x y) = false) :
    arithRegPCk { fb with base := { fb.base with arithRef := g } } op pc rm x y = arithRegPCk fb op pc rm x y := by
  cases pc <;> simp only [isExt, Bool.true_and] at h <;> simp only [arithRegPCk]
  · rfl
  · rfl
  · exact arithRegK_ref fb.base g op rm x y h

theorem arithM32PCk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32)
    (h : (!isExt pc && m32PRndCls op pc rm st0 m) = false) :
    arithM32PCk { fb with rndSlowP := g } op pc rm st0 m = arithM32PCk fb op pc rm st0 m := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [arithM32PCk]
  · exact arithM32Pk_rnd fb g op _ rm st0 m h
  · exact arithM32Pk_rnd fb g op _ rm st0 m h

theorem arithM32PCk_ref (fb : FBP) (g : ArithOp → Precision → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32)
    (h : (!isExt pc && m32PCls op pc rm st0 m) = false) :
    arithM32PCk { fb with arithRefP := g } op pc rm st0 m = arithM32PCk fb op pc rm st0 m := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [arithM32PCk]
  · exact arithM32Pk_ref fb g op _ rm st0 m h
  · exact arithM32Pk_ref fb g op _ rm st0 m h

theorem arithM32PCk_mem (fb : FBP) (g : BitVec 32 → Operand)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32)
    (h : (if isExt pc then m32Cls op rm st0 m else m32PCls op pc rm st0 m) = false) :
    arithM32PCk { fb with base := { fb.base with mem32 := g } } op pc rm st0 m = arithM32PCk fb op pc rm st0 m := by
  cases pc <;> simp only [isExt, Bool.false_eq_true, ite_false, ite_true] at h <;> simp only [arithM32PCk]
  · exact arithM32Pk_mem fb g op _ rm st0 m h
  · exact arithM32Pk_mem fb g op _ rm st0 m h
  · exact arithM32K_mem fb.base g op rm st0 m h

theorem arithM32PCk_baseRnd (fb : FBP) (g : RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32)
    (h : (isExt pc && m32RndCls op rm st0 m) = false) :
    arithM32PCk { fb with base := { fb.base with rndSlow := g } } op pc rm st0 m = arithM32PCk fb op pc rm st0 m := by
  cases pc <;> simp only [isExt, Bool.true_and] at h <;> simp only [arithM32PCk]
  · rfl
  · rfl
  · exact arithM32K_rnd fb.base g op rm st0 m h

theorem arithM32PCk_baseRef (fb : FBP) (g : ArithOp → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32)
    (h : (isExt pc && m32Cls op rm st0 m) = false) :
    arithM32PCk { fb with base := { fb.base with arithRef := g } } op pc rm st0 m = arithM32PCk fb op pc rm st0 m := by
  cases pc <;> simp only [isExt, Bool.true_and] at h <;> simp only [arithM32PCk]
  · rfl
  · rfl
  · exact arithM32K_ref fb.base g op rm st0 m h

theorem arithM64PCk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64)
    (h : (!isExt pc && m64PRndCls op pc rm st0 m) = false) :
    arithM64PCk { fb with rndSlowP := g } op pc rm st0 m = arithM64PCk fb op pc rm st0 m := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [arithM64PCk]
  · exact arithM64Pk_rnd fb g op _ rm st0 m h
  · exact arithM64Pk_rnd fb g op _ rm st0 m h

theorem arithM64PCk_ref (fb : FBP) (g : ArithOp → Precision → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64)
    (h : (!isExt pc && m64PCls op pc rm st0 m) = false) :
    arithM64PCk { fb with arithRefP := g } op pc rm st0 m = arithM64PCk fb op pc rm st0 m := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [arithM64PCk]
  · exact arithM64Pk_ref fb g op _ rm st0 m h
  · exact arithM64Pk_ref fb g op _ rm st0 m h

theorem arithM64PCk_mem (fb : FBP) (g : BitVec 64 → Operand)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64)
    (h : (if isExt pc then m64Cls op rm st0 m else m64PCls op pc rm st0 m) = false) :
    arithM64PCk { fb with base := { fb.base with mem64 := g } } op pc rm st0 m = arithM64PCk fb op pc rm st0 m := by
  cases pc <;> simp only [isExt, Bool.false_eq_true, ite_false, ite_true] at h <;> simp only [arithM64PCk]
  · exact arithM64Pk_mem fb g op _ rm st0 m h
  · exact arithM64Pk_mem fb g op _ rm st0 m h
  · exact arithM64K_mem fb.base g op rm st0 m h

theorem arithM64PCk_baseRnd (fb : FBP) (g : RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64)
    (h : (isExt pc && m64RndCls op rm st0 m) = false) :
    arithM64PCk { fb with base := { fb.base with rndSlow := g } } op pc rm st0 m = arithM64PCk fb op pc rm st0 m := by
  cases pc <;> simp only [isExt, Bool.true_and] at h <;> simp only [arithM64PCk]
  · rfl
  · rfl
  · exact arithM64K_rnd fb.base g op rm st0 m h

theorem arithM64PCk_baseRef (fb : FBP) (g : ArithOp → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64)
    (h : (isExt pc && m64Cls op rm st0 m) = false) :
    arithM64PCk { fb with base := { fb.base with arithRef := g } } op pc rm st0 m = arithM64PCk fb op pc rm st0 m := by
  cases pc <;> simp only [isExt, Bool.true_and] at h <;> simp only [arithM64PCk]
  · rfl
  · rfl
  · exact arithM64K_ref fb.base g op rm st0 m h

theorem arithIntPCk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w)
    (h : (!isExt pc && intPRndClsW fb op pc rm w st0 n) = false) :
    arithIntPCk { fb with rndSlowP := g } op pc rm w st0 n = arithIntPCk fb op pc rm w st0 n := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [arithIntPCk]
  · exact arithIntPk_rnd fb g op _ rm w st0 n h
  · exact arithIntPk_rnd fb g op _ rm w st0 n h

theorem arithIntPCk_ref (fb : FBP) (g : ArithOp → Precision → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w)
    (h : (!isExt pc && intPClsW fb op pc rm w st0 n) = false) :
    arithIntPCk { fb with arithRefP := g } op pc rm w st0 n = arithIntPCk fb op pc rm w st0 n := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [arithIntPCk]
  · exact arithIntPk_ref fb g op _ rm w st0 n h
  · exact arithIntPk_ref fb g op _ rm w st0 n h

theorem arithIntPCk_mem (fb : FBP) (g : (w : Nat) → BitVec w → Operand)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w)
    (h : (if isExt pc then intClsW fb.base op rm w st0 n else intPClsW fb op pc rm w st0 n) = false) :
    arithIntPCk { fb with base := { fb.base with memInt := g } } op pc rm w st0 n =
      arithIntPCk fb op pc rm w st0 n := by
  cases pc <;> simp only [isExt, Bool.false_eq_true, ite_false, ite_true] at h <;> simp only [arithIntPCk]
  · exact arithIntPk_mem fb g op _ rm w st0 n h
  · exact arithIntPk_mem fb g op _ rm w st0 n h
  · exact arithIntK_mem fb.base g op rm w st0 n h

theorem arithPCk_rnd (fb : FBP) (g : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand)
    (h : (!isExt pc && opBPRndCls op pc rm x y) = false) :
    arithPCk { fb with rndSlowP := g } op pc rm x y = arithPCk fb op pc rm x y := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [arithPCk]
  · exact opBPk_rnd fb g op _ rm x y h
  · exact opBPk_rnd fb g op _ rm x y h

theorem arithPCk_ref (fb : FBP) (g : ArithOp → Precision → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand)
    (h : (!isExt pc && opBPCls op pc rm x y) = false) :
    arithPCk { fb with arithRefP := g } op pc rm x y = arithPCk fb op pc rm x y := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [arithPCk]
  · exact opBPk_ref fb g op _ rm x y h
  · exact opBPk_ref fb g op _ rm x y h

theorem fsqrtPCk_ref (fb : FBP) (g : Precision → RoundingMode → Operand → F80 × Status) (pc : Precision)
    (rm : RoundingMode) (x : F80) (h : (!isExt pc && onePCls pc rm x) = false) :
    fsqrtPCk { fb with sqrtRefP := g } pc rm x = fsqrtPCk fb pc rm x := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [fsqrtPCk]
  · exact fsqrtPk_ref fb g _ rm x h
  · exact fsqrtPk_ref fb g _ rm x h

theorem sqrtPCk_ref (fb : FBP) (g : Precision → RoundingMode → Operand → F80 × Status) (pc : Precision)
    (rm : RoundingMode) (x : Operand) (h : (!isExt pc && sqrtBPCls pc rm x) = false) :
    sqrtPCk { fb with sqrtRefP := g } pc rm x = sqrtPCk fb pc rm x := by
  cases pc <;> simp only [isExt, Bool.not_false, Bool.true_and] at h <;> simp only [sqrtPCk]
  · exact sqrtBPk_ref fb g _ rm x h
  · exact sqrtBPk_ref fb g _ rm x h

/-! ## The `exec…` forms

`stepK` is the step of an arithmetic instruction at precision control
`pc` given its result `r`: `x` the destination register, `y` the source as a
register when `g` (the fast load applies), `o` the source operand of the
specification's fallbacks. -/

def stepK (fb : FBP) (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (g : Bool)
    (x y : F80) (o : Operand) : Step F80 :=
  resolveF env.cw env.sw r false
    (fun _ => if g = true then tinyWk fb op pc env.mode x y (fun _ => fb.tinyRef op pc env.mode (reg x) o)
      else fb.tinyRef op pc env.mode (reg x) o)
    (fun _ => if g = true then rebiasWk fb op pc env.mode x y (fun _ => fb.rebiasRef op pc env.mode (reg x) o)
      else fb.rebiasRef op pc env.mode (reg x) o)

theorem execArithReg_k (env : X87.Env) (op : ArithOp) (dst src : F80) :
    Fast.execArithReg env op dst src = (env.ready?).map fun pc =>
      stepK prodP env op pc (arithRegPCk prodP op pc env.mode dst src) true dst src (reg src) := by
  unfold Fast.execArithReg stepK
  simp only [arithRegPC_k, rebiasW_k, ite_true]
  rfl

theorem execArithM32_k (env : X87.Env) (op : ArithOp) (st0 : F80) (m : BitVec 32) :
    Fast.execArithM32 env op st0 m = (env.ready?).map fun pc =>
      stepK prodP env op pc (arithM32PCk prodP op pc env.mode st0 m) (bexp32W m != 0 && bexp32W m != 255)
        st0 (Fast.fld32 m).1 (X87.mem32 m) := by
  unfold Fast.execArithM32 stepK
  simp only [arithM32PC_k, rebiasW_k]
  rfl

theorem execArithM64_k (env : X87.Env) (op : ArithOp) (st0 : F80) (m : BitVec 64) :
    Fast.execArithM64 env op st0 m = (env.ready?).map fun pc =>
      stepK prodP env op pc (arithM64PCk prodP op pc env.mode st0 m) (bexp64W m != 0 && bexp64W m != 2047)
        st0 (Fast.fld64 m).1 (X87.mem64 m) := by
  unfold Fast.execArithM64 stepK
  simp only [arithM64PC_k, rebiasW_k]
  rfl

theorem execArithInt_k (env : X87.Env) (op : ArithOp) (w : Nat) (st0 : F80) (n : BitVec w) :
    Fast.execArithInt env op w st0 n = (env.ready?).map fun pc =>
      stepK prodP env op pc (arithIntPCk prodP op pc env.mode w st0 n) true st0 (fildK prod w n).1
        (X87.memInt w n) := by
  unfold Fast.execArithInt stepK
  simp only [arithIntPC_k, rebiasW_k, ite_true]
  rfl

/-- The tininess value `resolveF` reads (when forced). -/
def tinyV (fb : FBP) (env : X87.Env) (op : ArithOp) (pc : Precision) (g : Bool) (x y : F80) (o : Operand) : Bool :=
  if g = true then tinyWk fb op pc env.mode x y (fun _ => fb.tinyRef op pc env.mode (reg x) o)
  else fb.tinyRef op pc env.mode (reg x) o

/-- `resolveF` forces the bias-adjusted result (at either shift). -/
def rebiasF (env : X87.Env) (r : F80 × Status) (t : Bool) : Bool :=
  rebiasAt env.cw r.2.flags t true || rebiasAt env.cw r.2.flags t false

/-- `tinyRef` runs in a step. -/
def stepTinyRefCls (env : X87.Env) (op : ArithOp) (r : F80 × Status) (g : Bool) (x y : F80) : Bool :=
  tinyForced env.cw r.2.flags && (!g || exNone op x y)

/-- `tinySlow` runs in a step. -/
def stepTinySlowCls (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (g : Bool) (x y : F80) :
    Bool :=
  tinyForced env.cw r.2.flags && g && tinyWCls op pc x y

/-- `rebiasRef` runs in a step. -/
def stepRebiasRefCls (env : X87.Env) (op : ArithOp) (r : F80 × Status) (t g : Bool) (x y : F80) : Bool :=
  rebiasF env r t && (!g || rebiasSlowCls op x y)

/-- The reference rounding runs in the bias-adjusted result of a step
(`rndSlowP` off extended, `rndSlow` at extended). -/
def stepRebiasRndCls (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (t g : Bool)
    (x y : F80) : Bool :=
  (rebiasAt env.cw r.2.flags t true && g && rebiasRndCls op pc env.mode x y true) ||
    (rebiasAt env.cw r.2.flags t false && g && rebiasRndCls op pc env.mode x y false)

/-- The specification's operand `o` is read in a step. -/
def stepOpCls (env : X87.Env) (op : ArithOp) (r : F80 × Status) (t g : Bool) (x y : F80) : Bool :=
  stepTinyRefCls env op r g x y || stepRebiasRefCls env op r t g x y

theorem stepK_tinyRef (fb : FBP) (f : ArithOp → Precision → RoundingMode → Operand → Operand → Bool)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (g : Bool) (x y : F80) (o : Operand)
    (h : stepTinyRefCls env op r g x y = false) :
    stepK { fb with tinyRef := f } env op pc r g x y o = stepK fb env op pc r g x y o := by
  unfold stepTinyRefCls at h
  unfold stepK
  apply resolveF_congr
  · intro hf
    rw [hf, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp only [h.1, ite_true]
    rw [tinyWk_slow _ op pc env.mode x y _ (fun _ => fb.tinyRef op pc env.mode (reg x) o) h.2]
    rfl
  · intro _ _; rfl

theorem stepK_tinySlow (fb : FBP) (f : Format → RoundingMode → Bool → U128 → Int → Bool)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (g : Bool) (x y : F80) (o : Operand)
    (h : stepTinySlowCls env op pc r g x y = false) :
    stepK { fb with tinySlow := f } env op pc r g x y o = stepK fb env op pc r g x y o := by
  unfold stepTinySlowCls at h
  unfold stepK
  apply resolveF_congr
  · intro hf
    rw [hf, Bool.true_and] at h
    cases g
    · rfl
    · rw [Bool.true_and] at h
      simp only [ite_true]
      exact tinyWk_tiny fb f op pc env.mode x y _ h
  · intro _ _; rfl

/-- The tininess value of a step does not depend on the fields it does not
read. -/
theorem tinyV_congr (fb fb' : FBP) (env : X87.Env) (op : ArithOp) (pc : Precision) (g : Bool) (x y : F80)
    (o : Operand) (h1 : fb'.tinySlow = fb.tinySlow) (h2 : fb'.tinyRef = fb.tinyRef) :
    tinyV fb' env op pc g x y o = tinyV fb env op pc g x y o := by
  cases fb; cases fb'; simp only at h1 h2; subst h1 h2; rfl

theorem stepK_rebiasRef (fb : FBP)
    (f : ArithOp → Precision → RoundingMode → Operand → Operand → Option (Bool → F80 × Status))
    (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (g : Bool) (x y : F80) (o : Operand)
    (h : stepRebiasRefCls env op r (tinyV fb env op pc g x y o) g x y = false) :
    stepK { fb with rebiasRef := f } env op pc r g x y o = stepK fb env op pc r g x y o := by
  unfold stepRebiasRefCls rebiasF at h
  unfold stepK
  apply resolveF_congr
  · intro _; rfl
  · intro ovf hf
    have hf' : (rebiasAt env.cw r.2.flags (tinyV fb env op pc g x y o) true ||
        rebiasAt env.cw r.2.flags (tinyV fb env op pc g x y o) false) = true := by
      cases ovf
      · exact Bool.or_eq_true_iff.2 (Or.inr hf)
      · exact Bool.or_eq_true_iff.2 (Or.inl hf)
    rw [hf', Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp only [h.1, ite_true]
    rw [rebiasWk_slow _ op pc env.mode x y _ (fun _ => fb.rebiasRef op pc env.mode (reg x) o) h.2]
    rfl

theorem stepK_rnd (fb : FBP) (f : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (g : Bool) (x y : F80) (o : Operand)
    (h : (!isExt pc && stepRebiasRndCls env op pc r (tinyV fb env op pc g x y o) g x y) = false) :
    stepK { fb with rndSlowP := f } env op pc r g x y o = stepK fb env op pc r g x y o := by
  unfold stepRebiasRndCls at h
  unfold stepK
  apply resolveF_congr
  · intro _; rfl
  · intro ovf hf
    change rebiasAt env.cw r.2.flags (tinyV fb env op pc g x y o) ovf = true at hf
    cases g
    · rfl
    · simp only [ite_true]
      apply rebiasWk_rnd
      cases hx : isExt pc
      · rw [hx, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at h
        cases ovf
        · have := h.2; rw [hf, Bool.true_and, Bool.true_and] at this; rw [Bool.not_false, Bool.true_and]; exact this
        · have := h.1; rw [hf, Bool.true_and, Bool.true_and] at this; rw [Bool.not_false, Bool.true_and]; exact this
      · rfl

theorem stepK_base (fb : FBP) (f : RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (g : Bool) (x y : F80) (o : Operand)
    (h : (isExt pc && stepRebiasRndCls env op pc r (tinyV fb env op pc g x y o) g x y) = false) :
    stepK { fb with base := { fb.base with rndSlow := f } } env op pc r g x y o = stepK fb env op pc r g x y o := by
  unfold stepRebiasRndCls at h
  unfold stepK
  apply resolveF_congr
  · intro _; rfl
  · intro ovf hf
    change rebiasAt env.cw r.2.flags (tinyV fb env op pc g x y o) ovf = true at hf
    cases g
    · rfl
    · simp only [ite_true]
      apply rebiasWk_base
      cases hx : isExt pc
      · rfl
      · rw [hx, Bool.true_and, Bool.or_eq_false_iff] at h
        cases ovf
        · have := h.2; rw [hf, Bool.true_and, Bool.true_and] at this; rw [Bool.true_and]; exact this
        · have := h.1; rw [hf, Bool.true_and, Bool.true_and] at this; rw [Bool.true_and]; exact this

theorem stepK_op (fb : FBP) (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (g : Bool)
    (x y : F80) (o o' : Operand) (h : stepOpCls env op r (tinyV fb env op pc g x y o) g x y = false) :
    stepK fb env op pc r g x y o' = stepK fb env op pc r g x y o := by
  unfold stepOpCls stepTinyRefCls stepRebiasRefCls rebiasF at h
  rw [Bool.or_eq_false_iff] at h
  obtain ⟨ht, hb⟩ := h
  unfold stepK
  apply resolveF_congr
  · intro hf
    rw [hf, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
    simp only [ht.1, ite_true]
    exact tinyWk_slow fb op pc env.mode x y _ _ ht.2
  · intro ovf hf
    change rebiasAt env.cw r.2.flags (tinyV fb env op pc g x y o) ovf = true at hf
    have hf' : (rebiasAt env.cw r.2.flags (tinyV fb env op pc g x y o) true ||
        rebiasAt env.cw r.2.flags (tinyV fb env op pc g x y o) false) = true := by
      cases ovf
      · exact Bool.or_eq_true_iff.2 (Or.inr hf)
      · exact Bool.or_eq_true_iff.2 (Or.inl hf)
    rw [hf', Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
    simp only [hb.1, ite_true]
    rw [rebiasWk_slow fb op pc env.mode x y _ (fun _ => fb.rebiasRef op pc env.mode (reg x) o) hb.2]

/-! ### The forms: fields read by both the result and the thunks -/

theorem stepReg_rnd (fb : FBP) (f : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (x y : F80)
    (h1 : (!isExt pc && twoPRndCls op pc env.mode x y) = false)
    (h2 : (!isExt pc && stepRebiasRndCls env op pc (arithRegPCk fb op pc env.mode x y)
      (tinyV fb env op pc true x y (reg y)) true x y) = false) :
    stepK { fb with rndSlowP := f } env op pc (arithRegPCk { fb with rndSlowP := f } op pc env.mode x y) true x y
      (reg y) = stepK fb env op pc (arithRegPCk fb op pc env.mode x y) true x y (reg y) := by
  rw [arithRegPCk_rnd fb f op pc env.mode x y h1]
  exact stepK_rnd fb f env op pc _ true x y _ h2

theorem stepReg_baseRnd (fb : FBP) (f : RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (x y : F80)
    (h1 : (isExt pc && twoRndCls op env.mode x y) = false)
    (h2 : (isExt pc && stepRebiasRndCls env op pc (arithRegPCk fb op pc env.mode x y)
      (tinyV fb env op pc true x y (reg y)) true x y) = false) :
    stepK { fb with base := { fb.base with rndSlow := f } } env op pc
      (arithRegPCk { fb with base := { fb.base with rndSlow := f } } op pc env.mode x y) true x y (reg y) =
      stepK fb env op pc (arithRegPCk fb op pc env.mode x y) true x y (reg y) := by
  rw [arithRegPCk_baseRnd fb f op pc env.mode x y h1]
  exact stepK_base fb f env op pc _ true x y _ h2

theorem stepM32_rnd (fb : FBP) (f : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (st0 : F80) (m : BitVec 32) (o : Operand)
    (h1 : (!isExt pc && m32PRndCls op pc env.mode st0 m) = false)
    (h2 : (!isExt pc && stepRebiasRndCls env op pc (arithM32PCk fb op pc env.mode st0 m)
      (tinyV fb env op pc (bexp32W m != 0 && bexp32W m != 255) st0 (Fast.fld32 m).1 o)
      (bexp32W m != 0 && bexp32W m != 255) st0 (Fast.fld32 m).1) = false) :
    stepK { fb with rndSlowP := f } env op pc (arithM32PCk { fb with rndSlowP := f } op pc env.mode st0 m)
      (bexp32W m != 0 && bexp32W m != 255) st0 (Fast.fld32 m).1 o =
      stepK fb env op pc (arithM32PCk fb op pc env.mode st0 m) (bexp32W m != 0 && bexp32W m != 255) st0
        (Fast.fld32 m).1 o := by
  rw [arithM32PCk_rnd fb f op pc env.mode st0 m h1]
  exact stepK_rnd fb f env op pc _ _ st0 _ o h2

theorem stepM32_baseRnd (fb : FBP) (f : RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (st0 : F80) (m : BitVec 32) (o : Operand)
    (h1 : (isExt pc && m32RndCls op env.mode st0 m) = false)
    (h2 : (isExt pc && stepRebiasRndCls env op pc (arithM32PCk fb op pc env.mode st0 m)
      (tinyV fb env op pc (bexp32W m != 0 && bexp32W m != 255) st0 (Fast.fld32 m).1 o)
      (bexp32W m != 0 && bexp32W m != 255) st0 (Fast.fld32 m).1) = false) :
    stepK { fb with base := { fb.base with rndSlow := f } } env op pc
      (arithM32PCk { fb with base := { fb.base with rndSlow := f } } op pc env.mode st0 m)
      (bexp32W m != 0 && bexp32W m != 255) st0 (Fast.fld32 m).1 o =
      stepK fb env op pc (arithM32PCk fb op pc env.mode st0 m) (bexp32W m != 0 && bexp32W m != 255) st0
        (Fast.fld32 m).1 o := by
  rw [arithM32PCk_baseRnd fb f op pc env.mode st0 m h1]
  exact stepK_base fb f env op pc _ _ st0 _ o h2

theorem stepM32_mem (fb : FBP) (f : BitVec 32 → Operand)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (st0 : F80) (m : BitVec 32)
    (h1 : (if isExt pc then m32Cls op env.mode st0 m else m32PCls op pc env.mode st0 m) = false)
    (h2 : stepOpCls env op (arithM32PCk fb op pc env.mode st0 m)
      (tinyV fb env op pc (bexp32W m != 0 && bexp32W m != 255) st0 (Fast.fld32 m).1 (fb.base.mem32 m))
      (bexp32W m != 0 && bexp32W m != 255) st0 (Fast.fld32 m).1 = false) :
    stepK { fb with base := { fb.base with mem32 := f } } env op pc
      (arithM32PCk { fb with base := { fb.base with mem32 := f } } op pc env.mode st0 m)
      (bexp32W m != 0 && bexp32W m != 255) st0 (Fast.fld32 m).1 (f m) =
      stepK fb env op pc (arithM32PCk fb op pc env.mode st0 m) (bexp32W m != 0 && bexp32W m != 255) st0
        (Fast.fld32 m).1 (fb.base.mem32 m) := by
  rw [arithM32PCk_mem fb f op pc env.mode st0 m h1]
  exact stepK_op fb env op pc _ _ st0 _ _ _ h2

theorem stepM64_rnd (fb : FBP) (f : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (st0 : F80) (m : BitVec 64) (o : Operand)
    (h1 : (!isExt pc && m64PRndCls op pc env.mode st0 m) = false)
    (h2 : (!isExt pc && stepRebiasRndCls env op pc (arithM64PCk fb op pc env.mode st0 m)
      (tinyV fb env op pc (bexp64W m != 0 && bexp64W m != 2047) st0 (Fast.fld64 m).1 o)
      (bexp64W m != 0 && bexp64W m != 2047) st0 (Fast.fld64 m).1) = false) :
    stepK { fb with rndSlowP := f } env op pc (arithM64PCk { fb with rndSlowP := f } op pc env.mode st0 m)
      (bexp64W m != 0 && bexp64W m != 2047) st0 (Fast.fld64 m).1 o =
      stepK fb env op pc (arithM64PCk fb op pc env.mode st0 m) (bexp64W m != 0 && bexp64W m != 2047) st0
        (Fast.fld64 m).1 o := by
  rw [arithM64PCk_rnd fb f op pc env.mode st0 m h1]
  exact stepK_rnd fb f env op pc _ _ st0 _ o h2

theorem stepM64_baseRnd (fb : FBP) (f : RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (st0 : F80) (m : BitVec 64) (o : Operand)
    (h1 : (isExt pc && m64RndCls op env.mode st0 m) = false)
    (h2 : (isExt pc && stepRebiasRndCls env op pc (arithM64PCk fb op pc env.mode st0 m)
      (tinyV fb env op pc (bexp64W m != 0 && bexp64W m != 2047) st0 (Fast.fld64 m).1 o)
      (bexp64W m != 0 && bexp64W m != 2047) st0 (Fast.fld64 m).1) = false) :
    stepK { fb with base := { fb.base with rndSlow := f } } env op pc
      (arithM64PCk { fb with base := { fb.base with rndSlow := f } } op pc env.mode st0 m)
      (bexp64W m != 0 && bexp64W m != 2047) st0 (Fast.fld64 m).1 o =
      stepK fb env op pc (arithM64PCk fb op pc env.mode st0 m) (bexp64W m != 0 && bexp64W m != 2047) st0
        (Fast.fld64 m).1 o := by
  rw [arithM64PCk_baseRnd fb f op pc env.mode st0 m h1]
  exact stepK_base fb f env op pc _ _ st0 _ o h2

theorem stepM64_mem (fb : FBP) (f : BitVec 64 → Operand)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (st0 : F80) (m : BitVec 64)
    (h1 : (if isExt pc then m64Cls op env.mode st0 m else m64PCls op pc env.mode st0 m) = false)
    (h2 : stepOpCls env op (arithM64PCk fb op pc env.mode st0 m)
      (tinyV fb env op pc (bexp64W m != 0 && bexp64W m != 2047) st0 (Fast.fld64 m).1 (fb.base.mem64 m))
      (bexp64W m != 0 && bexp64W m != 2047) st0 (Fast.fld64 m).1 = false) :
    stepK { fb with base := { fb.base with mem64 := f } } env op pc
      (arithM64PCk { fb with base := { fb.base with mem64 := f } } op pc env.mode st0 m)
      (bexp64W m != 0 && bexp64W m != 2047) st0 (Fast.fld64 m).1 (f m) =
      stepK fb env op pc (arithM64PCk fb op pc env.mode st0 m) (bexp64W m != 0 && bexp64W m != 2047) st0
        (Fast.fld64 m).1 (fb.base.mem64 m) := by
  rw [arithM64PCk_mem fb f op pc env.mode st0 m h1]
  exact stepK_op fb env op pc _ _ st0 _ _ _ h2

theorem stepInt_rnd (fb : FBP) (f : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (w : Nat) (st0 : F80) (n : BitVec w) (o : Operand)
    (h1 : (!isExt pc && intPRndClsW fb op pc env.mode w st0 n) = false)
    (h2 : (!isExt pc && stepRebiasRndCls env op pc (arithIntPCk fb op pc env.mode w st0 n)
      (tinyV fb env op pc true st0 (fildK fb.base w n).1 o) true st0 (fildK fb.base w n).1) = false) :
    stepK { fb with rndSlowP := f } env op pc (arithIntPCk { fb with rndSlowP := f } op pc env.mode w st0 n)
      true st0 (fildK fb.base w n).1 o =
      stepK fb env op pc (arithIntPCk fb op pc env.mode w st0 n) true st0 (fildK fb.base w n).1 o := by
  rw [arithIntPCk_rnd fb f op pc env.mode w st0 n h1]
  exact stepK_rnd fb f env op pc _ true st0 _ o h2

theorem stepInt_mem (fb : FBP) (f : (w : Nat) → BitVec w → Operand)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (w : Nat) (st0 : F80) (n : BitVec w)
    (h1 : (if isExt pc then intClsW fb.base op env.mode w st0 n else intPClsW fb op pc env.mode w st0 n) = false)
    (h2 : stepOpCls env op (arithIntPCk fb op pc env.mode w st0 n)
      (tinyV fb env op pc true st0 (fildK fb.base w n).1 (fb.base.memInt w n)) true st0 (fildK fb.base w n).1 =
        false) :
    stepK { fb with base := { fb.base with memInt := f } } env op pc
      (arithIntPCk { fb with base := { fb.base with memInt := f } } op pc env.mode w st0 n)
      true st0 (fildK fb.base w n).1 (f w n) =
      stepK fb env op pc (arithIntPCk fb op pc env.mode w st0 n) true st0 (fildK fb.base w n).1
        (fb.base.memInt w n) := by
  rw [arithIntPCk_mem fb f op pc env.mode w st0 n h1]
  exact stepK_op fb env op pc _ _ st0 _ _ _ h2

/-! ## The operand form: `execArith`

`Fast.execArith` resolves on the operands themselves: `tinyO` and `rebiasO`
run `tinyW`/`rebiasW` on the canonical registers of two operands (marked or
not, with the specification's `tinyRef`/`rebiasRef` on the operands as the
slow path), and read nothing for an unsupported operand. -/

def tinyOk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : Operand) : Bool :=
  match dst, src with
  | some (a, _), some (b, _) => tinyWk fb op pc rm (ofCanon a) (ofCanon b) (fun _ => fb.tinyRef op pc rm dst src)
  | _, _ => false

def rebiasOk (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : Operand) :
    Option (Bool → F80 × Status) :=
  match dst, src with
  | some (a, _), some (b, _) =>
    rebiasWk fb op pc rm (ofCanon a) (ofCanon b) (fun _ => fb.rebiasRef op pc rm dst src)
  | _, _ => none

/-- The step of the operand form given its result `r`. -/
def stepOK (fb : FBP) (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (dst src : Operand) :
    Step F80 :=
  resolveF env.cw env.sw r false (fun _ => tinyOk fb op pc env.mode dst src)
    (fun _ => rebiasOk fb op pc env.mode dst src)

theorem execArith_k (env : X87.Env) (op : ArithOp) (dst src : Operand) :
    Fast.execArith env op dst src = (env.ready?).map fun pc =>
      stepOK prodP env op pc (arithPCk prodP op pc env.mode dst src) dst src := by
  unfold Fast.execArith stepOK
  congr 1; funext pc
  have ht : Fast.tinyO op pc env.mode dst src = tinyOk prodP op pc env.mode dst src := by
    unfold Fast.tinyO tinyOk; rfl
  have hr : Fast.rebiasO op pc env.mode dst src = rebiasOk prodP op pc env.mode dst src := by
    unfold Fast.rebiasO rebiasOk
    rcases dst with _ | ⟨a, _⟩ <;> rcases src with _ | ⟨b, _⟩ <;> simp only [rebiasW_k] <;> rfl
  simp only [ht, hr, arithPC_k]

/-- The canonical registers of two operands (`none`: an unsupported one). -/
def canon2 (dst src : Operand) : Option (F80 × F80) :=
  match dst, src with
  | some (a, _), some (b, _) => some (ofCanon a, ofCanon b)
  | _, _ => none

theorem tinyOk_eq (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : Operand) :
    tinyOk fb op pc rm dst src = match canon2 dst src with
      | some (x, y) => tinyWk fb op pc rm x y (fun _ => fb.tinyRef op pc rm dst src)
      | none => false := by
  rcases dst with _ | ⟨a, _⟩ <;> rcases src with _ | ⟨b, _⟩ <;> rfl

theorem rebiasOk_eq (fb : FBP) (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : Operand) :
    rebiasOk fb op pc rm dst src = match canon2 dst src with
      | some (x, y) => rebiasWk fb op pc rm x y (fun _ => fb.rebiasRef op pc rm dst src)
      | none => none := by
  rcases dst with _ | ⟨a, _⟩ <;> rcases src with _ | ⟨b, _⟩ <;> rfl

/-- The classes of the operand form, on the canonical registers. -/
def onCanon (dst src : Operand) (k : F80 → F80 → Bool) : Bool :=
  match canon2 dst src with
  | some (x, y) => k x y
  | none => false

/-- `tinyRef` runs in the operand form. -/
def opTinyRefCls (env : X87.Env) (op : ArithOp) (r : F80 × Status) (dst src : Operand) : Bool :=
  tinyForced env.cw r.2.flags && onCanon dst src (exNone op)

def opTinySlowCls (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (dst src : Operand) :
    Bool :=
  tinyForced env.cw r.2.flags && onCanon dst src (tinyWCls op pc)

def opRebiasRefCls (env : X87.Env) (op : ArithOp) (r : F80 × Status) (t : Bool) (dst src : Operand) : Bool :=
  rebiasF env r t && onCanon dst src (rebiasSlowCls op)

def opRebiasRndCls (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (t : Bool)
    (dst src : Operand) : Bool :=
  (rebiasAt env.cw r.2.flags t true && onCanon dst src fun x y => rebiasRndCls op pc env.mode x y true) ||
    (rebiasAt env.cw r.2.flags t false && onCanon dst src fun x y => rebiasRndCls op pc env.mode x y false)

theorem stepOK_tinyRef (fb : FBP) (f : ArithOp → Precision → RoundingMode → Operand → Operand → Bool)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (dst src : Operand)
    (h : opTinyRefCls env op r dst src = false) :
    stepOK { fb with tinyRef := f } env op pc r dst src = stepOK fb env op pc r dst src := by
  unfold opTinyRefCls onCanon at h
  unfold stepOK
  apply resolveF_congr
  · intro hf
    rw [hf, Bool.true_and] at h
    rw [tinyOk_eq, tinyOk_eq]
    split
    · rename_i x y hc; rw [hc] at h
      rw [tinyWk_slow _ op pc env.mode x y _ (fun _ => fb.tinyRef op pc env.mode dst src) h]
      rfl
    · rfl
  · intro _ _; rfl

theorem stepOK_tinySlow (fb : FBP) (f : Format → RoundingMode → Bool → U128 → Int → Bool)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (dst src : Operand)
    (h : opTinySlowCls env op pc r dst src = false) :
    stepOK { fb with tinySlow := f } env op pc r dst src = stepOK fb env op pc r dst src := by
  unfold opTinySlowCls onCanon at h
  unfold stepOK
  apply resolveF_congr
  · intro hf
    rw [hf, Bool.true_and] at h
    rw [tinyOk_eq, tinyOk_eq]
    split
    · rename_i x y hc; rw [hc] at h
      exact tinyWk_tiny fb f op pc env.mode x y _ h
    · rfl
  · intro _ _; rfl

/-- The tininess value of the operand form. -/
def tinyOV (fb : FBP) (env : X87.Env) (op : ArithOp) (pc : Precision) (dst src : Operand) : Bool :=
  tinyOk fb op pc env.mode dst src

theorem stepOK_rebiasRef (fb : FBP)
    (f : ArithOp → Precision → RoundingMode → Operand → Operand → Option (Bool → F80 × Status))
    (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (dst src : Operand)
    (h : opRebiasRefCls env op r (tinyOV fb env op pc dst src) dst src = false) :
    stepOK { fb with rebiasRef := f } env op pc r dst src = stepOK fb env op pc r dst src := by
  unfold opRebiasRefCls rebiasF onCanon at h
  unfold stepOK
  apply resolveF_congr
  · intro _; rfl
  · intro ovf hf
    change rebiasAt env.cw r.2.flags (tinyOV fb env op pc dst src) ovf = true at hf
    have hf' : (rebiasAt env.cw r.2.flags (tinyOV fb env op pc dst src) true ||
        rebiasAt env.cw r.2.flags (tinyOV fb env op pc dst src) false) = true := by
      cases ovf
      · exact Bool.or_eq_true_iff.2 (Or.inr hf)
      · exact Bool.or_eq_true_iff.2 (Or.inl hf)
    rw [hf', Bool.true_and] at h
    rw [rebiasOk_eq, rebiasOk_eq]
    split
    · rename_i x y hc; rw [hc] at h
      rw [rebiasWk_slow _ op pc env.mode x y _ (fun _ => fb.rebiasRef op pc env.mode dst src) h]
      rfl
    · rfl

theorem stepOK_rnd (fb : FBP) (f : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (dst src : Operand)
    (h : (!isExt pc && opRebiasRndCls env op pc r (tinyOV fb env op pc dst src) dst src) = false) :
    stepOK { fb with rndSlowP := f } env op pc r dst src = stepOK fb env op pc r dst src := by
  unfold opRebiasRndCls onCanon at h
  unfold stepOK
  apply resolveF_congr
  · intro _; rfl
  · intro ovf hf
    change rebiasAt env.cw r.2.flags (tinyOV fb env op pc dst src) ovf = true at hf
    rw [rebiasOk_eq, rebiasOk_eq]
    split
    · rename_i x y hc
      rw [hc] at h
      apply rebiasWk_rnd
      cases hx : isExt pc
      · rw [hx, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at h
        rw [Bool.not_false, Bool.true_and]
        cases ovf
        · have := h.2; rw [hf, Bool.true_and] at this; exact this
        · have := h.1; rw [hf, Bool.true_and] at this; exact this
      · rfl
    · rfl

theorem stepOK_base (fb : FBP) (f : RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (r : F80 × Status) (dst src : Operand)
    (h : (isExt pc && opRebiasRndCls env op pc r (tinyOV fb env op pc dst src) dst src) = false) :
    stepOK { fb with base := { fb.base with rndSlow := f } } env op pc r dst src = stepOK fb env op pc r dst src := by
  unfold opRebiasRndCls onCanon at h
  unfold stepOK
  apply resolveF_congr
  · intro _; rfl
  · intro ovf hf
    change rebiasAt env.cw r.2.flags (tinyOV fb env op pc dst src) ovf = true at hf
    rw [rebiasOk_eq, rebiasOk_eq]
    split
    · rename_i x y hc
      rw [hc] at h
      apply rebiasWk_base
      cases hx : isExt pc
      · rfl
      · rw [hx, Bool.true_and, Bool.or_eq_false_iff] at h
        rw [Bool.true_and]
        cases ovf
        · have := h.2; rw [hf, Bool.true_and] at this; exact this
        · have := h.1; rw [hf, Bool.true_and] at this; exact this
    · rfl

theorem arithPCk_baseRnd (fb : FBP) (g : RoundingMode → Bool → U128 → Int → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand)
    (h : (isExt pc && opBRndCls op rm x y) = false) :
    arithPCk { fb with base := { fb.base with rndSlow := g } } op pc rm x y = arithPCk fb op pc rm x y := by
  cases pc <;> simp only [isExt, Bool.true_and] at h <;> simp only [arithPCk]
  · rfl
  · rfl
  · exact opBK_rnd fb.base g op rm x y h

theorem arithPCk_baseRef (fb : FBP) (g : ArithOp → RoundingMode → Operand → Operand → F80 × Status)
    (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Operand)
    (h : (isExt pc && opBCls op rm x y) = false) :
    arithPCk { fb with base := { fb.base with arithRef := g } } op pc rm x y = arithPCk fb op pc rm x y := by
  cases pc <;> simp only [isExt, Bool.true_and] at h <;> simp only [arithPCk]
  · rfl
  · rfl
  · exact opBK_ref fb.base g op rm x y h

/-- The composite pins of the operand form for the fields read by both its
result and its thunks. -/
theorem stepOp_rnd (fb : FBP) (f : Precision → RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (dst src : Operand)
    (h1 : (!isExt pc && opBPRndCls op pc env.mode dst src) = false)
    (h2 : (!isExt pc && opRebiasRndCls env op pc (arithPCk fb op pc env.mode dst src)
      (tinyOV fb env op pc dst src) dst src) = false) :
    stepOK { fb with rndSlowP := f } env op pc (arithPCk { fb with rndSlowP := f } op pc env.mode dst src) dst src =
      stepOK fb env op pc (arithPCk fb op pc env.mode dst src) dst src := by
  rw [arithPCk_rnd fb f op pc env.mode dst src h1]
  exact stepOK_rnd fb f env op pc _ dst src h2

theorem stepOp_baseRnd (fb : FBP) (f : RoundingMode → Bool → U128 → Int → F80 × Status)
    (env : X87.Env) (op : ArithOp) (pc : Precision) (dst src : Operand)
    (h1 : (isExt pc && opBRndCls op env.mode dst src) = false)
    (h2 : (isExt pc && opRebiasRndCls env op pc (arithPCk fb op pc env.mode dst src)
      (tinyOV fb env op pc dst src) dst src) = false) :
    stepOK { fb with base := { fb.base with rndSlow := f } } env op pc
      (arithPCk { fb with base := { fb.base with rndSlow := f } } op pc env.mode dst src) dst src =
      stepOK fb env op pc (arithPCk fb op pc env.mode dst src) dst src := by
  rw [arithPCk_baseRnd fb f op pc env.mode dst src h1]
  exact stepOK_base fb f env op pc _ dst src h2

/-! ## Stores: `execFst32`, `execFst64` -/

def stepFstK (fb : FBP) (env : X87.Env) (dst : Format) {w : Nat} (r : BitVec w × Status) (x : F80) : Step (BitVec w) :=
  resolveF env.cw env.sw r false (fun _ => storeTinyWk fb dst env.mode x) (fun _ => none)

theorem execFst32_k (env : X87.Env) (x : F80) :
    Fast.execFst32 env x = (env.ready?).map fun _ => stepFstK prodP env .binary32 (X87.fst32 env.mode x) x := rfl

theorem execFst64_k (env : X87.Env) (x : F80) :
    Fast.execFst64 env x = (env.ready?).map fun _ => stepFstK prodP env .binary64 (X87.fst64 env.mode x) x := rfl

theorem stepFstK_ref (fb : FBP) (f : Format → RoundingMode → F80 → Bool) (env : X87.Env) (dst : Format) {w : Nat}
    (r : BitVec w × Status) (x : F80) (h : (tinyForced env.cw r.2.flags && storeRefCls x) = false) :
    stepFstK { fb with storeTinyRef := f } env dst r x = stepFstK fb env dst r x := by
  unfold stepFstK
  apply resolveF_congr
  · intro hf; rw [hf, Bool.true_and] at h; exact storeTinyWk_ref fb f dst env.mode x h
  · intro _ _; rfl

theorem stepFstK_tiny (fb : FBP) (f : Format → RoundingMode → Bool → U128 → Int → Bool) (env : X87.Env)
    (dst : Format) {w : Nat} (r : BitVec w × Status) (x : F80)
    (h : (tinyForced env.cw r.2.flags && storeTinyCls dst x) = false) :
    stepFstK { fb with tinySlow := f } env dst r x = stepFstK fb env dst r x := by
  unfold stepFstK
  apply resolveF_congr
  · intro hf; rw [hf, Bool.true_and] at h; exact storeTinyWk_tiny fb f dst env.mode x h
  · intro _ _; rfl

end X86FloatTest.X87PathsPC
