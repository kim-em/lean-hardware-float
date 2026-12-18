/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# The x87 dispatch with its fallbacks as parameters

Test code only.  Each fallback of the compiled x87 operations (the
reference rounding `Fast.rndSlow`, `Fast.arithRef`, `Fast.sqrtRef`,
`Fast.fmaSlow`, `X87.compare`, `X87.fcomM32`/`fcomM64`, the memory
operands `X87.mem32`/`mem64`/`memInt`, `X87.Ref.fist` and `X87.Ref.ofInt`)
is a field of `FB`.  Each dispatch has a *skeleton* here, the same code with
every fallback read from an `FB`; `prod` holds the real fallbacks, and the
`_k` theorems state that the production function is its skeleton at `prod`
(`rfl`, so the skeleton is the code).  Each fallback has a *path
classifier*, a `Bool` computed from the dispatch's own guard functions, and
a pin theorem (`_pin`): when the classifier is `false`, the skeleton's
result does not depend on that fallback (any other function in its field
gives the same result), so the fallback is not run.  Where a fallback is
called at one site (`rndXk`, `twoWk`, …) an `_in` theorem states that a
`true` classifier gives exactly the fallback's result, so the classifier is
the dispatch's decision.

`X87PathCount.lean` evaluates the classifiers over the x87 corpus.
-/

namespace HardwareFloatTest.X87Paths

open IEEEFloat IEEEFloat.Fast X86Float X86Float.X87 X86Float.X87.Fast

/-- The fallbacks. -/
structure FB where
  rndSlow : RoundingMode → Bool → U128 → Int → Ext × Status
  arithRef : ArithOp → RoundingMode → Operand → Operand → Ext × Status
  sqrtRef : RoundingMode → Operand → Ext × Status
  fmaSlow : RoundingMode → Ext → Ext → Ext → Ext × Status
  compare : Bool → Operand → Operand → Spec.Cmp × Flags
  fcomM32 : F80 → BitVec 32 → CmpOutcome
  fcomM64 : F80 → BitVec 64 → CmpOutcome
  mem32 : BitVec 32 → Operand
  mem64 : BitVec 64 → Operand
  memInt : (w : Nat) → BitVec w → Operand
  fist : RoundingMode → (w : Nat) → F80 → BitVec w × Status
  ofInt : RoundingMode → Int → F80 × Status

/-- The fallbacks of the compiled code. -/
def prod : FB :=
  ⟨Fast.rndSlow, Fast.arithRef, Fast.sqrtRef, Fast.fmaSlow, X87.compare, X87.fcomM32, X87.fcomM64,
    X87.mem32, X87.mem64, X87.memInt, X87.Ref.fist, X87.Ref.ofInt⟩

/-! ## The rounding: `rndSlow` -/

def rndWk (fb : FB) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) : Ext × Status :=
  let L := U128.log2 c
  let E : Int := (L : Int) + j
  if 16384 ≤ E then
    (ovW rm neg, { flags := { overflow := true, precision := true }, c1 := ovInf rm neg })
  else if E ≤ -16385 then rndTiny rm neg c j L
  else fb.rndSlow rm neg c j

def rndXk (fb : FB) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    Option (Ext × Status) :=
  match rnd rm neg c j with
  | some r => some r
  | none => if c.hi == 0 && c.lo == 0 then none else some (rndWk fb rm neg c j)

theorem rndX_k (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    rndX rm neg c j = rndXk prod rm neg c j := rfl

/-- `rndSlow` runs: the normal path declines (`rnd` is `none`), `c` is not
zero, and the result exponent is in neither the overflow nor the tiny
range. -/
def rndCls (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) : Bool :=
  (rnd rm neg c j).isNone && !(c.hi == 0 && c.lo == 0) &&
    !decide (16384 ≤ (U128.log2 c : Int) + j) && !decide ((U128.log2 c : Int) + j ≤ -16385)

theorem rndXk_pin (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status)
    (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) (h : rndCls rm neg c j = false) :
    rndXk { fb with rndSlow := g } rm neg c j = rndXk fb rm neg c j := by
  unfold rndXk
  split
  · rfl
  · rename_i hr
    unfold rndCls at h
    rw [hr] at h
    split
    · rfl
    · rename_i hz
      unfold rndWk
      simp only [Option.isNone_none, Bool.true_and, hz, Bool.not_false,
        Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at h ⊢
      split
      · rfl
      · split
        · rfl
        · rcases h with h | h <;> contradiction

theorem rndXk_in (fb : FB) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int)
    (h : rndCls rm neg c j = true) : rndXk fb rm neg c j = some (fb.rndSlow rm neg c j) := by
  unfold rndCls at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Option.isNone_iff_eq_none]
    at h
  obtain ⟨⟨⟨hr, hz⟩, h1⟩, h2⟩ := h
  unfold rndXk rndWk
  rw [hr]
  simp only [hz, Bool.false_eq_true, ite_false, h1, h2]

theorem rndXk_isNone (fb fb' : FB) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int) :
    (rndXk fb rm neg c j).isNone = (rndXk fb' rm neg c j).isNone := by
  unfold rndXk; split
  · rfl
  · split <;> rfl

/-! ## The kernels -/

/-- The rounding input of `addW`: the ordered operands' exact sum. -/
def addIn (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) :
    Bool × U128 × Int :=
  let core (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) :=
    let X := up63 m1
    let Y := U128.shrSticky (up63 m2) (e1 - e2)
    let S := if s1 == s2 then U128.add X Y else U128.sub X Y
    (s1, S, (e1 : Int) - 16446 - 63)
  if e2 < e1 || (e1 == e2 && m2 ≤ m1) then core s1 e1 m1 s2 e2 m2 else core s2 e2 m2 s1 e1 m1

def mulIn (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) :
    Bool × U128 × Int :=
  (s1 != s2, U128.mul64 m1 m2, (e1 : Int) + e2 - 32892)

def divIn (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) :
    Option (Bool × U128 × Int) :=
  let n1 := normU m1
  let n2 := normU m2
  match quot66 n1.1 n2.1 with
  | none => none
  | some c => some (s1 != s2, c, (e1 : Int) - e2 - 66 - n1.2 + n2.2)

/-- The rounding input of an arithmetic kernel (`none`: the kernel declines
before rounding). -/
def opIn (op : ArithOp) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) :
    Option (Bool × U128 × Int) :=
  match op with
  | .add => some (addIn s1 e1 m1 s2 e2 m2)
  | .sub => some (addIn s1 e1 m1 (!s2) e2 m2)
  | .subr => some (addIn s2 e2 m2 (!s1) e1 m1)
  | .mul => some (mulIn s1 e1 m1 s2 e2 m2)
  | .div => divIn s1 e1 m1 s2 e2 m2
  | .divr => divIn s2 e2 m2 s1 e1 m1

def roundIn (fb : FB) (rm : RoundingMode) : Option (Bool × U128 × Int) → Option (Ext × Status)
  | some (n, c, j) => rndXk fb rm n c j
  | none => none

def opWk (fb : FB) (op : ArithOp) (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64)
    (s2 : Bool) (e2 : Nat) (m2 : UInt64) : Option (Ext × Status) :=
  roundIn fb rm (opIn op s1 e1 m1 s2 e2 m2)

theorem addW_k (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat)
    (m2 : UInt64) : addW rm s1 e1 m1 s2 e2 m2 = roundIn prod rm (some (addIn s1 e1 m1 s2 e2 m2)) := by
  unfold addW addIn
  split <;> rfl

theorem mulW_k (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat)
    (m2 : UInt64) : mulW rm s1 e1 m1 s2 e2 m2 = roundIn prod rm (some (mulIn s1 e1 m1 s2 e2 m2)) :=
  rfl

theorem divW_k (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat)
    (m2 : UInt64) : divW rm s1 e1 m1 s2 e2 m2 = roundIn prod rm (divIn s1 e1 m1 s2 e2 m2) := by
  unfold divW divIn
  simp only
  rcases hq : quot66 (normU m1).1 (normU m2).1 with _ | c <;> rfl

theorem opW_k (op : ArithOp) (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool)
    (e2 : Nat) (m2 : UInt64) : opW op rm s1 e1 m1 s2 e2 m2 = opWk prod op rm s1 e1 m1 s2 e2 m2 := by
  cases op <;> simp only [opW, opWk, opIn, addW_k, mulW_k, divW_k]

/-- `rndSlow` runs in a kernel given its rounding input. -/
def inCls (rm : RoundingMode) : Option (Bool × U128 × Int) → Bool
  | some (n, c, j) => rndCls rm n c j
  | none => false

theorem roundIn_pin (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status)
    (rm : RoundingMode) (i : Option (Bool × U128 × Int)) (h : inCls rm i = false) :
    roundIn { fb with rndSlow := g } rm i = roundIn fb rm i := by
  rcases i with _ | ⟨n, c, j⟩
  · rfl
  · exact rndXk_pin fb g rm n c j h

theorem roundIn_isNone (fb fb' : FB) (rm : RoundingMode) (i : Option (Bool × U128 × Int)) :
    (roundIn fb rm i).isNone = (roundIn fb' rm i).isNone := by
  rcases i with _ | ⟨n, c, j⟩
  · rfl
  · exact rndXk_isNone fb fb' rm n c j

/-! ## Two registers: `twoW`, `slowW`, `arithReg` -/

def twoWk (fb : FB) (op : ArithOp) (rm : RoundingMode) (x y : Ext) (slow : Unit → Ext × Status) :
    Ext × Status :=
  match finW x, finW y with
  | some (s1, e1, m1, d1), some (s2, e2, m2, d2) =>
    match opWk fb op rm s1 e1 m1 s2 e2 m2 with
    | some r => markR (d1 || d2) (orDE (decide (m1 < 0x8000000000000000) || decide (m2 < 0x8000000000000000)) r)
    | none => slow ()
  | _, _ => slow ()

theorem twoW_k (op : ArithOp) (rm : RoundingMode) (x y : Ext) (slow : Unit → Ext × Status) :
    twoW op rm x y slow = twoWk prod op rm x y slow := by
  unfold twoW twoWk
  simp only [opW_k]
  rfl

/-- `twoW` runs its slow path. -/
def twoCls (op : ArithOp) (rm : RoundingMode) (x y : Ext) : Bool :=
  match finW x, finW y with
  | some (s1, e1, m1, _), some (s2, e2, m2, _) => (roundIn prod rm (opIn op s1 e1 m1 s2 e2 m2)).isNone
  | _, _ => true

/-- `rndSlow` runs in `twoW`. -/
def twoRndCls (op : ArithOp) (rm : RoundingMode) (x y : Ext) : Bool :=
  match finW x, finW y with
  | some (s1, e1, m1, _), some (s2, e2, m2, _) => inCls rm (opIn op s1 e1 m1 s2 e2 m2)
  | _, _ => false

theorem twoWk_slow (fb : FB) (op : ArithOp) (rm : RoundingMode) (x y : Ext)
    (slow slow' : Unit → Ext × Status) (h : twoCls op rm x y = false) :
    twoWk fb op rm x y slow = twoWk fb op rm x y slow' := by
  unfold twoCls at h
  unfold twoWk
  split
  · rename_i s1 e1 m1 d1 s2 e2 m2 d2 hx hy
    rw [hx, hy] at h
    simp only at h
    unfold opWk
    rw [roundIn_isNone prod fb] at h
    split
    · rfl
    · rename_i hn; rw [hn] at h; cases h
  · rename_i hxy
    split at h
    · rename_i hx hy; exact absurd hy (hxy _ _ _ _ _ _ _ _ hx)
    · cases h

theorem twoWk_in (fb : FB) (op : ArithOp) (rm : RoundingMode) (x y : Ext)
    (slow : Unit → Ext × Status) (h : twoCls op rm x y = true) : twoWk fb op rm x y slow = slow () := by
  unfold twoCls at h
  unfold twoWk
  split
  · rename_i s1 e1 m1 d1 s2 e2 m2 d2 hx hy
    rw [hx, hy] at h
    simp only at h
    unfold opWk
    rw [roundIn_isNone prod fb] at h
    split
    · rename_i r hr; rw [hr] at h; cases h
    · rfl
  · rfl

theorem twoWk_rnd (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status) (op : ArithOp)
    (rm : RoundingMode) (x y : Ext) (slow : Unit → Ext × Status) (h : twoRndCls op rm x y = false) :
    twoWk { fb with rndSlow := g } op rm x y slow = twoWk fb op rm x y slow := by
  unfold twoRndCls at h
  unfold twoWk
  split
  · rename_i s1 e1 m1 d1 s2 e2 m2 d2 hx hy
    rw [hx, hy] at h
    simp only at h
    unfold opWk
    rw [roundIn_pin fb g rm _ h]
  · rfl

/-- A skeleton reads `rndSlow` only through the kernels. -/
theorem twoWk_other (fb : FB) (op : ArithOp) (rm : RoundingMode) (x y : Ext)
    (slow : Unit → Ext × Status) (fb' : FB) (h : fb'.rndSlow = fb.rndSlow) :
    twoWk fb' op rm x y slow = twoWk fb op rm x y slow := by
  cases fb; cases fb'; simp only at h; subst h; rfl

def slowWk (fb : FB) (op : ArithOp) (rm : RoundingMode) (x y : Ext) : Ext × Status :=
  if unsW x || unsW y then unsR else fb.arithRef op rm (reg x.toBits) (reg y.toBits)

def arithRegK (fb : FB) (op : ArithOp) (rm : RoundingMode) (x y : Ext) : Ext × Status :=
  twoWk fb op rm x y (fun _ => slowWk fb op rm x y)

theorem arithReg_k (op : ArithOp) (rm : RoundingMode) (x y : Ext) :
    Fast.arithReg op rm x y = arithRegK prod op rm x y := by
  unfold Fast.arithReg arithRegK; rw [twoW_k]; rfl

/-- `arithRef` runs in `arithReg`: `twoW` declines and neither register is
unsupported. -/
def arithRegRefCls (op : ArithOp) (rm : RoundingMode) (x y : Ext) : Bool :=
  twoCls op rm x y && !(unsW x || unsW y)

theorem arithRegK_ref (fb : FB) (g : ArithOp → RoundingMode → Operand → Operand → Ext × Status)
    (op : ArithOp) (rm : RoundingMode) (x y : Ext) (h : arithRegRefCls op rm x y = false) :
    arithRegK { fb with arithRef := g } op rm x y = arithRegK fb op rm x y := by
  unfold arithRegK
  rw [twoWk_other fb op rm x y _ { fb with arithRef := g } rfl]
  cases ht : twoCls op rm x y
  · exact twoWk_slow fb op rm x y _ _ ht
  · rw [twoWk_in fb op rm x y _ ht, twoWk_in fb op rm x y _ ht]
    unfold arithRegRefCls at h
    rw [ht, Bool.true_and, Bool.not_eq_false'] at h
    unfold slowWk; rw [ite_eq_left h, ite_eq_left h]

theorem arithRegK_rnd (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status)
    (op : ArithOp) (rm : RoundingMode) (x y : Ext) (h : twoRndCls op rm x y = false) :
    arithRegK { fb with rndSlow := g } op rm x y = arithRegK fb op rm x y := by
  unfold arithRegK
  exact twoWk_rnd fb g op rm x y _ h

/-! ## A register and a memory operand: `slowO`, `arithM32`, `arithM64` -/

/-- The memory operand `y` is a thunk, forced only for a supported register. -/
def slowOk (fb : FB) (op : ArithOp) (rm : RoundingMode) (x : Ext) (y : Unit → Operand) :
    Ext × Status :=
  if unsW x then unsR else fb.arithRef op rm (reg x.toBits) (y ())

def arithM32K (fb : FB) (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F32) :
    Ext × Status :=
  let be := bexp32W m
  if be != 0 && be != 255 then
    twoWk fb op rm st0 (Fast.fld32 m).1 (fun _ => slowOk fb op rm st0 (fun _ => fb.mem32 m.toBits))
  else slowOk fb op rm st0 (fun _ => fb.mem32 m.toBits)

def arithM64K (fb : FB) (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F64) :
    Ext × Status :=
  let be := bexp64W m
  if be != 0 && be != 2047 then
    twoWk fb op rm st0 (Fast.fld64 m).1 (fun _ => slowOk fb op rm st0 (fun _ => fb.mem64 m.toBits))
  else slowOk fb op rm st0 (fun _ => fb.mem64 m.toBits)

theorem arithM32_k (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F32) :
    Fast.arithM32 op rm st0 m = arithM32K prod op rm st0 m := by
  unfold Fast.arithM32 arithM32K; simp only [twoW_k]; rfl

theorem arithM64_k (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F64) :
    Fast.arithM64 op rm st0 m = arithM64K prod op rm st0 m := by
  unfold Fast.arithM64 arithM64K; simp only [twoW_k]; rfl

/-- The memory operand and `arithRef` run in `arithM32`: the memory operand
is outside the fast load, or `twoW` declines; and the register is
supported. -/
def m32Cls (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F32) : Bool :=
  (!(bexp32W m != 0 && bexp32W m != 255) || twoCls op rm st0 (Fast.fld32 m).1) && !unsW st0

def m64Cls (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F64) : Bool :=
  (!(bexp64W m != 0 && bexp64W m != 2047) || twoCls op rm st0 (Fast.fld64 m).1) && !unsW st0

def m32RndCls (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F32) : Bool :=
  (bexp32W m != 0 && bexp32W m != 255) && twoRndCls op rm st0 (Fast.fld32 m).1

def m64RndCls (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F64) : Bool :=
  (bexp64W m != 0 && bexp64W m != 2047) && twoRndCls op rm st0 (Fast.fld64 m).1

/-- `slowO` reads its operand and `arithRef` only for a supported register. -/
theorem slowOk_uns (fb fb' : FB) (op : ArithOp) (rm : RoundingMode) (x : Ext)
    (y y' : Unit → Operand)
    (h : unsW x = true) : slowOk fb op rm x y = slowOk fb' op rm x y' := by
  unfold slowOk; rw [ite_eq_left h, ite_eq_left h]

/-- The pin of the memory forms, for any field that only the slow path reads. -/
theorem memK_pin (fb fb' : FB) (op : ArithOp) (rm : RoundingMode) (st0 y : Ext)
    (guard : Bool) (o o' : Unit → Operand) (hr : fb'.rndSlow = fb.rndSlow)
    (h : ((!guard || twoCls op rm st0 y) && !unsW st0) = false) :
    (if guard = true then twoWk fb' op rm st0 y (fun _ => slowOk fb' op rm st0 o')
      else slowOk fb' op rm st0 o') =
    (if guard = true then twoWk fb op rm st0 y (fun _ => slowOk fb op rm st0 o)
      else slowOk fb op rm st0 o) := by
  rw [twoWk_other fb op rm st0 y _ fb' hr]
  cases hu : unsW st0
  · rw [hu, Bool.not_false, Bool.and_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    rw [ite_eq_left h.1, ite_eq_left h.1]
    exact twoWk_slow fb op rm st0 y _ _ h.2
  · cases guard
    · exact slowOk_uns fb' fb op rm st0 o' o hu
    · simp only [ite_true]
      cases ht : twoCls op rm st0 y
      · exact twoWk_slow fb op rm st0 y _ _ ht
      · rw [twoWk_in fb op rm st0 y _ ht, twoWk_in fb op rm st0 y _ ht]
        exact slowOk_uns fb' fb op rm st0 o' o hu

theorem arithM32K_ref (fb : FB) (g : ArithOp → RoundingMode → Operand → Operand → Ext × Status)
    (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F32) (h : m32Cls op rm st0 m = false) :
    arithM32K { fb with arithRef := g } op rm st0 m = arithM32K fb op rm st0 m := by
  unfold arithM32K; simp only
  exact memK_pin fb _ op rm st0 _ _ _ _ rfl h

theorem arithM32K_mem (fb : FB) (g : BitVec 32 → Operand)
    (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F32) (h : m32Cls op rm st0 m = false) :
    arithM32K { fb with mem32 := g } op rm st0 m = arithM32K fb op rm st0 m := by
  unfold arithM32K; simp only
  exact memK_pin fb _ op rm st0 _ _ _ _ rfl h

theorem arithM64K_ref (fb : FB) (g : ArithOp → RoundingMode → Operand → Operand → Ext × Status)
    (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F64) (h : m64Cls op rm st0 m = false) :
    arithM64K { fb with arithRef := g } op rm st0 m = arithM64K fb op rm st0 m := by
  unfold arithM64K; simp only
  exact memK_pin fb _ op rm st0 _ _ _ _ rfl h

theorem arithM64K_mem (fb : FB) (g : BitVec 64 → Operand)
    (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F64) (h : m64Cls op rm st0 m = false) :
    arithM64K { fb with mem64 := g } op rm st0 m = arithM64K fb op rm st0 m := by
  unfold arithM64K; simp only
  exact memK_pin fb _ op rm st0 _ _ _ _ rfl h

theorem arithM32K_rnd (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status)
    (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F32) (h : m32RndCls op rm st0 m = false) :
    arithM32K { fb with rndSlow := g } op rm st0 m = arithM32K fb op rm st0 m := by
  unfold arithM32K m32RndCls at *; simp only at *
  split
  · rename_i hg; rw [hg, Bool.true_and] at h; exact twoWk_rnd fb g op rm st0 _ _ h
  · rfl

theorem arithM64K_rnd (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status)
    (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F64) (h : m64RndCls op rm st0 m = false) :
    arithM64K { fb with rndSlow := g } op rm st0 m = arithM64K fb op rm st0 m := by
  unfold arithM64K m64RndCls at *; simp only at *
  split
  · rename_i hg; rw [hg, Bool.true_and] at h; exact twoWk_rnd fb g op rm st0 _ _ h
  · rfl

/-! ## Integer loads: `ofInt`, `fild`, `arithInt` -/

def ofIntBigK (fb : FB) (rm : RoundingMode) (n : Int) : Ext × Status :=
  match rndXk fb rm (decide (n < 0)) (u128Of n.natAbs) 0 with
  | some r => r
  | none => ((⟨0, 0⟩ : Ext), {})

def ofIntWk (fb : FB) (rm : RoundingMode) (n : Int) : Ext × Status :=
  if n.natAbs < 2 ^ 64 then (ofMag (decide (n < 0)) n.natAbs.toUInt64, {})
  else ofIntBigK fb rm n

def ofIntK (fb : FB) (rm : RoundingMode) (n : Int) : Ext × Status :=
  if n.natAbs < 2 ^ 128 then ofIntWk fb rm n else Ext.lift (fb.ofInt rm n)

def fildK (fb : FB) (w : Nat) (n : BitVec w) : Ext × Status :=
  if h : w = 64 then ofIntS (Int64.ofBitVec (h ▸ n)).toInt
  else if w ≤ 64 then ofIntS n.toInt
  else if w ≤ 128 then ofIntWk fb .nearestEven n.toInt
  else ofIntK fb .nearestEven n.toInt

theorem ofInt_k (rm : RoundingMode) (n : Int) : Fast.ofInt rm n = ofIntK prod rm n := rfl
theorem fild_k (w : Nat) (n : BitVec w) : Fast.fild w n = fildK prod w n := rfl

/-- `rndSlow` runs in `ofIntW`: a magnitude of at least `2^64` whose
rounding takes it. -/
def ofIntRndCls (rm : RoundingMode) (n : Int) : Bool :=
  !decide (n.natAbs < 2 ^ 64) && rndCls rm (decide (n < 0)) (u128Of n.natAbs) 0

/-- `rndSlow` runs in `ofInt`: below `2^128` (the reference above), as in
`ofIntW`. -/
def ofIntKRndCls (rm : RoundingMode) (n : Int) : Bool :=
  decide (n.natAbs < 2 ^ 128) && ofIntRndCls rm n

/-- `Ref.ofInt` runs in `ofInt`: a magnitude of at least `2^128`. -/
def ofIntRefCls (n : Int) : Bool := !decide (n.natAbs < 2 ^ 128)

theorem ofIntWk_rnd (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status)
    (rm : RoundingMode) (n : Int) (h : ofIntRndCls rm n = false) :
    ofIntWk { fb with rndSlow := g } rm n = ofIntWk fb rm n := by
  unfold ofIntWk ofIntBigK
  split
  · rfl
  · rename_i h1
    unfold ofIntRndCls at h
    rw [decide_eq_false h1, Bool.not_false, Bool.true_and] at h
    rw [rndXk_pin fb g rm _ _ _ h]

theorem ofIntK_rnd (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status)
    (rm : RoundingMode) (n : Int) (h : ofIntKRndCls rm n = false) :
    ofIntK { fb with rndSlow := g } rm n = ofIntK fb rm n := by
  unfold ofIntK; split
  · rename_i h1
    unfold ofIntKRndCls at h
    rw [decide_eq_true h1, Bool.true_and] at h
    exact ofIntWk_rnd fb g rm n h
  · rfl

theorem ofIntK_ref (fb : FB) (g : RoundingMode → Int → F80 × Status) (rm : RoundingMode) (n : Int)
    (h : ofIntRefCls n = false) : ofIntK { fb with ofInt := g } rm n = ofIntK fb rm n := by
  unfold ofIntRefCls at h
  unfold ofIntK
  rw [ite_eq_left (of_decide_eq_true (by simpa using h)), ite_eq_left (of_decide_eq_true (by simpa using h))]
  rfl

/-- The integer that `fild` converts through `ofIntW` or `ofInt` (`none`:
the exact conversion of at most 64 bits). -/
def fildWide (w : Nat) (n : BitVec w) : Option Int :=
  if w ≤ 64 then none else some n.toInt

/-- `rndSlow` runs in `fild`: through `ofIntW` up to 128 bits, and through
`ofInt` above, whose magnitude guard comes first. -/
def fildRndCls (w : Nat) (n : BitVec w) : Bool :=
  match fildWide w n with
  | some i => if w ≤ 128 then ofIntRndCls .nearestEven i else ofIntKRndCls .nearestEven i
  | none => false

def fildRefCls (w : Nat) (n : BitVec w) : Bool :=
  !decide (w ≤ 128) && ofIntRefCls n.toInt

theorem fildK_rnd (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status) (w : Nat)
    (n : BitVec w) (h : fildRndCls w n = false) : fildK { fb with rndSlow := g } w n = fildK fb w n := by
  unfold fildRndCls fildWide at h
  unfold fildK
  split
  · rfl
  · split
    · rfl
    · rename_i h1 h2
      rw [ite_eq_right h2] at h
      split
      · rename_i h3; dsimp only at h; rw [ite_eq_left h3] at h; exact ofIntWk_rnd fb g _ _ h
      · rename_i h3; dsimp only at h; rw [ite_eq_right h3] at h; exact ofIntK_rnd fb g _ _ h

theorem fildK_ref (fb : FB) (g : RoundingMode → Int → F80 × Status) (w : Nat)
    (n : BitVec w) (h : fildRefCls w n = false) : fildK { fb with ofInt := g } w n = fildK fb w n := by
  unfold fildRefCls at h
  unfold fildK
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rename_i h3
        rw [decide_eq_false h3, Bool.not_false, Bool.true_and] at h
        exact ofIntK_ref fb g _ _ h

def arithIntK (fb : FB) (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : Ext) (n : BitVec w) :
    Ext × Status :=
  twoWk fb op rm st0 (fildK fb w n).1 (fun _ => slowOk fb op rm st0 (fun _ => fb.memInt w n))

theorem arithInt_k (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : Ext) (n : BitVec w) :
    Fast.arithInt op rm w st0 n = arithIntK prod op rm w st0 n := by
  unfold Fast.arithInt arithIntK; rw [twoW_k]; rfl

/-- `memInt` and `arithRef` run in `arithInt`: `twoW` declines on a
supported register (stated for any `fb`; the classifier is at `prod`). -/
def intClsW (fb : FB) (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : Ext) (n : BitVec w) :
    Bool :=
  twoCls op rm st0 (fildK fb w n).1 && !unsW st0

def intRndClsW (fb : FB) (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : Ext) (n : BitVec w) :
    Bool :=
  twoRndCls op rm st0 (fildK fb w n).1 || fildRndCls w n

theorem arithIntK_slow (fb fb' : FB) (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : Ext)
    (n : BitVec w) (hr : fb'.rndSlow = fb.rndSlow) (hf : fildK fb' w n = fildK fb w n)
    (h : intClsW fb op rm w st0 n = false) :
    arithIntK fb' op rm w st0 n = arithIntK fb op rm w st0 n := by
  unfold arithIntK intClsW at *
  rw [hf, twoWk_other fb op rm st0 _ _ fb' hr]
  cases hu : unsW st0
  · rw [hu, Bool.not_false, Bool.and_true] at h
    exact twoWk_slow fb op rm st0 _ _ _ h
  · cases ht : twoCls op rm st0 (fildK fb w n).1
    · exact twoWk_slow fb op rm st0 _ _ _ ht
    · rw [twoWk_in fb op rm st0 _ _ ht, twoWk_in fb op rm st0 _ _ ht]
      exact slowOk_uns fb' fb op rm st0 _ _ hu

theorem arithIntK_mem (fb : FB) (g : (w : Nat) → BitVec w → Operand) (op : ArithOp)
    (rm : RoundingMode) (w : Nat) (st0 : Ext) (n : BitVec w) (h : intClsW fb op rm w st0 n = false) :
    arithIntK { fb with memInt := g } op rm w st0 n = arithIntK fb op rm w st0 n :=
  arithIntK_slow fb _ op rm w st0 n rfl rfl h

theorem arithIntK_ref (fb : FB) (g : ArithOp → RoundingMode → Operand → Operand → Ext × Status)
    (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : Ext) (n : BitVec w)
    (h : intClsW fb op rm w st0 n = false) :
    arithIntK { fb with arithRef := g } op rm w st0 n = arithIntK fb op rm w st0 n :=
  arithIntK_slow fb _ op rm w st0 n rfl rfl h

theorem arithIntK_rnd (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status)
    (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : Ext) (n : BitVec w)
    (h : intRndClsW fb op rm w st0 n = false) :
    arithIntK { fb with rndSlow := g } op rm w st0 n = arithIntK fb op rm w st0 n := by
  unfold intRndClsW at h
  rw [Bool.or_eq_false_iff] at h
  unfold arithIntK
  rw [fildK_rnd fb g w n h.2]
  exact twoWk_rnd fb g op rm st0 _ _ h.1

/-! ## Operands: `opB` -/

def opBK (fb : FB) (op : ArithOp) (rm : RoundingMode) (x y : Operand) : Ext × Status :=
  match x, y with
  | some (a, false), some (b, false) =>
    twoWk fb op rm (Ext.ofBits (ofCanon a)) (Ext.ofBits (ofCanon b)) (fun _ => fb.arithRef op rm x y)
  | _, _ => fb.arithRef op rm x y

theorem opB_k (op : ArithOp) (rm : RoundingMode) (x y : Operand) :
    Fast.opB op rm x y = opBK prod op rm x y := by
  unfold Fast.opB opBK; split <;> simp only [twoW_k] <;> rfl

/-- `arithRef` runs in `opB`: an operand that is unsupported or marked, or
`twoW` declines. -/
def opBCls (op : ArithOp) (rm : RoundingMode) (x y : Operand) : Bool :=
  match x, y with
  | some (a, false), some (b, false) => twoCls op rm (Ext.ofBits (ofCanon a)) (Ext.ofBits (ofCanon b))
  | _, _ => true

def opBRndCls (op : ArithOp) (rm : RoundingMode) (x y : Operand) : Bool :=
  match x, y with
  | some (a, false), some (b, false) => twoRndCls op rm (Ext.ofBits (ofCanon a)) (Ext.ofBits (ofCanon b))
  | _, _ => false

theorem opBK_ref (fb : FB) (g : ArithOp → RoundingMode → Operand → Operand → Ext × Status)
    (op : ArithOp) (rm : RoundingMode) (x y : Operand) (h : opBCls op rm x y = false) :
    opBK { fb with arithRef := g } op rm x y = opBK fb op rm x y := by
  rcases x with _ | ⟨a, _ | _⟩ <;> rcases y with _ | ⟨b, _ | _⟩ <;>
    simp only [opBCls, Bool.true_eq_false] at h
  simp only [opBK]
  rw [twoWk_other fb op rm _ _ _ { fb with arithRef := g } rfl]
  exact twoWk_slow fb op rm _ _ _ _ h

theorem opBK_rnd (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status)
    (op : ArithOp) (rm : RoundingMode) (x y : Operand) (h : opBRndCls op rm x y = false) :
    opBK { fb with rndSlow := g } op rm x y = opBK fb op rm x y := by
  unfold opBRndCls at h
  unfold opBK
  split
  · simp only at h; exact twoWk_rnd fb g op rm _ _ _ h
  · rfl

/-! ## Square root: `oneW`, `fsqrt`, `sqrtOp` -/

/-- `oneW` runs its slow path: the register is not a normal or
pseudo-denormal (`markW`), or the kernel declines. -/
def oneCls (rm : RoundingMode) (x : Ext) : Bool :=
  match markW x with
  | some (false, e, m, _) => (sqrtW rm e m).isNone
  | some (true, _, _, _) => false
  | none => true

theorem oneW_slow (rm : RoundingMode) (x : Ext) (slow slow' : Unit → Ext × Status)
    (h : oneCls rm x = false) : oneW rm x slow = oneW rm x slow' := by
  unfold oneCls at h
  unfold oneW
  rcases hm : markW x with _ | ⟨_ | _, e, m, d⟩ <;> rw [hm] at h <;> simp only at h ⊢
  · cases h
  · cases hs : sqrtW rm e m
    · rw [hs] at h; cases h
    · rfl

theorem oneW_in (rm : RoundingMode) (x : Ext) (slow : Unit → Ext × Status)
    (h : oneCls rm x = true) : oneW rm x slow = slow () := by
  unfold oneCls at h
  unfold oneW
  rcases hm : markW x with _ | ⟨_ | _, e, m, d⟩ <;> rw [hm] at h <;> simp only at h ⊢
  · cases hs : sqrtW rm e m
    · rfl
    · rw [hs] at h; cases h
  · cases h

def sqrtSlowK (fb : FB) (rm : RoundingMode) (x : Ext) : Ext × Status :=
  if unsW x then unsR else fb.sqrtRef rm (reg x.toBits)

def fsqrtK (fb : FB) (rm : RoundingMode) (x : Ext) : Ext × Status :=
  oneW rm x (fun _ => sqrtSlowK fb rm x)

theorem fsqrt_k (rm : RoundingMode) (x : Ext) : Fast.fsqrt rm x = fsqrtK prod rm x := rfl

/-- `sqrtRef` runs in `fsqrt`: `oneW` declines on a supported register. -/
def fsqrtCls (rm : RoundingMode) (x : Ext) : Bool := oneCls rm x && !unsW x

theorem fsqrtK_ref (fb : FB) (g : RoundingMode → Operand → Ext × Status) (rm : RoundingMode)
    (x : Ext) (h : fsqrtCls rm x = false) : fsqrtK { fb with sqrtRef := g } rm x = fsqrtK fb rm x := by
  unfold fsqrtK fsqrtCls at *
  cases ho : oneCls rm x
  · exact oneW_slow rm x _ _ ho
  · rw [oneW_in rm x _ ho, oneW_in rm x _ ho]
    rw [ho, Bool.true_and, Bool.not_eq_false'] at h
    unfold sqrtSlowK; simp only [h, ite_true]

def sqrtOpK (fb : FB) (rm : RoundingMode) (x : Operand) : Ext × Status :=
  match x with
  | some (a, false) => oneW rm (Ext.ofBits (ofCanon a)) (fun _ => fb.sqrtRef rm x)
  | _ => fb.sqrtRef rm x

theorem sqrtOp_k (rm : RoundingMode) (x : Operand) : Fast.sqrtOp rm x = sqrtOpK prod rm x := rfl

/-- `sqrtRef` runs in `sqrtOp` (an operand): it is unsupported or marked, or
`oneW` declines. -/
def sqrtOpCls (rm : RoundingMode) (x : Operand) : Bool :=
  match x with
  | some (a, false) => oneCls rm (Ext.ofBits (ofCanon a))
  | _ => true

theorem sqrtOpK_ref (fb : FB) (g : RoundingMode → Operand → Ext × Status) (rm : RoundingMode)
    (x : Operand) (h : sqrtOpCls rm x = false) : sqrtOpK { fb with sqrtRef := g } rm x = sqrtOpK fb rm x := by
  rcases x with _ | ⟨a, _ | _⟩ <;> simp only [sqrtOpCls, Bool.true_eq_false] at h
  simp only [sqrtOpK]
  exact oneW_slow rm _ _ _ h

/-! ## Fused multiply-add: `fma` -/

/-- The rounding input of `fmaW`. -/
def fmaIn (s1 : Bool) (e1 : Nat) (m1 : UInt64) (s2 : Bool) (e2 : Nat) (m2 : UInt64) (s3 : Bool)
    (e3 : Nat) (m3 : UInt64) : Option (Bool × U128 × Int) :=
  let u := decide (m1 < 0x8000000000000000) || decide (m2 < 0x8000000000000000) ||
    decide (m3 < 0x8000000000000000)
  if u then
    let n1 := normU m1
    let n2 := normU m2
    let n3 := normU m3
    fmaCore s1 ((e1 : Int) - n1.2) n1.1 s2 ((e2 : Int) - n2.2) n2.1 s3 ((e3 : Int) - n3.2) n3.1
  else fmaCore s1 e1 m1 s2 e2 m2 s3 e3 m3

theorem fmaW_k (rm : RoundingMode) (s1 : Bool) (e1 : Int) (m1 : UInt64) (s2 : Bool) (e2 : Int)
    (m2 : UInt64) (s3 : Bool) (e3 : Int) (m3 : UInt64) :
    fmaW rm s1 e1 m1 s2 e2 m2 s3 e3 m3 = roundIn prod rm (fmaCore s1 e1 m1 s2 e2 m2 s3 e3 m3) := by
  unfold fmaW
  rcases fmaCore s1 e1 m1 s2 e2 m2 s3 e3 m3 with _ | ⟨n, c, j⟩ <;> rfl

def fmaK (fb : FB) (rm : RoundingMode) (x y z : Ext) : Ext × Status :=
  match finW x, finW y, finW z with
  | some (s1, e1, m1, d1), some (s2, e2, m2, d2), some (s3, e3, m3, d3) =>
    let u := decide (m1 < 0x8000000000000000) || decide (m2 < 0x8000000000000000) ||
      decide (m3 < 0x8000000000000000)
    match roundIn fb rm (fmaIn s1 e1 m1 s2 e2 m2 s3 e3 m3) with
    | some r => markR (d1 || d2 || d3) (orDE u r)
    | none => fb.fmaSlow rm x y z
  | _, _, _ => fb.fmaSlow rm x y z

theorem fma_k (rm : RoundingMode) (x y z : Ext) : Fast.fma rm x y z = fmaK prod rm x y z := by
  unfold Fast.fma fmaK fmaIn
  rcases hx : finW x with _ | ⟨s1, e1, m1, d1⟩ <;> rcases hy : finW y with _ | ⟨s2, e2, m2, d2⟩ <;>
    rcases hz : finW z with _ | ⟨s3, e3, m3, d3⟩ <;> simp only <;> try rfl
  cases (decide (m1 < 0x8000000000000000) || decide (m2 < 0x8000000000000000) ||
    decide (m3 < 0x8000000000000000)) <;> simp only [fmaW_k, Bool.false_eq_true, ite_true, ite_false] <;> rfl

/-- `fmaSlow` runs: an operand outside `finW`, or the kernel declines. -/
def fmaCls (rm : RoundingMode) (x y z : Ext) : Bool :=
  match finW x, finW y, finW z with
  | some (s1, e1, m1, _), some (s2, e2, m2, _), some (s3, e3, m3, _) =>
    (roundIn prod rm (fmaIn s1 e1 m1 s2 e2 m2 s3 e3 m3)).isNone
  | _, _, _ => true

def fmaRndCls (rm : RoundingMode) (x y z : Ext) : Bool :=
  match finW x, finW y, finW z with
  | some (s1, e1, m1, _), some (s2, e2, m2, _), some (s3, e3, m3, _) =>
    inCls rm (fmaIn s1 e1 m1 s2 e2 m2 s3 e3 m3)
  | _, _, _ => false

theorem fmaK_slow (fb : FB) (g : RoundingMode → Ext → Ext → Ext → Ext × Status) (rm : RoundingMode)
    (x y z : Ext) (h : fmaCls rm x y z = false) : fmaK { fb with fmaSlow := g } rm x y z = fmaK fb rm x y z := by
  unfold fmaCls at h
  unfold fmaK
  rcases hx : finW x with _ | ⟨s1, e1, m1, d1⟩ <;> rcases hy : finW y with _ | ⟨s2, e2, m2, d2⟩ <;>
    rcases hz : finW z with _ | ⟨s3, e3, m3, d3⟩ <;> rw [hx, hy, hz] at h <;> simp only at h ⊢ <;>
    try cases h
  rw [roundIn_isNone prod fb] at h
  rcases hr : roundIn fb rm (fmaIn s1 e1 m1 s2 e2 m2 s3 e3 m3) with _ | r
  · rw [hr] at h; cases h
  · have : roundIn { fb with fmaSlow := g } rm (fmaIn s1 e1 m1 s2 e2 m2 s3 e3 m3) =
        roundIn fb rm (fmaIn s1 e1 m1 s2 e2 m2 s3 e3 m3) := by
      cases fb; rfl
    rw [this, hr]

theorem fmaK_rnd (fb : FB) (g : RoundingMode → Bool → U128 → Int → Ext × Status) (rm : RoundingMode)
    (x y z : Ext) (h : fmaRndCls rm x y z = false) :
    fmaK { fb with rndSlow := g } rm x y z = fmaK fb rm x y z := by
  unfold fmaRndCls at h
  unfold fmaK
  rcases hx : finW x with _ | ⟨s1, e1, m1, d1⟩ <;> rcases hy : finW y with _ | ⟨s2, e2, m2, d2⟩ <;>
    rcases hz : finW z with _ | ⟨s3, e3, m3, d3⟩ <;> rw [hx, hy, hz] at h <;> simp only at h ⊢
  rw [roundIn_pin fb g rm _ h]

/-! ## Comparisons: `cmpRegW`, `compare`, `fcomM32`, `fcomM64` -/

/-- `cmpRegW` runs its slow path: a register that is not normal. -/
def cmpCls (x y : Ext) : Bool := (normW x).isNone || (normW y).isNone

theorem cmpRegW_slow (x y : Ext) (slow slow' : Unit → Spec.Cmp × Flags) (h : cmpCls x y = false) :
    cmpRegW x y slow = cmpRegW x y slow' := by
  unfold cmpCls at h
  unfold cmpRegW
  rcases hx : normW x with _ | ⟨s1, e1, m1⟩ <;> rcases hy : normW y with _ | ⟨s2, e2, m2⟩ <;>
    rw [hx, hy] at h <;> simp at h ⊢

theorem cmpRegW_in (x y : Ext) (slow : Unit → Spec.Cmp × Flags) (h : cmpCls x y = true) :
    cmpRegW x y slow = slow () := by
  unfold cmpCls at h
  unfold cmpRegW
  rcases hx : normW x with _ | ⟨s1, e1, m1⟩ <;> rcases hy : normW y with _ | ⟨s2, e2, m2⟩ <;>
    rw [hx, hy] at h <;> simp at h ⊢

/-- `fcom`, `fucom`, `fcomi`, `fucomi`. -/
def fcomK (fb : FB) (signaling : Bool) (out : Spec.Cmp × Flags → CmpOutcome) (st0 sti : Ext) :
    CmpOutcome :=
  out (cmpRegW st0 sti (fun _ => fb.compare signaling (reg st0.toBits) (reg sti.toBits)))

theorem fcom_k (st0 sti : Ext) : Fast.fcom st0 sti = fcomK prod true (cmpOutcome cmpCodes) st0 sti := rfl
theorem fucom_k (st0 sti : Ext) : Fast.fucom st0 sti = fcomK prod false (cmpOutcome cmpCodes) st0 sti := rfl
theorem fcomi_k (st0 sti : Ext) : Fast.fcomi st0 sti = fcomK prod true (cmpOutcomeI cmpCodes) st0 sti := rfl
theorem fucomi_k (st0 sti : Ext) : Fast.fucomi st0 sti = fcomK prod false (cmpOutcomeI cmpCodes) st0 sti := rfl

theorem fcomK_cmp (fb : FB) (g : Bool → Operand → Operand → Spec.Cmp × Flags) (signaling : Bool)
    (out : Spec.Cmp × Flags → CmpOutcome) (st0 sti : Ext) (h : cmpCls st0 sti = false) :
    fcomK { fb with compare := g } signaling out st0 sti = fcomK fb signaling out st0 sti := by
  unfold fcomK; rw [cmpRegW_slow st0 sti _ _ h]

def compareK (fb : FB) (signaling : Bool) (x y : Operand) : Spec.Cmp × Flags :=
  match x, y with
  | some (a, false), some (b, false) =>
    cmpRegW (Ext.ofBits (ofCanon a)) (Ext.ofBits (ofCanon b)) (fun _ => fb.compare signaling x y)
  | _, _ => fb.compare signaling x y

theorem compare_k (signaling : Bool) (x y : Operand) :
    Fast.compare signaling x y = compareK prod signaling x y := rfl

def compareCls (x y : Operand) : Bool :=
  match x, y with
  | some (a, false), some (b, false) => cmpCls (Ext.ofBits (ofCanon a)) (Ext.ofBits (ofCanon b))
  | _, _ => true

theorem compareK_cmp (fb : FB) (g : Bool → Operand → Operand → Spec.Cmp × Flags) (signaling : Bool)
    (x y : Operand) (h : compareCls x y = false) :
    compareK { fb with compare := g } signaling x y = compareK fb signaling x y := by
  rcases x with _ | ⟨a, _ | _⟩ <;> rcases y with _ | ⟨b, _ | _⟩ <;>
    simp only [compareCls, Bool.true_eq_false] at h
  simp only [compareK]
  exact cmpRegW_slow _ _ _ _ h

def fcomM32K (fb : FB) (st0 : Ext) (m : F32) : CmpOutcome :=
  let be := bexp32W m
  if be != 0 && be != 255 then
    cmpOutcome cmpCodes (cmpRegW st0 (Fast.fld32 m).1 (fun _ => fb.compare true (reg st0.toBits) (fb.mem32 m.toBits)))
  else fb.fcomM32 st0.toBits m.toBits

def fcomM64K (fb : FB) (st0 : Ext) (m : F64) : CmpOutcome :=
  let be := bexp64W m
  if be != 0 && be != 2047 then
    cmpOutcome cmpCodes (cmpRegW st0 (Fast.fld64 m).1 (fun _ => fb.compare true (reg st0.toBits) (fb.mem64 m.toBits)))
  else fb.fcomM64 st0.toBits m.toBits

theorem fcomM32_k (st0 : Ext) (m : F32) : Fast.fcomM32 st0 m = fcomM32K prod st0 m := rfl
theorem fcomM64_k (st0 : Ext) (m : F64) : Fast.fcomM64 st0 m = fcomM64K prod st0 m := rfl

/-- `X87.fcomM32` runs: the memory operand is a zero, subnormal, infinity
or NaN. -/
def fcomM32Cls (m : F32) : Bool := !(bexp32W m != 0 && bexp32W m != 255)
def fcomM64Cls (m : F64) : Bool := !(bexp64W m != 0 && bexp64W m != 2047)
/-- `X87.compare` and the memory operand run in `fcomM32`: a normal memory
operand against a register that is not normal. -/
def fcomM32CmpCls (st0 : Ext) (m : F32) : Bool :=
  !fcomM32Cls m && cmpCls st0 (Fast.fld32 m).1
def fcomM64CmpCls (st0 : Ext) (m : F64) : Bool :=
  !fcomM64Cls m && cmpCls st0 (Fast.fld64 m).1

theorem fcomM32K_fcom (fb : FB) (g : F80 → BitVec 32 → CmpOutcome) (st0 : Ext) (m : F32)
    (h : fcomM32Cls m = false) : fcomM32K { fb with fcomM32 := g } st0 m = fcomM32K fb st0 m := by
  unfold fcomM32Cls at h
  unfold fcomM32K; simp only
  rw [ite_eq_left (by simpa using h), ite_eq_left (by simpa using h)]

theorem fcomM64K_fcom (fb : FB) (g : F80 → BitVec 64 → CmpOutcome) (st0 : Ext) (m : F64)
    (h : fcomM64Cls m = false) : fcomM64K { fb with fcomM64 := g } st0 m = fcomM64K fb st0 m := by
  unfold fcomM64Cls at h
  unfold fcomM64K; simp only
  rw [ite_eq_left (by simpa using h), ite_eq_left (by simpa using h)]

theorem fcomM32K_cmp (fb : FB) (g : Bool → Operand → Operand → Spec.Cmp × Flags)
    (g' : BitVec 32 → Operand) (st0 : Ext) (m : F32) (h : fcomM32CmpCls st0 m = false) :
    fcomM32K { fb with compare := g, mem32 := g' } st0 m = fcomM32K fb st0 m := by
  unfold fcomM32CmpCls at h
  unfold fcomM32K; simp only
  split
  · rename_i hg
    have : fcomM32Cls m = false := by unfold fcomM32Cls; simpa using hg
    rw [this, Bool.not_false, Bool.true_and] at h
    rw [cmpRegW_slow _ _ _ _ h]
  · rfl

theorem fcomM64K_cmp (fb : FB) (g : Bool → Operand → Operand → Spec.Cmp × Flags)
    (g' : BitVec 64 → Operand) (st0 : Ext) (m : F64) (h : fcomM64CmpCls st0 m = false) :
    fcomM64K { fb with compare := g, mem64 := g' } st0 m = fcomM64K fb st0 m := by
  unfold fcomM64CmpCls at h
  unfold fcomM64K; simp only
  split
  · rename_i hg
    have : fcomM64Cls m = false := by unfold fcomM64Cls; simpa using hg
    rw [this, Bool.not_false, Bool.true_and] at h
    rw [cmpRegW_slow _ _ _ _ h]
  · rfl

/-! ## Stores to integers: `fist` -/

/-- `Fast.fist` spelled out: the supported widths run the indefinite or
`fistFin`, so a reference call added there breaks `fist_k`. -/
def fistK (fb : FB) (rm : RoundingMode) (w : Nat) (x : Ext) : BitVec w × Status :=
  if 1 ≤ w ∧ w ≤ 64 then
    let hi := x.se
    let lo := x.sig
    let be := beU hi
    if (be != 0 && !jU lo) || be == 0x7FFF then
      (intIndefinite w, { flags := { invalid := true } })
    else fistFin rm w (sgnU hi) lo (((max be.toNat 1 : Nat) : Int) - 16446)
  else fb.fist rm w x.toBits

theorem fist_k (rm : RoundingMode) (w : Nat) (x : Ext) : Fast.fist rm w x = fistK prod rm w x :=
  rfl

/-- `Ref.fist` runs: a width outside `[1, 64]`. -/
def fistCls (w : Nat) : Bool := !decide (1 ≤ w ∧ w ≤ 64)

theorem fistK_ref (fb : FB) (g : RoundingMode → (w : Nat) → F80 → BitVec w × Status)
    (rm : RoundingMode) (w : Nat) (x : Ext) (h : fistCls w = false) :
    fistK { fb with fist := g } rm w x = fistK fb rm w x := by
  have hw : 1 ≤ w ∧ w ≤ 64 := by unfold fistCls at h; simpa using h
  unfold fistK
  split
  · rfl
  · exact absurd hw ‹_›

end HardwareFloatTest.X87Paths
