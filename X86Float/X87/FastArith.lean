/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.FastSqrt
public import X86Float.X87.FastConv
public import X86Float.X87.FastInt

open IEEEFloat

@[expose] public section

/-!
# Fast x87 arithmetic: the operand forms

The kernels (`addW`, `mulW`, `divW`, `sqrtW`) take the fields of normal
operands.  Here they are wired to the operations of `X86Float/X87/Arith.lean`:
a register whose biased exponent is in `[1, 32766]` with the integer bit
set is read from its two words (`normW`); a binary32 or binary64 memory
operand of a normal value, and an integer operand, are read through the
fast loads (`Fast.fld32`, `Fast.fld64`, `Fast.fild`).  Any other operand,
and a kernel that declines, take the specification.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-! ## Normal registers -/

theorem dropJ_ofCanon (b : Bits fmt) : (ofCanon b).dropJ = b := XBits.ofCanon_dropJ b

/-- The sign, biased exponent and significand of a normal register. -/
@[inline] def normW (x : F80) : Option (Bool × Nat × UInt64) :=
  let hi := hiOf x
  let lo := loOf x
  let be := beU hi
  if be != 0 && be != 0x7FFF && jU lo then some (sgnU hi, be.toNat, lo) else none

theorem normW_spec (x : F80) {s : Bool} {e : Nat} {m : UInt64} (h : normW x = some (s, e, m)) :
    reg x = some (x.dropJ, false) ∧ NormOp x.dropJ s e m := by
  unfold normW at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨h0, h7⟩, hj⟩ := hc
    have hb := beU_toNat x
    have h0' : x.dropJ.bexp ≠ 0 := by
      intro h'; apply h0; apply UInt16.toNat_inj.1; rw [hb, h']; rfl
    have h7' : x.dropJ.bexp ≠ 32767 := by
      intro h'; apply h7; apply UInt16.toNat_inj.1; rw [hb, h']; rfl
    have hj' : x.jbit = true := by rw [← jU_eq]; exact hj
    have hlt : x.dropJ.bexp < 2 ^ 15 := by rw [bexp_dropJ]; exact Nat.mod_lt _ (by decide)
    have hlo := loOf_eq x
    rw [hj'] at hlo
    simp only [ite_true] at hlo
    refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩
    · unfold reg
      have hu : ¬ unsupported x := fun h' => by
        unfold unsupported at h'; rw [hj'] at h'; exact Bool.noConfusion h'.2
      rw [operand_some x hu]
      unfold opBits
      simp [h0']
    · rw [decode_dropJ, ite_eq_right h7', sgnU_eq, hb, hlo, Nat.add_sub_cancel_left]
    · rw [hb]; lia
    · rw [hb]; lia
    · lia
  · simp at h

/-! ## The two-operand kernels -/

/-- The kernel of an arithmetic instruction on normal operands. -/
@[inline] def opW (op : ArithOp) (rm : RoundingMode) (s1 : Bool) (e1 : Nat) (m1 : UInt64)
    (s2 : Bool) (e2 : Nat) (m2 : UInt64) : Option (F80 × Status) :=
  match op with
  | .add => addW rm s1 e1 m1 s2 e2 m2
  | .sub => addW rm s1 e1 m1 (!s2) e2 m2
  | .subr => addW rm s2 e2 m2 (!s1) e1 m1
  | .mul => mulW rm s1 e1 m1 s2 e2 m2
  | .div => divW rm s1 e1 m1 s2 e2 m2
  | .divr => divW rm s2 e2 m2 s1 e1 m1

section
variable {a b : Bits fmt} {s1 s2 : Bool} {e1 e2 : Nat} {m1 m2 : UInt64}

theorem opW_spec (op : ArithOp) (rm : RoundingMode) (ha : NormOp a s1 e1 m1)
    (hb : NormOp b s2 e2 m2) (r : F80 × Status) (h : opW op rm s1 e1 m1 s2 e2 m2 = some r) :
    r = X87.arith op rm (some (a, false)) (some (b, false)) := by
  cases op <;> simp only [opW] at h <;> simp only [X87.arith, X87.add, X87.sub, X87.mul, X87.div]
  · exact addW_spec rm ha hb r h
  · exact subW_spec rm ha hb r h
  · exact subW_spec rm hb ha r h
  · exact mulW_spec rm ha hb r h
  · exact divW_spec rm ha hb r h
  · exact divW_spec rm hb ha r h

end

/-- The fast path on two registers' words, else `slow`. -/
@[inline] def twoW (op : ArithOp) (rm : RoundingMode) (x y : F80) (slow : Unit → F80 × Status) :
    F80 × Status :=
  match normW x, normW y with
  | some (s1, e1, m1), some (s2, e2, m2) =>
    match opW op rm s1 e1 m1 s2 e2 m2 with
    | some r => r
    | none => slow ()
  | _, _ => slow ()

theorem twoW_eq (op : ArithOp) (rm : RoundingMode) (x y : F80) (slow : Unit → F80 × Status)
    (h : normW x ≠ none → normW y ≠ none →
      slow () = X87.arith op rm (some (x.dropJ, false)) (some (y.dropJ, false))) :
    twoW op rm x y slow = slow () := by
  unfold twoW
  split
  · rename_i s1 e1 m1 s2 e2 m2 hx hy
    split
    · rename_i r hr
      rw [h (by simp [hx]) (by simp [hy])]
      exact opW_spec op rm (normW_spec x hx).2 (normW_spec y hy).2 r hr
    · rfl
  · rfl

/-- The square root of a positive normal register, else `slow`. -/
@[inline] def oneW (rm : RoundingMode) (x : F80) (slow : Unit → F80 × Status) : F80 × Status :=
  match normW x with
  | some (false, e, m) =>
    match sqrtW rm e m with
    | some r => r
    | none => slow ()
  | _ => slow ()

theorem oneW_eq (rm : RoundingMode) (x : F80) (slow : Unit → F80 × Status)
    (h : normW x ≠ none → slow () = X87.sqrt rm (some (x.dropJ, false))) :
    oneW rm x slow = slow () := by
  unfold oneW
  split
  · rename_i e m hx
    split
    · rename_i r hr
      rw [h (by simp [hx])]
      exact sqrtW_spec rm (normW_spec x hx).2 r hr
    · rfl
  · rfl

/-! ## The operations on operands -/

/-- An arithmetic instruction on operands: the kernels on two unmarked
normal operands. -/
@[inline] def opB (op : ArithOp) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  match x, y with
  | some (a, false), some (b, false) =>
    twoW op rm (ofCanon a) (ofCanon b) (fun _ => X87.arith op rm x y)
  | _, _ => X87.arith op rm x y

theorem opB_eq (op : ArithOp) (rm : RoundingMode) (x y : Operand) :
    opB op rm x y = X87.arith op rm x y := by
  unfold opB
  split
  · exact twoW_eq _ _ _ _ _ (fun _ _ => by simp only [dropJ_ofCanon])
  · rfl

def add (rm : RoundingMode) (x y : Operand) : F80 × Status := opB .add rm x y
def sub (rm : RoundingMode) (x y : Operand) : F80 × Status := opB .sub rm x y
def mul (rm : RoundingMode) (x y : Operand) : F80 × Status := opB .mul rm x y
def div (rm : RoundingMode) (x y : Operand) : F80 × Status := opB .div rm x y
def arith (op : ArithOp) (rm : RoundingMode) (x y : Operand) : F80 × Status := opB op rm x y

theorem add_eq (rm : RoundingMode) (x y : Operand) : add rm x y = X87.add rm x y := opB_eq _ _ _ _
theorem sub_eq (rm : RoundingMode) (x y : Operand) : sub rm x y = X87.sub rm x y := opB_eq _ _ _ _
theorem mul_eq (rm : RoundingMode) (x y : Operand) : mul rm x y = X87.mul rm x y := opB_eq _ _ _ _
theorem div_eq (rm : RoundingMode) (x y : Operand) : div rm x y = X87.div rm x y := opB_eq _ _ _ _
theorem arith_eq (op : ArithOp) (rm : RoundingMode) (x y : Operand) :
    arith op rm x y = X87.arith op rm x y := opB_eq _ _ _ _

/-- `x87` square root of an operand. -/
def sqrt (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match x with
  | some (a, false) => oneW rm (ofCanon a) (fun _ => X87.sqrt rm x)
  | _ => X87.sqrt rm x

theorem sqrt_eq (rm : RoundingMode) (x : Operand) : sqrt rm x = X87.sqrt rm x := by
  unfold sqrt
  split
  · exact oneW_eq _ _ _ (fun _ => by simp only [dropJ_ofCanon])
  · rfl

/-! ## The encoded forms -/

def arithReg (op : ArithOp) (rm : RoundingMode) (dst src : F80) : F80 × Status :=
  twoW op rm dst src (fun _ => X87.arithReg op rm dst src)

theorem arithReg_eq (op : ArithOp) (rm : RoundingMode) (dst src : F80) :
    arithReg op rm dst src = X87.arithReg op rm dst src := by
  unfold arithReg
  refine twoW_eq _ _ _ _ _ (fun hx hy => ?_)
  obtain ⟨⟨s1, e1, m1⟩, h1⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨⟨s2, e2, m2⟩, h2⟩ := Option.ne_none_iff_exists'.1 hy
  show X87.arith op rm (reg dst) (reg src) = _
  rw [(normW_spec dst h1).1, (normW_spec src h2).1]

def fsqrt (rm : RoundingMode) (x : F80) : F80 × Status := oneW rm x (fun _ => X87.fsqrt rm x)

theorem fsqrt_eq (rm : RoundingMode) (x : F80) : fsqrt rm x = X87.fsqrt rm x := by
  unfold fsqrt
  refine oneW_eq _ _ _ (fun hx => ?_)
  obtain ⟨⟨s1, e1, m1⟩, h1⟩ := Option.ne_none_iff_exists'.1 hx
  show X87.sqrt rm (reg x) = _
  rw [(normW_spec x h1).1]

/-! ### Memory operands -/

theorem widen_normal (src : Format) (a : Bits src) (h0 : a.bexp ≠ 0) (h1 : a.bexp ≠ src.maxBExp) :
    widenMem src a = ((Spec.convert x87Policy .nearestEven src fmt a).1, false) := by
  have hd := decode_finite h1
  unfold widenMem
  rw [isNaN_of_finite hd, isSubnormal_of_finite hd]
  simp [h0]

theorem mem32_normal (m : BitVec 32) (h0 : Bits.bexp (f := Format.binary32) m ≠ 0)
    (h1 : Bits.bexp (f := Format.binary32) m ≠ 255) :
    mem32 m = some ((Fast.fld32 m).1.dropJ, false) := by
  unfold mem32
  rw [widen_normal _ _ h0 h1, Fast.fld32_eq, Ref.fld32_eq]
  simp only [X87.fld32, fldFrom, dropJ_ofCanon]

theorem mem64_normal (m : BitVec 64) (h0 : Bits.bexp (f := Format.binary64) m ≠ 0)
    (h1 : Bits.bexp (f := Format.binary64) m ≠ 2047) :
    mem64 m = some ((Fast.fld64 m).1.dropJ, false) := by
  unfold mem64
  rw [widen_normal _ _ h0 h1, Fast.fld64_eq, Ref.fld64_eq]
  simp only [X87.fld64, fldFrom, dropJ_ofCanon]

theorem memInt_eq (w : Nat) (n : BitVec w) : memInt w n = some ((Fast.fild w n).1.dropJ, false) := by
  unfold memInt
  rw [Fast.fild_eq, Ref.fild_eq]
  simp only [X87.fild, X87.ofInt, dropJ_ofCanon]

/-- The biased exponent of a binary64 memory operand, as word operations. -/
@[inline] def bexp64W (m : BitVec 64) : UInt64 := (u64Of m.toNat >>> 52) &&& 0x7FF
/-- The biased exponent of a binary32 memory operand, as word operations. -/
@[inline] def bexp32W (m : BitVec 32) : UInt64 := (u64Of m.toNat >>> 23) &&& 0xFF

theorem bexp64W_toNat (m : BitVec 64) : (bexp64W m).toNat = Bits.bexp (f := Format.binary64) m := by
  unfold bexp64W Bits.bexp
  have hm := m.isLt
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, u64Of_toNat, Nat.mod_eq_of_lt hm,
    show (0x7FF : UInt64).toNat = 2 ^ 11 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (52 : UInt64).toNat % 64 = 52 by rfl, Nat.shiftRight_eq_div_pow]
  rfl

theorem bexp32W_toNat (m : BitVec 32) : (bexp32W m).toNat = Bits.bexp (f := Format.binary32) m := by
  unfold bexp32W Bits.bexp
  have hm : m.toNat < 2 ^ 64 := Nat.lt_trans m.isLt (by decide)
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, u64Of_toNat, Nat.mod_eq_of_lt hm,
    show (0xFF : UInt64).toNat = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (23 : UInt64).toNat % 64 = 23 by rfl, Nat.shiftRight_eq_div_pow]
  rfl

theorem bexp64W_ne (m : BitVec 64) (h : (bexp64W m != 0 && bexp64W m != 2047) = true) :
    Bits.bexp (f := Format.binary64) m ≠ 0 ∧ Bits.bexp (f := Format.binary64) m ≠ 2047 := by
  rw [← bexp64W_toNat]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  constructor <;> intro e
  · exact h.1 (UInt64.toNat_inj.1 e)
  · exact h.2 (UInt64.toNat_inj.1 e)

theorem bexp32W_ne (m : BitVec 32) (h : (bexp32W m != 0 && bexp32W m != 255) = true) :
    Bits.bexp (f := Format.binary32) m ≠ 0 ∧ Bits.bexp (f := Format.binary32) m ≠ 255 := by
  rw [← bexp32W_toNat]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  constructor <;> intro e
  · exact h.1 (UInt64.toNat_inj.1 e)
  · exact h.2 (UInt64.toNat_inj.1 e)

def arithM32 (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) : F80 × Status :=
  let be := bexp32W m
  if be != 0 && be != 255 then
    twoW op rm st0 (Fast.fld32 m).1 (fun _ => X87.arithM32 op rm st0 m)
  else X87.arithM32 op rm st0 m

theorem arithM32_eq (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) :
    arithM32 op rm st0 m = X87.arithM32 op rm st0 m := by
  unfold arithM32
  simp only
  split
  · rename_i hc
    replace hc := bexp32W_ne m hc
    refine twoW_eq _ _ _ _ _ (fun hx _ => ?_)
    obtain ⟨⟨s1, e1, m1⟩, h1⟩ := Option.ne_none_iff_exists'.1 hx
    show X87.arith op rm (reg st0) (mem32 m) = _
    rw [(normW_spec st0 h1).1, mem32_normal m hc.1 hc.2]
  · rfl

def arithM64 (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) : F80 × Status :=
  let be := bexp64W m
  if be != 0 && be != 2047 then
    twoW op rm st0 (Fast.fld64 m).1 (fun _ => X87.arithM64 op rm st0 m)
  else X87.arithM64 op rm st0 m

theorem arithM64_eq (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) :
    arithM64 op rm st0 m = X87.arithM64 op rm st0 m := by
  unfold arithM64
  simp only
  split
  · rename_i hc
    replace hc := bexp64W_ne m hc
    refine twoW_eq _ _ _ _ _ (fun hx _ => ?_)
    obtain ⟨⟨s1, e1, m1⟩, h1⟩ := Option.ne_none_iff_exists'.1 hx
    show X87.arith op rm (reg st0) (mem64 m) = _
    rw [(normW_spec st0 h1).1, mem64_normal m hc.1 hc.2]
  · rfl

def arithInt (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w) :
    F80 × Status :=
  twoW op rm st0 (Fast.fild w n).1 (fun _ => X87.arithInt op rm w st0 n)

theorem arithInt_eq (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w) :
    arithInt op rm w st0 n = X87.arithInt op rm w st0 n := by
  unfold arithInt
  refine twoW_eq _ _ _ _ _ (fun hx _ => ?_)
  obtain ⟨⟨s1, e1, m1⟩, h1⟩ := Option.ne_none_iff_exists'.1 hx
  show X87.arith op rm (reg st0) (memInt w n) = _
  rw [(normW_spec st0 h1).1, memInt_eq]

end Fast
end X87
end X86Float
