/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.FastSqrt
public import X86Float.X87.FastConv
public import X86Float.X87.FastOfInt
public import X86Float.X87.FastInt
import IEEEFloat.Theory.Explicit

open IEEEFloat

@[expose] public section

/-!
# Fast x87 arithmetic: the operand forms

The kernels (`addW`, `mulW`, `divW`, `sqrtW`) take the fields of finite
nonzero operands.  Here they are wired to the operations of
`X86Float/X87/Arith.lean`: a normal, pseudo-denormal or denormal register
is read from its two words (`finW`, `markW`); a binary32 or binary64 memory
operand of a normal value, and an integer operand, are read through the
fast loads (`Fast.fld32`, `Fast.fld64`, `Fast.fild`).  The square root of a
negative operand is the indefinite at once.  An unsupported register gives
the indefinite at once; any other operand (zeros, infinities, NaNs), and a
kernel that declines, take the integer reference operations (`Ref.add` and
so on, equal to the specification by `Ref.add_eq_spec` and the others), with
`C1` computed only for an inexact result.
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

/-- The sign, biased exponent and significand of a normal or pseudo-denormal
register (read as the normal of biased exponent 1), and whether it is
marked (a pseudo-denormal). -/
@[inline] def markW (x : F80) : Option (Bool × Nat × UInt64 × Bool) :=
  let hi := hiOf x
  let lo := loOf x
  let be := beU hi
  if jU lo then
    if be == 0 then some (sgnU hi, 1, lo, true)
    else if be != 0x7FFF then some (sgnU hi, be.toNat, lo, false) else none
  else none

theorem markW_spec (x : F80) {s : Bool} {e : Nat} {m : UInt64} {d : Bool}
    (h : markW x = some (s, e, m, d)) : ∃ b, reg x = some (b, d) ∧ NormOp b s e m := by
  unfold markW at h
  simp only at h
  split at h
  · rename_i hj
    have hj' : x.jbit = true := by rw [← jU_eq]; exact hj
    have hb := beU_toNat x
    have hlo := loOf_eq x
    rw [hj'] at hlo
    simp only [ite_true] at hlo
    have hu : ¬ unsupported x := fun h' => by
      unfold unsupported at h'; rw [hj'] at h'; exact Bool.noConfusion h'.2
    split at h
    · rename_i h0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have h0' : x.dropJ.bexp = 0 := by
        rw [← hb]; simp only [beq_iff_eq] at h0; rw [h0]; rfl
      refine ⟨Bits.ofFields x.dropJ.sign 1 x.dropJ.frac, ?_, ⟨?_, Nat.le_refl _, by decide, by lia⟩⟩
      · unfold reg
        rw [operand_some x hu]
        unfold opBits
        simp [h0', hj']
      · rw [decode_ofFields1 _ _ (frac_lt63 x), sgnU_eq, hlo, Nat.add_sub_cancel_left]
    · split at h
      · rename_i h0 h7
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have h : normW x = some (sgnU (hiOf x), (beU (hiOf x)).toNat, loOf x) := by
          unfold normW
          simp only [beq_iff_eq] at h0
          simp [h0, h7, hj]
        exact ⟨_, normW_spec x h⟩
      · simp at h
  · simp at h

/-- The sign, `max(bexp, 1)` and significand of a finite nonzero register
(a normal, a pseudo-denormal read as the normal of biased exponent 1, or a
denormal), and whether it is marked (a pseudo-denormal). -/
@[inline] def finW (x : F80) : Option (Bool × Nat × UInt64 × Bool) :=
  let hi := hiOf x
  let lo := loOf x
  let be := beU hi
  if jU lo then
    if be == 0 then some (sgnU hi, 1, lo, true)
    else if be != 0x7FFF then some (sgnU hi, be.toNat, lo, false) else none
  else if be == 0 && lo != 0 then some (sgnU hi, 1, lo, false)
  else none

theorem finW_spec (x : F80) {s : Bool} {e : Nat} {m : UInt64} {d : Bool}
    (h : finW x = some (s, e, m, d)) : ∃ b, reg x = some (b, d) ∧ FinOp b s e m := by
  have hm : markW x = some (s, e, m, d) → ∃ b, reg x = some (b, d) ∧ FinOp b s e m := fun h' => by
    obtain ⟨b, hb, hn⟩ := markW_spec x h'
    exact ⟨b, hb, hn.finOp⟩
  unfold finW at h
  simp only at h
  split at h
  · apply hm
    unfold markW; simp only; rw [ite_eq_left (by assumption)]; exact h
  · rename_i hj
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have hj' : x.jbit = false := by rw [← jU_eq]; simpa using hj
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      have hb : x.dropJ.bexp = 0 := by rw [← beU_toNat, hc.1]; rfl
      have hlo := loOf_eq x
      rw [hj'] at hlo
      simp only [Bool.false_eq_true, ite_false] at hlo
      have hu : ¬ unsupported x := fun h' => h'.1 hb
      refine ⟨x.dropJ, ?_, ⟨⟨0, x.dropJ.frac, ?_, rfl, ?_, frac_lt63 x⟩, by decide, ?_⟩⟩
      · unfold reg
        rw [operand_some x hu]
        unfold opBits
        simp [hb, hj']
      · rw [decode_dropJ, ite_eq_right (by rw [hb]; decide), hb, sgnU_eq]
      · simp only [ite_true]; rw [hlo, Nat.zero_add]
      · intro h0; apply hc.2; exact UInt64.toNat_inj.1 (by rw [h0]; rfl)
    · simp at h

/-- The denormal-operand mark on a result's flags (`markDE` for operands
that are not NaNs). -/
@[inline] def markF (fl : Flags) : Flags :=
  if !fl.invalid && !fl.divByZero then { fl with denormal := true } else fl

/-- Mark a result when an operand was marked. -/
@[inline] def markR (d : Bool) (r : F80 × Status) : F80 × Status :=
  if d then (r.1, { r.2 with flags := markF r.2.flags }) else r

theorem markDE_eq (d : Bool) (ops : List (Bits fmt)) (hn : ops.any Bits.isNaN = false) (fl : Flags) :
    markDE d ops fl = if d then markF fl else fl := by
  unfold markDE markF
  cases d <;> simp [hn]

theorem roundedUp_congr {g : Format} (q : Rat) (v : Value g) (fl fl' : Flags)
    (h : fl.precision = fl'.precision) : roundedUp q v fl = roundedUp q v fl' := by
  unfold roundedUp; rw [h]

theorem markF_precision (fl : Flags) : (markF fl).precision = fl.precision := by
  unfold markF; split <;> rfl

theorem arith2_mark (op : Bits fmt → Bits fmt → Bits fmt × Flags) (ex : Rat → Rat → Rat)
    (a b : Bits fmt) (da db : Bool) (ha : a.isNaN = false) (hb : b.isNaN = false) :
    arith2 op ex (some (a, da)) (some (b, db)) =
      markR (da || db) (arith2 op ex (some (a, false)) (some (b, false))) := by
  unfold arith2 markR
  have hn : [a, b].any Bits.isNaN = false := by simp [ha, hb]
  simp only [markDE_eq _ _ hn, Bool.or_false]
  cases da || db
  · rfl
  · simp only [ite_true]
    congr 2
    exact roundedUp_congr _ _ _ _ (markF_precision _)

theorem arith_mark (op : ArithOp) (rm : RoundingMode) (a b : Bits fmt) (da db : Bool)
    (ha : a.isNaN = false) (hb : b.isNaN = false) :
    X87.arith op rm (some (a, da)) (some (b, db)) =
      markR (da || db) (X87.arith op rm (some (a, false)) (some (b, false))) := by
  cases op
  · exact arith2_mark _ _ a b da db ha hb
  · exact arith2_mark _ _ a b da db ha hb
  · rw [Bool.or_comm]; exact arith2_mark _ _ b a db da hb ha
  · exact arith2_mark _ _ a b da db ha hb
  · exact arith2_mark _ _ a b da db ha hb
  · rw [Bool.or_comm]; exact arith2_mark _ _ b a db da hb ha

theorem sqrt_mark (rm : RoundingMode) (a : Bits fmt) (d : Bool) (ha : a.isNaN = false) :
    X87.sqrt rm (some (a, d)) = markR d (X87.sqrt rm (some (a, false))) := by
  unfold X87.sqrt markR
  have hn : [a].any Bits.isNaN = false := by simp [ha]
  simp only [markDE_eq _ _ hn]
  cases d
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, markF_precision]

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

theorem opW_spec (op : ArithOp) (rm : RoundingMode) (ha : FinOp a s1 e1 m1)
    (hb : FinOp b s2 e2 m2) (r : F80 × Status) (h : opW op rm s1 e1 m1 s2 e2 m2 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63)) r =
      X87.arith op rm (some (a, false)) (some (b, false)) := by
  cases op <;> simp only [opW] at h <;> simp only [X87.arith, X87.add, X87.sub, X87.mul, X87.div]
  · exact addW_spec rm ha hb r h
  · exact subW_spec rm ha hb r h
  · rw [Bool.or_comm]; exact subW_spec rm hb ha r h
  · exact mulW_spec rm ha hb r h
  · exact divW_spec rm ha hb r h
  · rw [Bool.or_comm]; exact divW_spec rm hb ha r h

end

/-- The fast path on two registers' words, else `slow`. -/
@[inline] def twoW (op : ArithOp) (rm : RoundingMode) (x y : F80) (slow : Unit → F80 × Status) :
    F80 × Status :=
  match finW x, finW y with
  | some (s1, e1, m1, d1), some (s2, e2, m2, d2) =>
    match opW op rm s1 e1 m1 s2 e2 m2 with
    | some r => markR (d1 || d2) (orDE (decide (m1 < 0x8000000000000000) || decide (m2 < 0x8000000000000000)) r)
    | none => slow ()
  | _, _ => slow ()

theorem twoW_eq (op : ArithOp) (rm : RoundingMode) (x y : F80) (slow : Unit → F80 × Status)
    (h : slow () = X87.arith op rm (reg x) (reg y)) :
    twoW op rm x y slow = slow () := by
  unfold twoW
  split
  · rename_i s1 e1 m1 d1 s2 e2 m2 d2 hx hy
    split
    · rename_i r hr
      rw [h]
      obtain ⟨a, ra, na⟩ := finW_spec x hx
      obtain ⟨b, rb, nb⟩ := finW_spec y hy
      rw [ra, rb, arith_mark op rm a b d1 d2 na.isNaN nb.isNaN, ← opW_spec op rm na nb r hr]
      simp only [UInt64.lt_iff_toNat_lt, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
    · rfl
  · rfl

/-- The square root of a negative normal or pseudo-denormal is the
indefinite with invalid. -/
theorem sqrt_neg (rm : RoundingMode) {a : Bits fmt} {e : Nat} {m : UInt64} (ha : NormOp a true e m) :
    X87.sqrt rm (some (a, false)) = unsupportedResult := by
  unfold X87.sqrt
  simp only [markDE_false]
  rw [← Ref.sqrt_eq_spec _ _ _ (fun _ h => propagate_none1 h)]
  unfold Ref.sqrt
  rw [unpack1_keep _ _ a (Or.inl rfl), propagate_none1' ha.isNaN]
  have hz := ha.isZero
  rw [ha.dec] at hz
  simp only [ha.dec, hz, Bool.false_eq_true, ite_false, Value.sign, ite_true]
  rfl

/-- The square root of a normal or pseudo-denormal register (the
indefinite for a negative one), else `slow`. -/
@[inline] def oneW (rm : RoundingMode) (x : F80) (slow : Unit → F80 × Status) : F80 × Status :=
  match markW x with
  | some (false, e, m, d) =>
    match sqrtW rm e m with
    | some r => markR d r
    | none => slow ()
  | some (true, _, _, d) => markR d unsupportedResult
  | _ => slow ()

theorem oneW_eq (rm : RoundingMode) (x : F80) (slow : Unit → F80 × Status)
    (h : slow () = X87.sqrt rm (reg x)) :
    oneW rm x slow = slow () := by
  unfold oneW
  split
  · rename_i e m d hx
    split
    · rename_i r hr
      rw [h]
      obtain ⟨a, ra, na⟩ := markW_spec x hx
      rw [ra, sqrt_mark rm a d na.isNaN, sqrtW_spec rm na r hr]
    · rfl
  · rename_i e m d hx
    rw [h]
    obtain ⟨a, ra, na⟩ := markW_spec x hx
    rw [ra, sqrt_mark rm a d na.isNaN, sqrt_neg rm na]
  · rfl

theorem reg_ofCanon (b : Bits fmt) : reg (ofCanon b) = some (b, false) := XBits.operand_ofCanon b

/-! ## The other operands

An unsupported register gives the indefinite at once; any other operand
pair (zeros, infinities, NaNs, and what the kernels decline) takes the
integer reference operation (`Ref.add` and so on) in place of the
specification.  `C1` is computed only for an inexact result, which these
operands give only through the reference rounding. -/

/-- Is the register unsupported (nonzero biased exponent, `J = 0`)? -/
@[inline] def unsW (x : F80) : Bool := beU (hiOf x) != 0 && !jU (loOf x)

theorem reg_unsW (x : F80) (h : unsW x = true) : reg x = none := by
  unfold unsW at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  apply operand_none
  refine ⟨fun h0 => h.1 ?_, ?_⟩
  · apply UInt16.toNat_inj.1; rw [beU_toNat, h0]; rfl
  · rw [← jU_eq]; exact h.2

/-- `arith2` computing `C1` (a comparison of rationals) only for an inexact
result. -/
@[inline] def arith2L (op : Bits fmt → Bits fmt → Bits fmt × Flags) (ex : Rat → Rat → Rat)
    (x y : Operand) : F80 × Status :=
  match x, y with
  | some (a, da), some (b, db) =>
    let r := op a b
    let fl := markDE (da || db) [a, b] r.2
    let c1 := if fl.precision then roundedUp (ex (decode a).rat (decode b).rat) (decode r.1) fl else false
    (ofCanon r.1, { flags := fl, c1 := c1 })
  | _, _ => unsupportedResult

theorem arith2L_eq (op : Bits fmt → Bits fmt → Bits fmt × Flags) (ex : Rat → Rat → Rat) (x y : Operand) :
    arith2L op ex x y = arith2 op ex x y := by
  unfold arith2L arith2
  rcases x with _ | ⟨a, da⟩ <;> rcases y with _ | ⟨b, db⟩
  · rfl
  · rfl
  · rfl
  · simp only
    congr 2
    split
    · rfl
    · rename_i h; unfold roundedUp; simp [h]

/-- An arithmetic instruction with the integer reference operations. -/
def arithRef (op : ArithOp) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  match op with
  | .add => arith2L (Ref.add x87Policy fmt rm) (· + ·) x y
  | .sub => arith2L (Ref.sub x87Policy fmt rm) (· - ·) x y
  | .subr => arith2L (Ref.sub x87Policy fmt rm) (· - ·) y x
  | .mul => arith2L (Ref.mul x87Policy fmt rm) (· * ·) x y
  | .div => arith2L (Ref.div x87Policy fmt rm) (· / ·) x y
  | .divr => arith2L (Ref.div x87Policy fmt rm) (· / ·) y x

theorem arithRef_eq (op : ArithOp) (rm : RoundingMode) (x y : Operand) :
    arithRef op rm x y = X87.arith op rm x y := by
  have ha : Ref.add x87Policy fmt rm = Spec.add x87Policy fmt rm := funext fun a => funext fun b => Ref.add_eq_spec _ _ _ a b
  have hs : Ref.sub x87Policy fmt rm = Spec.sub x87Policy fmt rm := funext fun a => funext fun b => Ref.sub_eq_spec _ _ _ a b
  have hm : Ref.mul x87Policy fmt rm = Spec.mul x87Policy fmt rm := funext fun a => funext fun b => Ref.mul_eq_spec _ _ _ a b
  have hd : Ref.div x87Policy fmt rm = Spec.div x87Policy fmt rm :=
    funext fun a => funext fun b => Ref.div_eq_spec _ _ _ (fun _ _ h => propagate_none2_b h) a b
  cases op <;> simp only [arithRef, arith2L_eq, X87.arith, X87.add, X87.sub, X87.mul, X87.div, ha, hs, hm, hd]

theorem arith2_none_right (op : Bits fmt → Bits fmt → Bits fmt × Flags) (ex : Rat → Rat → Rat)
    (x : Operand) : arith2 op ex x none = unsupportedResult := by
  cases x with
  | none => rfl
  | some p => obtain ⟨a, d⟩ := p; rfl

theorem arith_none (op : ArithOp) (rm : RoundingMode) (x y : Operand) (h : x = none ∨ y = none) :
    X87.arith op rm x y = unsupportedResult := by
  rcases h with h | h <;> subst h <;> cases op <;>
    simp only [X87.arith, X87.add, X87.sub, X87.mul, X87.div, arith2_none_right] <;> rfl

/-- The instruction on two registers outside the kernels. -/
@[noinline] def slowW (op : ArithOp) (rm : RoundingMode) (x y : F80) : F80 × Status :=
  if unsW x || unsW y then unsupportedResult else arithRef op rm (reg x) (reg y)

theorem slowW_eq (op : ArithOp) (rm : RoundingMode) (x y : F80) :
    slowW op rm x y = X87.arith op rm (reg x) (reg y) := by
  unfold slowW
  split
  · rename_i h
    rw [arith_none]
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl (reg_unsW x h)
    · exact Or.inr (reg_unsW y h)
  · exact arithRef_eq _ _ _ _

/-- The instruction on a register and a memory operand outside the kernels.
The memory operand is a closure, read only for a supported register. -/
@[noinline] def slowO (op : ArithOp) (rm : RoundingMode) (x : F80) (y : Unit → Operand) :
    F80 × Status :=
  if unsW x then unsupportedResult else arithRef op rm (reg x) (y ())

theorem slowO_eq (op : ArithOp) (rm : RoundingMode) (x : F80) (y : Unit → Operand) :
    slowO op rm x y = X87.arith op rm (reg x) (y ()) := by
  unfold slowO
  split
  · rename_i h
    rw [arith_none _ _ _ _ (Or.inl (reg_unsW x h))]
  · exact arithRef_eq _ _ _ _

/-! ## The operations on operands -/

/-- An arithmetic instruction on operands: the kernels on two unmarked
normal operands. -/
@[inline] def opB (op : ArithOp) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  match x, y with
  | some (a, false), some (b, false) =>
    twoW op rm (ofCanon a) (ofCanon b) (fun _ => arithRef op rm x y)
  | _, _ => arithRef op rm x y

theorem opB_eq (op : ArithOp) (rm : RoundingMode) (x y : Operand) :
    opB op rm x y = X87.arith op rm x y := by
  unfold opB
  split
  · rw [arithRef_eq]; exact twoW_eq _ _ _ _ _ (by rw [reg_ofCanon, reg_ofCanon])
  · exact arithRef_eq _ _ _ _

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

/-- `X87.sqrt` with the integer reference square root. -/
def sqrtRef (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match x with
  | some (a, d) =>
    let r := Ref.sqrt x87Policy fmt rm a
    let fl := markDE d [a] r.2
    let c1 := fl.precision && decide ((decode a).rat < (decode r.1).rat * (decode r.1).rat)
    (ofCanon r.1, { flags := fl, c1 := c1 })
  | none => unsupportedResult

theorem sqrtRef_eq (rm : RoundingMode) (x : Operand) : sqrtRef rm x = X87.sqrt rm x := by
  rcases x with _ | ⟨a, d⟩
  · rfl
  · unfold sqrtRef X87.sqrt
    simp only [Ref.sqrt_eq_spec _ _ _ (fun _ h => propagate_none1 h)]

/-- The square root of a register outside the kernel. -/
@[noinline] def sqrtSlow (rm : RoundingMode) (x : F80) : F80 × Status :=
  if unsW x then unsupportedResult else sqrtRef rm (reg x)

theorem sqrtSlow_eq (rm : RoundingMode) (x : F80) : sqrtSlow rm x = X87.sqrt rm (reg x) := by
  unfold sqrtSlow
  split
  · rename_i h; rw [reg_unsW x h]; rfl
  · exact sqrtRef_eq _ _

/-- `x87` square root of an operand. -/
def sqrt (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match x with
  | some (a, false) => oneW rm (ofCanon a) (fun _ => sqrtRef rm x)
  | _ => sqrtRef rm x

theorem sqrt_eq (rm : RoundingMode) (x : Operand) : sqrt rm x = X87.sqrt rm x := by
  unfold sqrt
  split
  · rw [sqrtRef_eq]; exact oneW_eq _ _ _ (by rw [reg_ofCanon])
  · exact sqrtRef_eq _ _

/-! ## The encoded forms -/

def arithReg (op : ArithOp) (rm : RoundingMode) (dst src : F80) : F80 × Status :=
  twoW op rm dst src (fun _ => slowW op rm dst src)

theorem arithReg_eq (op : ArithOp) (rm : RoundingMode) (dst src : F80) :
    arithReg op rm dst src = X87.arithReg op rm dst src := by
  unfold arithReg
  rw [twoW_eq _ _ _ _ _ (slowW_eq _ _ _ _), slowW_eq]; rfl

def fsqrt (rm : RoundingMode) (x : F80) : F80 × Status := oneW rm x (fun _ => sqrtSlow rm x)

theorem fsqrt_eq (rm : RoundingMode) (x : F80) : fsqrt rm x = X87.fsqrt rm x := by
  unfold fsqrt
  rw [oneW_eq _ _ _ (sqrtSlow_eq _ _), sqrtSlow_eq]; rfl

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

theorem reg_fld32 (m : BitVec 32) (h0 : Bits.bexp (f := Format.binary32) m ≠ 0)
    (h1 : Bits.bexp (f := Format.binary32) m ≠ 255) : reg (Fast.fld32 m).1 = mem32 m := by
  rw [mem32_normal m h0 h1, Fast.fld32_eq, Ref.fld32_eq]
  simp only [X87.fld32, fldFrom, dropJ_ofCanon]
  exact reg_ofCanon _

theorem reg_fld64 (m : BitVec 64) (h0 : Bits.bexp (f := Format.binary64) m ≠ 0)
    (h1 : Bits.bexp (f := Format.binary64) m ≠ 2047) : reg (Fast.fld64 m).1 = mem64 m := by
  rw [mem64_normal m h0 h1, Fast.fld64_eq, Ref.fld64_eq]
  simp only [X87.fld64, fldFrom, dropJ_ofCanon]
  exact reg_ofCanon _

theorem reg_fild (w : Nat) (n : BitVec w) : reg (Fast.fild w n).1 = memInt w n := by
  rw [memInt_eq, Fast.fild_eq, Ref.fild_eq]
  simp only [X87.fild, X87.ofInt, dropJ_ofCanon]
  exact reg_ofCanon _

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
    twoW op rm st0 (Fast.fld32 m).1 (fun _ => slowO op rm st0 (fun _ => mem32 m))
  else slowO op rm st0 (fun _ => mem32 m)

theorem arithM32_eq (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) :
    arithM32 op rm st0 m = X87.arithM32 op rm st0 m := by
  unfold arithM32
  simp only
  split
  · rename_i hc
    replace hc := bexp32W_ne m hc
    rw [twoW_eq _ _ _ _ _ (by rw [slowO_eq, reg_fld32 m hc.1 hc.2]), slowO_eq]; rfl
  · rw [slowO_eq]; rfl

def arithM64 (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) : F80 × Status :=
  let be := bexp64W m
  if be != 0 && be != 2047 then
    twoW op rm st0 (Fast.fld64 m).1 (fun _ => slowO op rm st0 (fun _ => mem64 m))
  else slowO op rm st0 (fun _ => mem64 m)

theorem arithM64_eq (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) :
    arithM64 op rm st0 m = X87.arithM64 op rm st0 m := by
  unfold arithM64
  simp only
  split
  · rename_i hc
    replace hc := bexp64W_ne m hc
    rw [twoW_eq _ _ _ _ _ (by rw [slowO_eq, reg_fld64 m hc.1 hc.2]), slowO_eq]; rfl
  · rw [slowO_eq]; rfl

def arithInt (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w) :
    F80 × Status :=
  twoW op rm st0 (Fast.fild w n).1 (fun _ => slowO op rm st0 (fun _ => memInt w n))

theorem arithInt_eq (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w) :
    arithInt op rm w st0 n = X87.arithInt op rm w st0 n := by
  unfold arithInt
  rw [twoW_eq _ _ _ _ _ (by rw [slowO_eq, reg_fild]), slowO_eq]; rfl

end Fast
end X87
end X86Float
