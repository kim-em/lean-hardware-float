/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.Sqrt
public import X86Float.X87.Fast.Conv
public import X86Float.X87.Fast.OfInt
public import X86Float.X87.Fast.Int
import IEEEFloat.Theory.Explicit

open IEEEFloat

@[expose] public section

/-!
# Fast x87 arithmetic: the operand forms

The kernels (`addW`, `mulW`, `divW`, `sqrtW`) take the fields of finite
nonzero operands.  Here they are wired to the operations of
`X86Float/X87/Spec/Arith.lean`: a normal, pseudo-denormal or denormal register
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
@[inline] def normW (x : Ext) : Option (Bool × Nat × UInt64) :=
  let hi := x.se
  let lo := x.sig
  let be := beU hi
  if be != 0 && be != 0x7FFF && jU lo then some (sgnU hi, be.toNat, lo) else none

theorem normW_spec (x : Ext) {s : Bool} {e : Nat} {m : UInt64} (h : normW x = some (s, e, m)) :
    reg x.toBits = some (x.toBits.dropJ, false) ∧ NormOp x.toBits.dropJ s e m := by
  unfold normW at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨h0, h7⟩, hj⟩ := hc
    have hb := beU_toNat x
    have h0' : x.toBits.dropJ.bexp ≠ 0 := by
      intro h'; apply h0; apply UInt16.toNat_inj.1; rw [hb, h']; rfl
    have h7' : x.toBits.dropJ.bexp ≠ 32767 := by
      intro h'; apply h7; apply UInt16.toNat_inj.1; rw [hb, h']; rfl
    have hj' : x.toBits.jbit = true := by rw [← jU_eq]; exact hj
    have hlt : x.toBits.dropJ.bexp < 2 ^ 15 := by rw [bexp_dropJ]; exact Nat.mod_lt _ (by decide)
    have hlo := sig_eq x
    rw [hj'] at hlo
    simp only [ite_true] at hlo
    refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩
    · unfold reg
      have hu : ¬ unsupported x.toBits := fun h' => by
        unfold unsupported at h'; rw [hj'] at h'; exact Bool.noConfusion h'.2
      rw [operand_some x.toBits hu]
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
@[inline] def markW (x : Ext) : Option (Bool × Nat × UInt64 × Bool) :=
  let hi := x.se
  let lo := x.sig
  let be := beU hi
  if jU lo then
    if be == 0 then some (sgnU hi, 1, lo, true)
    else if be != 0x7FFF then some (sgnU hi, be.toNat, lo, false) else none
  else none

theorem markW_spec (x : Ext) {s : Bool} {e : Nat} {m : UInt64} {d : Bool}
    (h : markW x = some (s, e, m, d)) : ∃ b, reg x.toBits = some (b, d) ∧ NormOp b s e m := by
  unfold markW at h
  simp only at h
  split at h
  · rename_i hj
    have hj' : x.toBits.jbit = true := by rw [← jU_eq]; exact hj
    have hb := beU_toNat x
    have hlo := sig_eq x
    rw [hj'] at hlo
    simp only [ite_true] at hlo
    have hu : ¬ unsupported x.toBits := fun h' => by
      unfold unsupported at h'; rw [hj'] at h'; exact Bool.noConfusion h'.2
    split at h
    · rename_i h0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have h0' : x.toBits.dropJ.bexp = 0 := by
        rw [← hb]; simp only [beq_iff_eq] at h0; rw [h0]; rfl
      refine ⟨Bits.ofFields x.toBits.dropJ.sign 1 x.toBits.dropJ.frac, ?_, ⟨?_, Nat.le_refl _, by decide, by lia⟩⟩
      · unfold reg
        rw [operand_some x.toBits hu]
        unfold opBits
        simp [h0', hj']
      · rw [decode_ofFields1 _ _ (frac_lt63 x.toBits), sgnU_eq, hlo, Nat.add_sub_cancel_left]
    · split at h
      · rename_i h0 h7
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have h : normW x = some (sgnU x.se, (beU x.se).toNat, x.sig) := by
          unfold normW
          simp only [beq_iff_eq] at h0
          simp [h0, h7, hj]
        exact ⟨_, normW_spec x h⟩
      · simp at h
  · simp at h

/-- The sign, `max(bexp, 1)` and significand of a finite nonzero register
(a normal, a pseudo-denormal read as the normal of biased exponent 1, or a
denormal), and whether it is marked (a pseudo-denormal). -/
@[inline] def finW (x : Ext) : Option (Bool × Nat × UInt64 × Bool) :=
  let hi := x.se
  let lo := x.sig
  let be := beU hi
  if jU lo then
    if be == 0 then some (sgnU hi, 1, lo, true)
    else if be != 0x7FFF then some (sgnU hi, be.toNat, lo, false) else none
  else if be == 0 && lo != 0 then some (sgnU hi, 1, lo, false)
  else none

theorem finW_spec (x : Ext) {s : Bool} {e : Nat} {m : UInt64} {d : Bool}
    (h : finW x = some (s, e, m, d)) : ∃ b, reg x.toBits = some (b, d) ∧ FinOp b s e m := by
  have hm : markW x = some (s, e, m, d) → ∃ b, reg x.toBits = some (b, d) ∧ FinOp b s e m := fun h' => by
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
      have hj' : x.toBits.jbit = false := by rw [← jU_eq]; simpa using hj
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      have hb : x.toBits.dropJ.bexp = 0 := by rw [← beU_toNat, hc.1]; rfl
      have hlo := sig_eq x
      rw [hj'] at hlo
      simp only [Bool.false_eq_true, ite_false] at hlo
      have hu : ¬ unsupported x.toBits := fun h' => h'.1 hb
      refine ⟨x.toBits.dropJ, ?_, ⟨⟨0, x.toBits.dropJ.frac, ?_, rfl, ?_, frac_lt63 x.toBits⟩, by decide, ?_⟩⟩
      · unfold reg
        rw [operand_some x.toBits hu]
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
@[inline] def markR {α : Type} (d : Bool) (r : α × Status) : α × Status :=
  if d then (r.1, { r.2 with flags := markF r.2.flags }) else r

theorem markR_lift (d : Bool) (r : F80 × Status) : markR d (Ext.lift r) = Ext.lift (markR d r) := by
  cases d <;> rfl

/-- The indefinite with invalid, as words. -/
@[inline] def unsR : Ext × Status := (⟨0xC000000000000000, 0xFFFF⟩, { flags := { invalid := true } })

theorem unsR_eq : unsR = Ext.lift unsupportedResult := by decide +kernel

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
    (s2 : Bool) (e2 : Nat) (m2 : UInt64) : Option (Ext × Status) :=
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
    (hb : FinOp b s2 e2 m2) (r : Ext × Status) (h : opW op rm s1 e1 m1 s2 e2 m2 = some r) :
    orDE (decide (m1.toNat < 2 ^ 63) || decide (m2.toNat < 2 ^ 63)) r =
      Ext.lift (X87.arith op rm (some (a, false)) (some (b, false))) := by
  cases op <;> simp only [opW] at h <;> simp only [X87.arith, X87.add, X87.sub, X87.mul, X87.div]
  · exact addW_spec rm ha hb r h
  · exact subW_spec rm ha hb r h
  · rw [Bool.or_comm]; exact subW_spec rm hb ha r h
  · exact mulW_spec rm ha hb r h
  · exact divW_spec rm ha hb r h
  · rw [Bool.or_comm]; exact divW_spec rm hb ha r h

end

/-- The fast path on two registers' words, else `slow`. -/
@[inline] def twoW (op : ArithOp) (rm : RoundingMode) (x y : Ext) (slow : Unit → Ext × Status) :
    Ext × Status :=
  match finW x, finW y with
  | some (s1, e1, m1, d1), some (s2, e2, m2, d2) =>
    match opW op rm s1 e1 m1 s2 e2 m2 with
    | some r => markR (d1 || d2) (orDE (decide (m1 < 0x8000000000000000) || decide (m2 < 0x8000000000000000)) r)
    | none => slow ()
  | _, _ => slow ()

theorem twoW_eq (op : ArithOp) (rm : RoundingMode) (x y : Ext) (slow : Unit → Ext × Status)
    (h : slow () = Ext.lift (X87.arith op rm (reg x.toBits) (reg y.toBits))) :
    twoW op rm x y slow = slow () := by
  unfold twoW
  split
  · rename_i s1 e1 m1 d1 s2 e2 m2 d2 hx hy
    split
    · rename_i r hr
      rw [h]
      obtain ⟨a, ra, na⟩ := finW_spec x hx
      obtain ⟨b, rb, nb⟩ := finW_spec y hy
      rw [ra, rb, arith_mark op rm a b d1 d2 na.isNaN nb.isNaN, ← markR_lift, ← opW_spec op rm na nb r hr]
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
@[inline] def oneW (rm : RoundingMode) (x : Ext) (slow : Unit → Ext × Status) : Ext × Status :=
  match markW x with
  | some (false, e, m, d) =>
    match sqrtW rm e m with
    | some r => markR d r
    | none => slow ()
  | some (true, _, _, d) => markR d unsR
  | _ => slow ()

theorem oneW_eq (rm : RoundingMode) (x : Ext) (slow : Unit → Ext × Status)
    (h : slow () = Ext.lift (X87.sqrt rm (reg x.toBits))) :
    oneW rm x slow = slow () := by
  unfold oneW
  split
  · rename_i e m d hx
    split
    · rename_i r hr
      rw [h]
      obtain ⟨a, ra, na⟩ := markW_spec x hx
      rw [ra, sqrt_mark rm a d na.isNaN, sqrtW_spec rm na r hr, markR_lift]
    · rfl
  · rename_i e m d hx
    rw [h]
    obtain ⟨a, ra, na⟩ := markW_spec x hx
    rw [ra, sqrt_mark rm a d na.isNaN, sqrt_neg rm na, unsR_eq, markR_lift]
  · rfl

theorem reg_ofCanon (b : Bits fmt) : reg (ofCanon b) = some (b, false) := XBits.operand_ofCanon b

/-! ## The other operands

An unsupported register gives the indefinite at once; any other operand
pair (zeros, infinities, NaNs, and what the kernels decline) takes the
integer reference operation (`Ref.add` and so on) in place of the
specification.  `C1` is computed only for an inexact result, which these
operands give only through the reference rounding. -/

/-- Is the register unsupported (nonzero biased exponent, `J = 0`)? -/
@[inline] def unsW (x : Ext) : Bool := beU x.se != 0 && !jU x.sig

theorem reg_unsW (x : Ext) (h : unsW x = true) : reg x.toBits = none := by
  unfold unsW at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  apply operand_none
  refine ⟨fun h0 => h.1 ?_, ?_⟩
  · apply UInt16.toNat_inj.1; rw [beU_toNat, h0]; rfl
  · rw [← jU_eq]; exact h.2

/-- `arith2` computing `C1` (a comparison of rationals) only for an inexact
result. -/
@[inline] def arith2L (op : Bits fmt → Bits fmt → Bits fmt × Flags) (ex : Rat → Rat → Rat)
    (x y : Operand) : Ext × Status :=
  match x, y with
  | some (a, da), some (b, db) =>
    let r := op a b
    let fl := markDE (da || db) [a, b] r.2
    let c1 := if fl.precision then roundedUp (ex (decode a).rat (decode b).rat) (decode r.1) fl else false
    (Ext.ofBits (ofCanon r.1), { flags := fl, c1 := c1 })
  | _, _ => unsR

theorem arith2L_eq_spec (op : Bits fmt → Bits fmt → Bits fmt × Flags) (ex : Rat → Rat → Rat) (x y : Operand) :
    arith2L op ex x y = Ext.lift (arith2 op ex x y) := by
  unfold arith2L arith2
  rcases x with _ | ⟨a, da⟩ <;> rcases y with _ | ⟨b, db⟩
  · exact unsR_eq
  · exact unsR_eq
  · exact unsR_eq
  · simp only
    congr 2
    split
    · rfl
    · rename_i h; unfold roundedUp; simp [h]

/-- An arithmetic instruction with the integer reference operations. -/
def arithRef (op : ArithOp) (rm : RoundingMode) (x y : Operand) : Ext × Status :=
  match op with
  | .add => arith2L (Ref.add x87Policy fmt rm) (· + ·) x y
  | .sub => arith2L (Ref.sub x87Policy fmt rm) (· - ·) x y
  | .subr => arith2L (Ref.sub x87Policy fmt rm) (· - ·) y x
  | .mul => arith2L (Ref.mul x87Policy fmt rm) (· * ·) x y
  | .div => arith2L (Ref.div x87Policy fmt rm) (· / ·) x y
  | .divr => arith2L (Ref.div x87Policy fmt rm) (· / ·) y x

theorem arithRef_eq_spec (op : ArithOp) (rm : RoundingMode) (x y : Operand) :
    arithRef op rm x y = Ext.lift (X87.arith op rm x y) := by
  have ha : Ref.add x87Policy fmt rm = Spec.add x87Policy fmt rm := funext fun a => funext fun b => Ref.add_eq_spec _ _ _ a b
  have hs : Ref.sub x87Policy fmt rm = Spec.sub x87Policy fmt rm := funext fun a => funext fun b => Ref.sub_eq_spec _ _ _ a b
  have hm : Ref.mul x87Policy fmt rm = Spec.mul x87Policy fmt rm := funext fun a => funext fun b => Ref.mul_eq_spec _ _ _ a b
  have hd : Ref.div x87Policy fmt rm = Spec.div x87Policy fmt rm :=
    funext fun a => funext fun b => Ref.div_eq_spec _ _ _ (fun _ _ h => propagate_none2_b h) a b
  cases op <;> simp only [arithRef, arith2L_eq_spec, X87.arith, X87.add, X87.sub, X87.mul, X87.div, ha, hs, hm, hd]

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
@[noinline] def slowW (op : ArithOp) (rm : RoundingMode) (x y : Ext) : Ext × Status :=
  if unsW x || unsW y then unsR else arithRef op rm (reg x.toBits) (reg y.toBits)

theorem slowW_eq_spec (op : ArithOp) (rm : RoundingMode) (x y : Ext) :
    slowW op rm x y = Ext.lift (X87.arith op rm (reg x.toBits) (reg y.toBits)) := by
  unfold slowW
  split
  · rename_i h
    rw [arith_none, unsR_eq]
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl (reg_unsW x h)
    · exact Or.inr (reg_unsW y h)
  · exact arithRef_eq_spec _ _ _ _

/-- The instruction on a register and a memory operand outside the kernels.
The memory operand is a closure, read only for a supported register. -/
@[noinline] def slowO (op : ArithOp) (rm : RoundingMode) (x : Ext) (y : Unit → Operand) :
    Ext × Status :=
  if unsW x then unsR else arithRef op rm (reg x.toBits) (y ())

theorem slowO_eq_spec (op : ArithOp) (rm : RoundingMode) (x : Ext) (y : Unit → Operand) :
    slowO op rm x y = Ext.lift (X87.arith op rm (reg x.toBits) (y ())) := by
  unfold slowO
  split
  · rename_i h
    rw [arith_none _ _ _ _ (Or.inl (reg_unsW x h)), unsR_eq]
  · exact arithRef_eq_spec _ _ _ _

/-! ## The operations on operands -/

/-- An arithmetic instruction on operands: the kernels on two unmarked
normal operands. -/
@[inline] def opB (op : ArithOp) (rm : RoundingMode) (x y : Operand) : Ext × Status :=
  match x, y with
  | some (a, false), some (b, false) =>
    twoW op rm (Ext.ofBits (ofCanon a)) (Ext.ofBits (ofCanon b)) (fun _ => arithRef op rm x y)
  | _, _ => arithRef op rm x y

theorem opB_eq_spec (op : ArithOp) (rm : RoundingMode) (x y : Operand) :
    opB op rm x y = Ext.lift (X87.arith op rm x y) := by
  unfold opB
  split
  · rw [arithRef_eq_spec]; exact twoW_eq _ _ _ _ _ (by rw [Ext.toBits_ofBits, Ext.toBits_ofBits, reg_ofCanon, reg_ofCanon])
  · exact arithRef_eq_spec _ _ _ _

def arithOp (op : ArithOp) (rm : RoundingMode) (x y : Operand) : Ext × Status := opB op rm x y

theorem arithOp_eq_spec (op : ArithOp) (rm : RoundingMode) (x y : Operand) :
    arithOp op rm x y = Ext.lift (X87.arith op rm x y) := opB_eq_spec _ _ _ _

/-- `X87.sqrt` with the integer reference square root. -/
def sqrtRef (rm : RoundingMode) (x : Operand) : Ext × Status :=
  match x with
  | some (a, d) =>
    let r := Ref.sqrt x87Policy fmt rm a
    let fl := markDE d [a] r.2
    let c1 := fl.precision && decide ((decode a).rat < (decode r.1).rat * (decode r.1).rat)
    (Ext.ofBits (ofCanon r.1), { flags := fl, c1 := c1 })
  | none => unsR

theorem sqrtRef_eq_spec (rm : RoundingMode) (x : Operand) : sqrtRef rm x = Ext.lift (X87.sqrt rm x) := by
  rcases x with _ | ⟨a, d⟩
  · exact unsR_eq
  · unfold sqrtRef X87.sqrt
    simp only [Ref.sqrt_eq_spec _ _ _ (fun _ h => propagate_none1 h), Ext.lift_mk]

/-- The square root of a register outside the kernel. -/
@[noinline] def sqrtSlow (rm : RoundingMode) (x : Ext) : Ext × Status :=
  if unsW x then unsR else sqrtRef rm (reg x.toBits)

theorem sqrtSlow_eq_spec (rm : RoundingMode) (x : Ext) :
    sqrtSlow rm x = Ext.lift (X87.sqrt rm (reg x.toBits)) := by
  unfold sqrtSlow
  split
  · rename_i h; rw [reg_unsW x h]; exact unsR_eq
  · exact sqrtRef_eq_spec _ _

/-- `x87` square root of an operand. -/
def sqrtOp (rm : RoundingMode) (x : Operand) : Ext × Status :=
  match x with
  | some (a, false) => oneW rm (Ext.ofBits (ofCanon a)) (fun _ => sqrtRef rm x)
  | _ => sqrtRef rm x

theorem sqrtOp_eq_spec (rm : RoundingMode) (x : Operand) : sqrtOp rm x = Ext.lift (X87.sqrt rm x) := by
  unfold sqrtOp
  split
  · rw [sqrtRef_eq_spec]; exact oneW_eq _ _ _ (by rw [Ext.toBits_ofBits, reg_ofCanon])
  · exact sqrtRef_eq_spec _ _

/-! ## The encoded forms -/

def arithReg (op : ArithOp) (rm : RoundingMode) (dst src : Ext) : Ext × Status :=
  twoW op rm dst src (fun _ => slowW op rm dst src)

theorem arithReg_eq_spec (op : ArithOp) (rm : RoundingMode) (dst src : Ext) :
    arithReg op rm dst src = Ext.lift (X87.arithReg op rm dst.toBits src.toBits) := by
  unfold arithReg
  rw [twoW_eq _ _ _ _ _ (slowW_eq_spec _ _ _ _), slowW_eq_spec]; rfl

def fsqrt (rm : RoundingMode) (x : Ext) : Ext × Status := oneW rm x (fun _ => sqrtSlow rm x)

theorem fsqrt_eq_spec (rm : RoundingMode) (x : Ext) : fsqrt rm x = Ext.lift (X87.fsqrt rm x.toBits) := by
  unfold fsqrt
  rw [oneW_eq _ _ _ (sqrtSlow_eq_spec _ _), sqrtSlow_eq_spec]; rfl

/-! ### Memory operands -/

theorem widen_normal (src : Format) (a : Bits src) (h0 : a.bexp ≠ 0) (h1 : a.bexp ≠ src.maxBExp) :
    widenMem src a = ((Spec.convert x87Policy .nearestEven src fmt a).1, false) := by
  have hd := decode_finite h1
  unfold widenMem
  rw [isNaN_of_finite hd, isSubnormal_of_finite hd]
  simp [h0]

theorem reg_fld32 (m : F32) (h0 : Bits.bexp (f := Format.binary32) m.toBits ≠ 0)
    (h1 : Bits.bexp (f := Format.binary32) m.toBits ≠ 255) :
    reg (Fast.fld32 m).1.toBits = mem32 m.toBits := by
  unfold mem32
  rw [widen_normal _ _ h0 h1, Fast.fld32_eq_ref, Ref.fld32_eq_spec]
  simp only [X87.fld32, fldFrom, Ext.lift_fst, Ext.toBits_ofBits]
  exact reg_ofCanon _

theorem reg_fld64 (m : F64) (h0 : Bits.bexp (f := Format.binary64) m.toBits ≠ 0)
    (h1 : Bits.bexp (f := Format.binary64) m.toBits ≠ 2047) :
    reg (Fast.fld64 m).1.toBits = mem64 m.toBits := by
  unfold mem64
  rw [widen_normal _ _ h0 h1, Fast.fld64_eq_ref, Ref.fld64_eq_spec]
  simp only [X87.fld64, fldFrom, Ext.lift_fst, Ext.toBits_ofBits]
  exact reg_ofCanon _

theorem reg_fild (w : Nat) (n : BitVec w) : reg (Fast.fild w n).1.toBits = memInt w n := by
  unfold memInt
  rw [Fast.fild_eq_ref, Ref.fild_eq_spec]
  simp only [X87.fild, X87.ofInt, Ext.lift_fst, Ext.toBits_ofBits]
  exact reg_ofCanon _

/-- The biased exponent of a binary64 memory operand, as word operations. -/
@[inline] def bexp64W (m : F64) : UInt64 := (m.bits >>> 52) &&& 0x7FF
/-- The biased exponent of a binary32 memory operand, as word operations. -/
@[inline] def bexp32W (m : F32) : UInt32 := (m.bits >>> 23) &&& 0xFF

private theorem bexp64W_toNat (m : F64) : (bexp64W m).toNat = Bits.bexp (f := Format.binary64) m.toBits := by
  unfold bexp64W Bits.bexp
  show _ = (F64.toBits m).toNat / _ % _
  rw [F64.toNat_toBits, UInt64.toNat_and, UInt64.toNat_shiftRight,
    show (0x7FF : UInt64).toNat = 2 ^ 11 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (52 : UInt64).toNat % 64 = 52 by rfl, Nat.shiftRight_eq_div_pow]
  rfl

private theorem bexp32W_toNat (m : F32) : (bexp32W m).toNat = Bits.bexp (f := Format.binary32) m.toBits := by
  unfold bexp32W Bits.bexp
  show _ = (F32.toBits m).toNat / _ % _
  rw [F32.toNat_toBits, UInt32.toNat_and, UInt32.toNat_shiftRight,
    show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (23 : UInt32).toNat % 32 = 23 by rfl, Nat.shiftRight_eq_div_pow]
  rfl

theorem bexp64W_ne (m : F64) (h : (bexp64W m != 0 && bexp64W m != 2047) = true) :
    Bits.bexp (f := Format.binary64) m.toBits ≠ 0 ∧ Bits.bexp (f := Format.binary64) m.toBits ≠ 2047 := by
  rw [← bexp64W_toNat]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  constructor <;> intro e
  · exact h.1 (UInt64.toNat_inj.1 e)
  · exact h.2 (UInt64.toNat_inj.1 e)

theorem bexp32W_ne (m : F32) (h : (bexp32W m != 0 && bexp32W m != 255) = true) :
    Bits.bexp (f := Format.binary32) m.toBits ≠ 0 ∧ Bits.bexp (f := Format.binary32) m.toBits ≠ 255 := by
  rw [← bexp32W_toNat]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  constructor <;> intro e
  · exact h.1 (UInt32.toNat_inj.1 e)
  · exact h.2 (UInt32.toNat_inj.1 e)

def arithM32 (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F32) : Ext × Status :=
  let be := bexp32W m
  if be != 0 && be != 255 then
    twoW op rm st0 (Fast.fld32 m).1 (fun _ => slowO op rm st0 (fun _ => mem32 m.toBits))
  else slowO op rm st0 (fun _ => mem32 m.toBits)

theorem arithM32_eq_spec (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F32) :
    arithM32 op rm st0 m = Ext.lift (X87.arithM32 op rm st0.toBits m.toBits) := by
  unfold arithM32
  simp only
  split
  · rename_i hc
    replace hc := bexp32W_ne m hc
    rw [twoW_eq _ _ _ _ _ (by rw [slowO_eq_spec, reg_fld32 m hc.1 hc.2]), slowO_eq_spec]; rfl
  · rw [slowO_eq_spec]; rfl

def arithM64 (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F64) : Ext × Status :=
  let be := bexp64W m
  if be != 0 && be != 2047 then
    twoW op rm st0 (Fast.fld64 m).1 (fun _ => slowO op rm st0 (fun _ => mem64 m.toBits))
  else slowO op rm st0 (fun _ => mem64 m.toBits)

theorem arithM64_eq_spec (op : ArithOp) (rm : RoundingMode) (st0 : Ext) (m : F64) :
    arithM64 op rm st0 m = Ext.lift (X87.arithM64 op rm st0.toBits m.toBits) := by
  unfold arithM64
  simp only
  split
  · rename_i hc
    replace hc := bexp64W_ne m hc
    rw [twoW_eq _ _ _ _ _ (by rw [slowO_eq_spec, reg_fld64 m hc.1 hc.2]), slowO_eq_spec]; rfl
  · rw [slowO_eq_spec]; rfl

def arithInt (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : Ext) (n : BitVec w) :
    Ext × Status :=
  twoW op rm st0 (Fast.fild w n).1 (fun _ => slowO op rm st0 (fun _ => memInt w n))

theorem arithInt_eq_spec (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : Ext) (n : BitVec w) :
    arithInt op rm w st0 n = Ext.lift (X87.arithInt op rm w st0.toBits n) := by
  unfold arithInt
  rw [twoW_eq _ _ _ _ _ (by rw [slowO_eq_spec, reg_fild]), slowO_eq_spec]; rfl

end Fast
end X87
end X86Float
