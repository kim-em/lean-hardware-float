/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C.LongDouble
public import X86Float.C.Permitted
public import X86Float.C.LongDouble.Policy

open IEEEFloat

@[expose] public section

/-!
# Results C permits, for `long double` on x86-64

The C contract of `X86Float/C/Permitted.lean` is stated on encodings of a
format (`Bits f`).  A `long double` is an 80-bit x87 encoding (`X87.Ext`)
with an explicit integer bit `J`, and an operation reads it through
`XBits.operand`: a canonical encoding as itself, a pseudo-denormal as its
value (the canonical normal with biased exponent 1), and an unsupported
encoding not at all.  The predicates here carry the contract over:

* **Computing operations** (`+ - * /`, `fminl`, `fmaxl`, `sqrtl`, `fmal`,
  the conversions to and from `float` and `double`).  For operands that
  are not unsupported, the result's value must be a permitted result
  (`BinOp.Permitted`, …) for the operands' values.  The value of a result
  is read as an operand is: any encoding of a permitted value is accepted,
  a pseudo-denormal as well as the canonical normal with the same value,
  and a NaN result is judged by the NaN rule on its canonical encoding.
  An unsupported result has no value, so it is accepted only where every
  result is, when an operand is a signalling NaN (C11 F.2.1); otherwise it
  is rejected (`ValueWith`).  On an unsupported operand the contract asks
  nothing, and the C view returns the hardware result.  That the C view
  in fact returns canonical encodings is a separate theorem about the
  implementation (`computing_isCanonical`).
* **`-x`, `fabsl` and `copysignl`** change the sign bit only, on every
  encoding: the result keeps the operand's `J` bit, and its `J`-dropped
  form is the exact result on the `J`-dropped operands.
* **Annex F conversions to integers**: `ToIntPermitted` on the operand's
  value.

`x87_permitted` and `annexF_permitted` say that every `C.LongDouble`
operation gives a permitted result.  The proofs follow
`X86Float/C/Permitted.lean`: the x87 policy differs from the SSE policy
only in which NaN it returns, so it rounds as the reference does
(`x87Policy_sameRounding`), its NaN rules are lawful, a NaN operand gives a
NaN and no result is a signalling NaN (`X86Float/C/LongDouble/Policy.lean`).

**The NaN relation** `C.LongDouble.NaNRel` extends the payload-agnostic
relation: on canonical encodings it is `NaNRel` of the `J`-dropped
encodings (`nanRel_ofCanon`), and an unsupported encoding is related to
every unsupported encoding and to nothing else (`nanRel_unsupported`).  It
is an equivalence relation.

The predicates are decidable, so `decide` checks them on concrete values.
-/

namespace X86Float
namespace C
namespace LongDouble

open X87
open IEEEFloat.C (BinOp UnOp ConvertPermitted Agree refPolicy ToIntPermitted)

/-! ## Reading the operands -/

/-- A property of an operand's value; no constraint on an unsupported
operand. -/
def OnOperand (p : Bits X87.fmt → Prop) : Option (Bits X87.fmt × Bool) → Prop
  | some (a, _) => p a
  | none => True

/-- A property of two operands' values. -/
def OnOperand2 (p : Bits X87.fmt → Bits X87.fmt → Prop) :
    Option (Bits X87.fmt × Bool) → Option (Bits X87.fmt × Bool) → Prop
  | some (a, _), some (b, _) => p a b
  | none, _ => True
  | some _, none => True

/-- A property of three operands' values. -/
def OnOperand3 (p : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt → Prop) :
    Option (Bits X87.fmt × Bool) → Option (Bits X87.fmt × Bool) → Option (Bits X87.fmt × Bool) →
      Prop
  | some (a, _), some (b, _), some (c, _) => p a b c
  | none, _, _ => True
  | some _, none, _ => True
  | some _, some _, none => True

instance decOnOperand (p : Bits X87.fmt → Prop) [∀ a, Decidable (p a)] :
    (o : Option (Bits X87.fmt × Bool)) → Decidable (OnOperand p o)
  | some (a, _) => inferInstanceAs (Decidable (p a))
  | none => isTrue trivial

instance decOnOperand2 (p : Bits X87.fmt → Bits X87.fmt → Prop) [∀ a b, Decidable (p a b)] :
    (o1 o2 : Option (Bits X87.fmt × Bool)) → Decidable (OnOperand2 p o1 o2)
  | some (a, _), some (b, _) => inferInstanceAs (Decidable (p a b))
  | none, _ => isTrue trivial
  | some _, none => isTrue trivial

instance decOnOperand3 (p : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt → Prop)
    [∀ a b c, Decidable (p a b c)] :
    (o1 o2 o3 : Option (Bits X87.fmt × Bool)) → Decidable (OnOperand3 p o1 o2 o3)
  | some (a, _), some (b, _), some (c, _) => inferInstanceAs (Decidable (p a b c))
  | none, _, _ => isTrue trivial
  | some _, none, _ => isTrue trivial
  | some _, some _, none => isTrue trivial

/-- A property of a result's value, read as an operand is: a canonical
encoding as itself, a pseudo-denormal as its value.  An unsupported result
has no value; it is accepted exactly when `any` says that every result is
(a signalling-NaN operand, C11 F.2.1). -/
def ValueOf (any : Bool) (p : Bits X87.fmt → Prop) : Option (Bits X87.fmt × Bool) → Prop
  | some (c, _) => p c
  | none => any = true

instance decValueOf (any : Bool) (p : Bits X87.fmt → Prop) [∀ a, Decidable (p a)] :
    (o : Option (Bits X87.fmt × Bool)) → Decidable (ValueOf any p o)
  | some (c, _) => inferInstanceAs (Decidable (p c))
  | none => inferInstanceAs (Decidable (any = true))

/-- `ValueOf` of a result encoding. -/
def ValueWith (any : Bool) (p : Bits X87.fmt → Prop) (r : T) : Prop :=
  ValueOf any p r.toBits.operand

instance decValueWith (any : Bool) (p : Bits X87.fmt → Prop) [∀ a, Decidable (p a)] (r : T) :
    Decidable (ValueWith any p r) :=
  decValueOf any p r.toBits.operand

/-! ## The predicates -/

/-- The results C permits for a binary operation on `long double`. -/
def BinPermitted (op : BinOp) (x y r : T) : Prop :=
  OnOperand2 (fun a b => ValueWith (a.isSNaN || b.isSNaN) (BinOp.Permitted op a b) r)
    x.toBits.operand y.toBits.operand

/-- The results C permits for a unary operation: `sqrtl` on the operand's
value; `-x` and `fabsl` exactly, on every encoding, keeping `J`. -/
def UnPermitted : UnOp → T → T → Prop
  | .sqrt, x, r =>
    OnOperand (fun a => ValueWith a.isSNaN (UnOp.Permitted .sqrt a) r) x.toBits.operand
  | .neg, x, r => r.toBits.jbit = x.toBits.jbit ∧ UnOp.Permitted .neg x.toBits.dropJ r.toBits.dropJ
  | .fabs, x, r =>
    r.toBits.jbit = x.toBits.jbit ∧ UnOp.Permitted .fabs x.toBits.dropJ r.toBits.dropJ

/-- The results C permits for `fmal`. -/
def FmaPermitted (x y z r : T) : Prop :=
  OnOperand3 (fun a b c => ValueWith (a.isSNaN || b.isSNaN || c.isSNaN) (C.FmaPermitted a b c) r)
    x.toBits.operand y.toBits.operand z.toBits.operand

/-- The results C permits for `copysignl`: exact, on every encoding,
keeping `x`'s `J`. -/
def CopysignPermitted (x y r : T) : Prop :=
  r.toBits.jbit = x.toBits.jbit ∧
    IEEEFloat.C.CopysignPermitted x.toBits.dropJ y.toBits.dropJ r.toBits.dropJ

/-- The results C permits for `(float) x`. -/
def ToFloatPermitted (x : T) (r : IEEEFloat.F32) : Prop :=
  OnOperand (fun a => ConvertPermitted X87.fmt Format.binary32 a r.toBits) x.toBits.operand

/-- The results C permits for `(double) x`. -/
def ToDoublePermitted (x : T) (r : IEEEFloat.F64) : Prop :=
  OnOperand (fun a => ConvertPermitted X87.fmt Format.binary64 a r.toBits) x.toBits.operand

/-- The results C permits for `(long double) f`. -/
def OfFloatPermitted (a : IEEEFloat.F32) (r : T) : Prop :=
  ValueWith (Bits.isSNaN (f := Format.binary32) a.toBits)
    (ConvertPermitted Format.binary32 X87.fmt a.toBits) r

/-- The results C permits for `(long double) d`. -/
def OfDoublePermitted (a : IEEEFloat.F64) (r : T) : Prop :=
  ValueWith (Bits.isSNaN (f := Format.binary64) a.toBits)
    (ConvertPermitted Format.binary64 X87.fmt a.toBits) r

/-- The results and flags C permits for an Annex F conversion to a `w`-bit
integer. -/
def ToIntAnnexFPermitted (signed : Bool) (w : Nat) (x : T) (r : BitVec w) (fl : Flags) : Prop :=
  OnOperand (fun a => ToIntPermitted signed w a r fl) x.toBits.operand

instance (op : BinOp) (x y r : T) : Decidable (BinPermitted op x y r) :=
  decOnOperand2 _ _ _
instance (op : UnOp) (x r : T) : Decidable (UnPermitted op x r) := by
  cases op <;> unfold UnPermitted
  · exact decOnOperand _ _
  · exact instDecidableAnd
  · exact instDecidableAnd
instance (x y z r : T) : Decidable (FmaPermitted x y z r) := decOnOperand3 _ _ _ _
instance (x y r : T) : Decidable (CopysignPermitted x y r) := instDecidableAnd
instance (x : T) (r : IEEEFloat.F32) : Decidable (ToFloatPermitted x r) :=
  @decOnOperand _ (fun a => IEEEFloat.C.decConvertPermitted X87.fmt Format.binary32 a r.toBits) _
instance (x : T) (r : IEEEFloat.F64) : Decidable (ToDoublePermitted x r) :=
  @decOnOperand _ (fun a => IEEEFloat.C.decConvertPermitted X87.fmt Format.binary64 a r.toBits) _
instance (a : IEEEFloat.F32) (r : T) : Decidable (OfFloatPermitted a r) :=
  @decValueWith _ _ (fun b => IEEEFloat.C.decConvertPermitted Format.binary32 X87.fmt a.toBits b) r
instance (a : IEEEFloat.F64) (r : T) : Decidable (OfDoublePermitted a r) :=
  @decValueWith _ _ (fun b => IEEEFloat.C.decConvertPermitted Format.binary64 X87.fmt a.toBits b) r
instance (signed : Bool) (w : Nat) (x : T) (r : BitVec w) (fl : Flags) :
    Decidable (ToIntAnnexFPermitted signed w x r fl) := decOnOperand _ _

/-! ## The x87 results on operand values -/

private theorem hf : X87.fmt.WF := Format.x87_wf

theorem BinOp.eval87_agree (op : BinOp) (a b : Bits X87.fmt) :
    Agree (BinOp.eval87 op a b) (BinOp.ref X87.fmt op a b) := by
  have hP := x87Policy_nan_lawful
  have hR := x87Policy_sameRounding
  cases op
  · exact IEEEFloat.C.add_agree hP hR hf .nearestEven a b (add_x87_isNaN _ hf)
  · exact IEEEFloat.C.sub_agree hP hR hf .nearestEven a b (sub_x87_isNaN _ hf)
  · exact IEEEFloat.C.mul_agree hP hR hf .nearestEven a b (mul_x87_isNaN _ hf)
  · exact IEEEFloat.C.div_agree hP hR hf .nearestEven a b (div_x87_isNaN _ hf)
  · exact IEEEFloat.C.Agree.refl _
  · exact IEEEFloat.C.Agree.refl _

theorem BinOp.eval87_isSNaN (op : BinOp) (a b : Bits X87.fmt) :
    (BinOp.eval87 op a b).isSNaN = false := by
  cases op
  · exact add_x87_isSNaN _ hf a b
  · exact sub_x87_isSNaN _ hf a b
  · exact mul_x87_isSNaN _ hf a b
  · exact div_x87_isSNaN _ hf a b
  · exact X86Float.C.fmin_isSNaN hf a b
  · exact X86Float.C.fmax_isSNaN hf a b

/-- The x87 binary results are permitted, on operand values. -/
theorem BinOp.eval87_permitted (op : BinOp) (a b : Bits X87.fmt) :
    BinOp.Permitted op a b (BinOp.eval87 op a b) := by
  refine IEEEFloat.C.BinOp.permitted_of_agree BinOp.eval87_isSNaN (fun op a b h => ?_)
    (fun op a b _ _ => BinOp.eval87_agree op a b) op a b
  have ⟨ha, hb⟩ := IEEEFloat.C.BinOp.isZero_of_zeroTie h
  unfold IEEEFloat.C.BinOp.zeroTie at h
  cases op <;> simp at h
  · exact X86Float.C.fmin_zeros hf ha hb
  · exact X86Float.C.fmax_zeros hf ha hb

/-- The x87 result of a unary operation on the `J`-dropped encoding. -/
def UnOp.eval87 : UnOp → Bits X87.fmt → Bits X87.fmt
  | .sqrt, a => (IEEEFloat.Spec.sqrt x87Policy X87.fmt .nearestEven a).1
  | .neg, a => IEEEFloat.Spec.neg X87.fmt a
  | .fabs, a => IEEEFloat.Spec.abs X87.fmt a

theorem UnOp.eval87_permitted (op : UnOp) (a : Bits X87.fmt) :
    UnOp.Permitted op a (UnOp.eval87 op a) := by
  refine IEEEFloat.C.UnOp.permitted_of_agree (fun op a h => ?_) (fun op a h => ?_)
    (fun op a h _ => ?_) op a
  · cases op
    · exact sqrt_x87_isSNaN _ hf a
    · cases h
    · cases h
  · cases op
    · cases h
    · rfl
    · rfl
  · cases op
    · exact IEEEFloat.C.sqrt_agree x87Policy_nan_lawful x87Policy_sameRounding hf .nearestEven a
        (sqrt_x87_isNaN _ hf)
    · cases h
    · cases h

theorem fma87_permitted (a b c : Bits X87.fmt) :
    C.FmaPermitted a b c (IEEEFloat.Spec.fma x87Policy X87.fmt .nearestEven a b c).1 :=
  IEEEFloat.C.fmaPermitted_of_agree (fma_x87_isSNaN _ hf a b c) fun _ =>
    IEEEFloat.C.fma_agree x87Policy_nan_lawful x87Policy_sameRounding hf .nearestEven a b c
      (fma_x87_isNaN _ hf)

/-! ## Every `long double` operation gives a permitted result -/

-- The kernel would otherwise unfold `ValueWith` before `OnOperand2` and
-- try to evaluate the result's `operand`.
private theorem onOperand_some (p : Bits X87.fmt → Prop) (a : Bits X87.fmt) (da : Bool) :
    OnOperand p (some (a, da)) = p a := rfl
private theorem onOperand2_some (p : Bits X87.fmt → Bits X87.fmt → Prop) (a b : Bits X87.fmt)
    (da db : Bool) : OnOperand2 p (some (a, da)) (some (b, db)) = p a b := rfl
private theorem onOperand3_some (p : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt → Prop)
    (a b c : Bits X87.fmt) (da db dc : Bool) :
    OnOperand3 p (some (a, da)) (some (b, db)) (some (c, dc)) = p a b c := rfl

private theorem canon (p : Bits X87.fmt → Prop) {any : Bool} {r : Bits X87.fmt} (h : p r) :
    ValueWith any p (Ext.ofBits (ofCanon r)) := by
  show ValueOf any p (Ext.ofBits (XBits.ofCanon r)).toBits.operand
  rw [Ext.toBits_ofBits, XBits.operand_ofCanon]; exact h

private theorem liftBin_permitted (op : BinOp) (o1 o2 : Option (Bits X87.fmt × Bool)) :
    OnOperand2 (fun a b => ValueWith (a.isSNaN || b.isSNaN) (BinOp.Permitted op a b)
      (Ext.ofBits (liftBin (BinOp.eval87 op) o1 o2)))
      o1 o2 := by
  rcases o1 with _ | ⟨a, da⟩
  · trivial
  rcases o2 with _ | ⟨b, db⟩
  · trivial
  rw [onOperand2_some, show Ext.ofBits (liftBin (BinOp.eval87 op) (some (a, da)) (some (b, db))) =
    Ext.ofBits (ofCanon (BinOp.eval87 op a b)) from rfl]
  exact canon _ (BinOp.eval87_permitted op a b)

theorem add_permitted (x y : T) : BinPermitted .add x y (add x y) := liftBin_permitted _ _ _
theorem sub_permitted (x y : T) : BinPermitted .sub x y (sub x y) := liftBin_permitted _ _ _
theorem mul_permitted (x y : T) : BinPermitted .mul x y (mul x y) := liftBin_permitted _ _ _
theorem div_permitted (x y : T) : BinPermitted .div x y (div x y) := liftBin_permitted _ _ _
theorem fmin_permitted (x y : T) : BinPermitted .fmin x y (fmin x y) := liftBin_permitted _ _ _
theorem fmax_permitted (x y : T) : BinPermitted .fmax x y (fmax x y) := liftBin_permitted _ _ _

private theorem liftSqrt_permitted (o : Option (Bits X87.fmt × Bool)) :
    OnOperand (fun a => ValueWith a.isSNaN (UnOp.Permitted .sqrt a)
      (Ext.ofBits
        (liftUn (fun b => (IEEEFloat.Spec.sqrt x87Policy X87.fmt .nearestEven b).1) o))) o := by
  rcases o with _ | ⟨a, da⟩
  · trivial
  rw [onOperand_some,
    show Ext.ofBits (liftUn (fun b => (IEEEFloat.Spec.sqrt x87Policy X87.fmt .nearestEven b).1)
      (some (a, da))) = Ext.ofBits (ofCanon (UnOp.eval87 .sqrt a)) from rfl]
  exact canon _ (UnOp.eval87_permitted .sqrt a)

theorem sqrt_permitted (x : T) : UnPermitted .sqrt x (sqrt x) := liftSqrt_permitted _

private theorem fst_of_pair {α β : Type} {p : α × β} {a : α} (h : ∃ b, p = (a, b)) : p.1 = a := by
  obtain ⟨b, rfl⟩ := h; rfl

theorem neg_eq (x : T) : (neg x).toBits = XBits.neg x.toBits := by
  rw [show neg x = Ext.ofBits (fchs x.toBits).1 from rfl, Ext.toBits_ofBits]; rfl
theorem fabs_eq (x : T) : (fabs x).toBits = XBits.abs x.toBits := by
  rw [show fabs x = Ext.ofBits (X87.fabs x.toBits).1 from rfl, Ext.toBits_ofBits]; rfl

theorem neg_permitted (x : T) : UnPermitted .neg x (neg x) :=
  ⟨by rw [neg_eq]; exact XBits.jbit_neg x.toBits,
    by rw [neg_eq, XBits.dropJ_neg]; exact UnOp.eval87_permitted .neg _⟩

theorem fabs_permitted (x : T) : UnPermitted .fabs x (fabs x) :=
  ⟨by rw [fabs_eq]; exact XBits.jbit_abs x.toBits,
    by rw [fabs_eq, XBits.dropJ_abs]; exact UnOp.eval87_permitted .fabs _⟩

private theorem liftFma_permitted (o1 o2 o3 : Option (Bits X87.fmt × Bool)) :
    OnOperand3 (fun a b c => ValueWith (a.isSNaN || b.isSNaN || c.isSNaN) (C.FmaPermitted a b c)
      (Ext.ofBits
        (liftTri (fun a b c => (IEEEFloat.Spec.fma x87Policy X87.fmt .nearestEven a b c).1)
          o1 o2 o3))) o1 o2 o3 := by
  rcases o1 with _ | ⟨a, da⟩
  · trivial
  rcases o2 with _ | ⟨b, db⟩
  · trivial
  rcases o3 with _ | ⟨c, dc⟩
  · trivial
  rw [onOperand3_some,
    show Ext.ofBits
      (liftTri (fun a b c => (IEEEFloat.Spec.fma x87Policy X87.fmt .nearestEven a b c).1)
        (some (a, da)) (some (b, db)) (some (c, dc))) =
      Ext.ofBits (ofCanon (IEEEFloat.Spec.fma x87Policy X87.fmt .nearestEven a b c).1) from rfl]
  exact canon _ (fma87_permitted a b c)

theorem fma_permitted (x y z : T) : FmaPermitted x y z (fma x y z) := liftFma_permitted _ _ _

theorem copysign_permitted (x y : T) : CopysignPermitted x y (copysign x y) :=
  ⟨by unfold copysign; rw [Ext.toBits_ofBits]; exact XBits.jbit_insertJ _ _,
    by unfold copysign; rw [Ext.toBits_ofBits, XBits.dropJ_insertJ]
       exact IEEEFloat.C.copysign_permitted _ _⟩

private instance : X87.fmt.IsWF := ⟨hf⟩

private theorem store_permitted (dst : Format) (hdst : dst.WF) (hne : X87.fmt ≠ dst)
    (o : Option (Bits X87.fmt × Bool)) :
    OnOperand (fun a => ConvertPermitted X87.fmt dst a (storeOp dst o)) o := by
  rcases o with _ | ⟨a, da⟩
  · trivial
  exact convertEval_permitted _ _ hdst hne a

theorem toFloat_permitted (x : T) : ToFloatPermitted x (toFloat x) := by
  unfold ToFloatPermitted; rw [toFloat]; erw [IEEEFloat.F32.toBits_ofBits]
  exact store_permitted _ Format.binary32_wf (by decide) _

theorem toDouble_permitted (x : T) : ToDoublePermitted x (toDouble x) := by
  unfold ToDoublePermitted; rw [toDouble]; erw [IEEEFloat.F64.toBits_ofBits]
  exact store_permitted _ Format.binary64_wf (by decide) _

theorem ofFloat_eq (a : IEEEFloat.F32) :
    ofFloat a = Ext.ofBits (ofCanon (convertEval Format.binary32 X87.fmt a.toBits)) :=
  congrArg Ext.ofBits (fst_of_pair ⟨_, rfl⟩)
theorem ofDouble_eq (a : IEEEFloat.F64) :
    ofDouble a = Ext.ofBits (ofCanon (convertEval Format.binary64 X87.fmt a.toBits)) :=
  congrArg Ext.ofBits (fst_of_pair ⟨_, rfl⟩)

theorem ofFloat_permitted (a : IEEEFloat.F32) : OfFloatPermitted a (ofFloat a) := by
  rw [ofFloat_eq]
  exact canon _ (convertEval_permitted Format.binary32 X87.fmt hf (by decide) a.toBits)

theorem ofDouble_permitted (a : IEEEFloat.F64) : OfDoublePermitted a (ofDouble a) := by
  rw [ofDouble_eq]
  exact canon _ (convertEval_permitted Format.binary64 X87.fmt hf (by decide) a.toBits)

private theorem toIntAnnexF_permitted (w : Nat) (o : Option (Bits X87.fmt × Bool)) :
    OnOperand (fun a => ToIntPermitted true w a (toIntAnnexFOp w o).1 (toIntAnnexFOp w o).2) o := by
  rcases o with _ | ⟨a, da⟩
  · trivial
  exact IEEEFloat.C.toInt_permitted x87Policy rfl (fun _ _ _ => ⟨rfl, rfl⟩) true w a

private theorem toIntAnnexF_permitted' (w : Nat) (x : T) :
    ToIntAnnexFPermitted true w x (toIntAnnexFOp w x.toBits.operand).1
      (toIntAnnexFOp w x.toBits.operand).2 :=
  toIntAnnexF_permitted w x.toBits.operand

private theorem toUInt_permitted (w : Nat) (x : T) :
    ToIntAnnexFPermitted false w x (toUIntAnnexFOp w x.toBits.operand).1
      (toUIntAnnexFOp w x.toBits.operand).2 := by
  show OnOperand _ x.toBits.operand
  rcases x.toBits.operand with _ | ⟨a, da⟩
  · trivial
  exact C.toUIntAnnexF_permitted w a

/-- `(Int32.ofBitVec r.1, r.2)` carries a property of the word `r.1`
(stated on a variable `r`, so the kernel never reduces the operation). -/
private theorem annexInt32 (r : BitVec 32 × Flags) (P : BitVec 32 → Flags → Prop)
    (h : P r.1 r.2) :
    P (have s := r; (Int32.ofBitVec s.1, s.2)).1.toBitVec
      (have s := r; (Int32.ofBitVec s.1, s.2)).2 := h

theorem toInt32AnnexF_permitted (x : T) :
    ToIntAnnexFPermitted true 32 x (toInt32AnnexF x).1.toBitVec (toInt32AnnexF x).2 :=
  annexInt32 _ (ToIntAnnexFPermitted true 32 x) (toIntAnnexF_permitted' 32 x)

private theorem annexInt64 (r : BitVec 64 × Flags) (P : BitVec 64 → Flags → Prop)
    (h : P r.1 r.2) :
    P (have s := r; (Int64.ofBitVec s.1, s.2)).1.toBitVec
      (have s := r; (Int64.ofBitVec s.1, s.2)).2 := h

theorem toInt64AnnexF_permitted (x : T) :
    ToIntAnnexFPermitted true 64 x (toInt64AnnexF x).1.toBitVec (toInt64AnnexF x).2 :=
  annexInt64 _ (ToIntAnnexFPermitted true 64 x) (toIntAnnexF_permitted' 64 x)

private theorem annexUInt32 (r : BitVec 32 × Flags) (P : BitVec 32 → Flags → Prop)
    (h : P r.1 r.2) :
    P (have s := r; (UInt32.ofBitVec s.1, s.2)).1.toBitVec
      (have s := r; (UInt32.ofBitVec s.1, s.2)).2 := h

theorem toUInt32AnnexF_permitted (x : T) :
    ToIntAnnexFPermitted false 32 x (toUInt32AnnexF x).1.toBitVec (toUInt32AnnexF x).2 :=
  annexUInt32 _ (ToIntAnnexFPermitted false 32 x) (toUInt_permitted 32 x)

private theorem annexUInt64 (r : BitVec 64 × Flags) (P : BitVec 64 → Flags → Prop)
    (h : P r.1 r.2) :
    P (have s := r; (UInt64.ofBitVec s.1, s.2)).1.toBitVec
      (have s := r; (UInt64.ofBitVec s.1, s.2)).2 := h

theorem toUInt64AnnexF_permitted (x : T) :
    ToIntAnnexFPermitted false 64 x (toUInt64AnnexF x).1.toBitVec (toUInt64AnnexF x).2 :=
  annexUInt64 _ (ToIntAnnexFPermitted false 64 x) (toUInt_permitted 64 x)

/-- **Every `C.LongDouble` computing operation gives a permitted result**:
`fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`, `fchs`, `fabs`, the `fstp`
stores to `float` and `double` and the `fld` loads from them, and the
library's `fminl`, `fmaxl`, `fmal`. -/
theorem x87_permitted (x y z : T) (f : IEEEFloat.F32) (d : IEEEFloat.F64) :
    BinPermitted .add x y (add x y) ∧ BinPermitted .sub x y (sub x y) ∧
    BinPermitted .mul x y (mul x y) ∧ BinPermitted .div x y (div x y) ∧
    BinPermitted .fmin x y (fmin x y) ∧ BinPermitted .fmax x y (fmax x y) ∧
    UnPermitted .sqrt x (sqrt x) ∧ UnPermitted .neg x (neg x) ∧
    UnPermitted .fabs x (fabs x) ∧ FmaPermitted x y z (fma x y z) ∧
    ToFloatPermitted x (toFloat x) ∧ ToDoublePermitted x (toDouble x) ∧
    OfFloatPermitted f (ofFloat f) ∧ OfDoublePermitted d (ofDouble d) :=
  ⟨add_permitted x y, sub_permitted x y, mul_permitted x y, div_permitted x y,
   fmin_permitted x y, fmax_permitted x y, sqrt_permitted x, neg_permitted x,
   fabs_permitted x, fma_permitted x y z, toFloat_permitted x, toDouble_permitted x,
   ofFloat_permitted f, ofDouble_permitted d⟩

/-- `copysignl` and the Annex F conversions to integers are permitted. -/
theorem annexF_permitted (x y : T) :
    CopysignPermitted x y (copysign x y) ∧
    ToIntAnnexFPermitted true 32 x (toInt32AnnexF x).1.toBitVec (toInt32AnnexF x).2 ∧
    ToIntAnnexFPermitted true 64 x (toInt64AnnexF x).1.toBitVec (toInt64AnnexF x).2 ∧
    ToIntAnnexFPermitted false 32 x (toUInt32AnnexF x).1.toBitVec (toUInt32AnnexF x).2 ∧
    ToIntAnnexFPermitted false 64 x (toUInt64AnnexF x).1.toBitVec (toUInt64AnnexF x).2 :=
  ⟨copysign_permitted x y, toInt32AnnexF_permitted x, toInt64AnnexF_permitted x,
   toUInt32AnnexF_permitted x, toUInt64AnnexF_permitted x⟩

/-! ## The computing operations return canonical encodings

A property of the implementation, not part of the contract: the permitted
results accept any encoding of a permitted value. -/

private theorem indefinite_isCanonical : X87.indefinite.isCanonical = true :=
  IEEEFloat.isCanonical_ofCanon _

private theorem isCanonical_ofBits (b : F80) : (Ext.ofBits b).isCanonical = b.isCanonical := by
  rw [Ext.isCanonical.eq_1, Ext.toBits_ofBits]

private theorem liftBin_isCanonical (g : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt)
    (o1 o2 : Option (Bits X87.fmt × Bool)) : (Ext.ofBits (liftBin g o1 o2)).isCanonical = true := by
  rw [isCanonical_ofBits]
  rcases o1 with _ | ⟨a, da⟩
  · exact indefinite_isCanonical
  rcases o2 with _ | ⟨b, db⟩
  · exact indefinite_isCanonical
  exact IEEEFloat.isCanonical_ofCanon _

private theorem liftUn_isCanonical (g : Bits X87.fmt → Bits X87.fmt)
    (o : Option (Bits X87.fmt × Bool)) : (Ext.ofBits (liftUn g o)).isCanonical = true := by
  rw [isCanonical_ofBits]
  rcases o with _ | ⟨a, da⟩
  · exact indefinite_isCanonical
  exact IEEEFloat.isCanonical_ofCanon _

private theorem liftTri_isCanonical (g : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt → Bits X87.fmt)
    (o1 o2 o3 : Option (Bits X87.fmt × Bool)) :
    (Ext.ofBits (liftTri g o1 o2 o3)).isCanonical = true := by
  rw [isCanonical_ofBits]
  rcases o1 with _ | ⟨a, da⟩
  · exact indefinite_isCanonical
  rcases o2 with _ | ⟨b, db⟩
  · exact indefinite_isCanonical
  rcases o3 with _ | ⟨c, dc⟩
  · exact indefinite_isCanonical
  exact IEEEFloat.isCanonical_ofCanon _

/-- **Every `C.LongDouble` computing operation returns a canonical
encoding**, on every operand encoding (an unsupported operand gives the
canonical indefinite).  `-x`, `fabsl` and `copysignl` keep the operand's
class instead. -/
theorem computing_isCanonical (x y z : T) (f : IEEEFloat.F32) (d : IEEEFloat.F64) (i : Int32)
    (l : Int64) (u : UInt32) (v : UInt64) (n : BitVec 128) :
    (add x y).isCanonical ∧ (sub x y).isCanonical ∧ (mul x y).isCanonical ∧
    (div x y).isCanonical ∧ (fmin x y).isCanonical ∧ (fmax x y).isCanonical ∧
    (sqrt x).isCanonical ∧ (fma x y z).isCanonical ∧
    (ofFloat f).isCanonical ∧ (ofDouble d).isCanonical ∧
    (ofInt32 i).isCanonical ∧ (ofInt64 l).isCanonical ∧ (ofUInt32 u).isCanonical ∧
    (ofUInt64 v).isCanonical ∧ (ofInt128 n).isCanonical ∧ (ofUInt128 n).isCanonical := by
  refine ⟨liftBin_isCanonical _ _ _, liftBin_isCanonical _ _ _, liftBin_isCanonical _ _ _,
    liftBin_isCanonical _ _ _, liftBin_isCanonical _ _ _, liftBin_isCanonical _ _ _,
    liftUn_isCanonical _ _, liftTri_isCanonical _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ofFloat_eq, isCanonical_ofBits]; exact IEEEFloat.isCanonical_ofCanon _
  · rw [ofDouble_eq, isCanonical_ofBits]; exact IEEEFloat.isCanonical_ofCanon _
  · rw [ofInt32.eq_1, Ext.ofInt32.eq_1, isCanonical_ofBits]; exact fild_isCanonical _ _
  · rw [ofInt64.eq_1, Ext.ofInt64.eq_1, isCanonical_ofBits]; exact ofInt_isCanonical _ _
  · rw [ofUInt32.eq_1, Ext.ofInt64.eq_1, isCanonical_ofBits]; exact ofInt_isCanonical _ _
  · rw [ofUInt64.eq_1, Consumer.u64ToExtWith_eq, Ext.lift_fst, isCanonical_ofBits,
      Consumer.u64ToF80With_eq]
    exact ofInt_isCanonical _ _
  · rw [ofInt128.eq_1, Ext.ofInt128.eq_1, Ext.ofInt128With.eq_1, Ext.lift_fst, isCanonical_ofBits]
    exact ofInt_isCanonical _ _
  · rw [ofUInt128.eq_1, Ext.ofUInt128.eq_1, Ext.ofUInt128With.eq_1, Ext.lift_fst,
      isCanonical_ofBits]
    exact ofInt_isCanonical _ _

/-! ## The NaN relation -/

theorem isUnsupported_eq_false_of_isNaNEnc {x : T} (h : isNaNEnc x = true) :
    isUnsupported x = false := by
  unfold isNaNEnc at h
  rw [Bool.and_eq_true] at h
  unfold isUnsupported
  rw [XBits.operand_eq]; simp [h.1]

theorem NaNRel.refl (x : T) : NaNRel x x := Or.inl rfl

theorem NaNRel.symm {x y : T} (h : NaNRel x y) : NaNRel y x := by
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr ⟨h2, h1⟩)

theorem NaNRel.trans {x y z : T} (h1 : NaNRel x y) (h2 : NaNRel y z) : NaNRel x z := by
  rcases h1 with rfl | ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · exact h2
  · rcases h2 with rfl | ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact Or.inr (Or.inl ⟨h1, h1'⟩)
    · exact Or.inr (Or.inl ⟨h1, h2'⟩)
    · rw [isUnsupported_eq_false_of_isNaNEnc h1'] at h2; cases h2
  · rcases h2 with rfl | ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact Or.inr (Or.inr ⟨h1, h1'⟩)
    · rw [isUnsupported_eq_false_of_isNaNEnc h2] at h1'; cases h1'
    · exact Or.inr (Or.inr ⟨h1, h2'⟩)

/-- An unsupported encoding is related to the unsupported encodings and to
nothing else. -/
theorem nanRel_unsupported {x y : T} (hx : isUnsupported x = true) :
    NaNRel x y ↔ isUnsupported y = true := by
  constructor
  · rintro (rfl | ⟨h1, -⟩ | ⟨-, h2⟩)
    · exact hx
    · rw [isUnsupported_eq_false_of_isNaNEnc h1] at hx; cases hx
    · exact h2
  · intro hy; exact Or.inr (Or.inr ⟨hx, hy⟩)

private theorem isNaNEnc_ofCanon (a : Bits X87.fmt) :
    isNaNEnc (Ext.ofBits (ofCanon a)) = a.isNaN := by
  unfold isNaNEnc ofCanon
  rw [Ext.toBits_ofBits, IEEEFloat.isCanonical_ofCanon, XBits.ofCanon_dropJ, Bool.true_and]

private theorem isUnsupported_ofCanon (a : Bits X87.fmt) :
    isUnsupported (Ext.ofBits (ofCanon a)) = false := by
  unfold isUnsupported ofCanon; rw [Ext.toBits_ofBits, XBits.operand_ofCanon]; rfl

/-- On canonical encodings the relation is `NaNRel` of the `J`-dropped
encodings. -/
theorem nanRel_ofCanon (a b : Bits X87.fmt) :
    NaNRel (Ext.ofBits (ofCanon a)) (Ext.ofBits (ofCanon b)) ↔ IEEEFloat.C.NaNRel a b := by
  unfold NaNRel IEEEFloat.C.NaNRel
  rw [isNaNEnc_ofCanon, isNaNEnc_ofCanon, isUnsupported_ofCanon]
  have : Ext.ofBits (ofCanon a) = Ext.ofBits (ofCanon b) ↔ a = b := by
    constructor
    · intro h
      have := congrArg (fun e : Ext => e.toBits.dropJ) h
      simp only [Ext.toBits_ofBits] at this
      unfold ofCanon at this
      rwa [XBits.ofCanon_dropJ, XBits.ofCanon_dropJ] at this
    · rintro rfl; rfl
  rw [this]
  simp

end LongDouble
end C
end X86Float
