/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.C.Permitted
public import IEEEFloat.Theory.PolicyBits

@[expose] public section

/-!
# Proving an architecture's results permitted

The C contract (`IEEEFloat/C/Permitted.lean`) compares a result with the
target-independent reference.  An evaluation `e` *agrees* with a reference
`x` (`Agree e x`) when it is a NaN exactly when `x` is and equals `x` when
it is not; a non-signalling `e` that agrees with the reference is a
permitted result (`QuietRel.of_agree`, `BinOp.permitted_of_agree` and the
rest).

For the arithmetic operations of the generic specification this reduces to
two properties of an architecture policy `P` with lawful NaN rules: it
rounds and flushes as the reference does (`P.SameRounding refPolicy`: no
flushing, no conversion hook), and a NaN operand gives a NaN result.  Then
`add_agree`, `sub_agree`, `mul_agree`, `div_agree`, `sqrt_agree`,
`fma_agree` and `convert_agree` give the agreement, from the bit-level
policy independence of `IEEEFloat/Theory/PolicyBits.lean`.
-/

namespace IEEEFloat
namespace C

variable {f : Format}

/-- `e` agrees with the reference `x`: a NaN exactly when `x` is, and equal
to `x` when `x` is not a NaN. -/
def Agree (e x : Bits f) : Prop := e.isNaN = x.isNaN ∧ (x.isNaN = false → e = x)

theorem Agree.refl (x : Bits f) : Agree x x := ⟨rfl, fun _ => rfl⟩

/-- Agreement from equality in each direction where the other side is not a NaN. -/
theorem Agree.of_eq {e x : Bits f} (h1 : e.isNaN = false → x = e) (h2 : x.isNaN = false → e = x) :
    Agree e x := by
  refine ⟨?_, h2⟩
  cases he : e.isNaN <;> cases hx : x.isNaN
  · rfl
  · have := h1 he; rw [this] at hx; rw [he] at hx; cases hx
  · have := h2 hx; rw [this] at he; rw [hx] at he; cases he
  · rfl

/-- Agreement when both sides are NaNs. -/
theorem Agree.of_isNaN {e x : Bits f} (he : e.isNaN = true) (hx : x.isNaN = true) : Agree e x :=
  ⟨he.trans hx.symm, fun h => by rw [hx] at h; cases h⟩

theorem QuietRel.of_agree' {r e x : Bits f} (h : QuietRel r e) (ha : Agree e x) : QuietRel r x :=
  QuietRel.of_agree h ha.1 ha.2

/-! ## Permitted evaluations -/

/-- An evaluation of the binary operations is permitted if it never returns
a signalling NaN, returns an operand for an `fmin`/`fmax` zero tie, and
otherwise agrees with the reference on non-signalling operands. -/
theorem BinOp.permitted_of_agree {eval : BinOp → Bits f → Bits f → Bits f}
    (hs : ∀ op a b, (eval op a b).isSNaN = false)
    (hz : ∀ op a b, op.zeroTie a b = true → eval op a b = a ∨ eval op a b = b)
    (ha : ∀ op a b, (a.isSNaN || b.isSNaN) = false → op.zeroTie a b = false →
      Agree (eval op a b) (BinOp.ref f op a b))
    (op : BinOp) (a b : Bits f) : BinOp.Permitted op a b (eval op a b) := by
  unfold BinOp.Permitted BinOp.PermittedBy
  split
  · trivial
  rename_i h1
  split
  · exact hz op a b ‹_›
  rename_i h2
  exact QuietRel.of_agree' (QuietRel.of_not_isSNaN (hs op a b))
    (ha op a b (by simpa using h1) (by simpa using h2))

theorem UnOp.permitted_of_agree {eval : UnOp → Bits f → Bits f}
    (hs : ∀ op a, op.isExact = false → (eval op a).isSNaN = false)
    (hx : ∀ op a, op.isExact = true → eval op a = UnOp.ref f op a)
    (ha : ∀ op a, op.isExact = false → a.isSNaN = false → Agree (eval op a) (UnOp.ref f op a))
    (op : UnOp) (a : Bits f) : UnOp.Permitted op a (eval op a) := by
  unfold UnOp.Permitted UnOp.PermittedBy
  split
  · exact hx op a ‹_›
  rename_i h2
  have h2' : op.isExact = false := by simpa using h2
  split
  · trivial
  rename_i h1
  exact QuietRel.of_agree' (QuietRel.of_not_isSNaN (hs op a h2')) (ha op a h2' (by simpa using h1))

theorem fmaPermitted_of_agree {e : Bits f} {x y z : Bits f} (hs : e.isSNaN = false)
    (ha : (x.isSNaN || y.isSNaN || z.isSNaN) = false → Agree e (fmaRef f x y z)) :
    FmaPermitted x y z e := by
  unfold FmaPermitted FmaPermittedBy
  split
  · trivial
  · rename_i h
    exact QuietRel.of_agree' (QuietRel.of_not_isSNaN hs) (ha (Bool.eq_false_iff.mpr h))

theorem convertPermitted_of_agree {src dst : Format} {a : Bits src} {e : Bits dst}
    (hs : src ≠ dst → a.isSNaN = false → e.isSNaN = false) (hself : ∀ h : src = dst, e = h ▸ a)
    (ha : src ≠ dst → a.isSNaN = false → Agree e (convertRef src dst a)) :
    ConvertPermitted src dst a e := by
  unfold ConvertPermitted ConvertPermittedBy
  split
  · exact hself ‹_›
  rename_i hne
  split
  · trivial
  rename_i h1
  have h1' : a.isSNaN = false := by simpa using h1
  exact QuietRel.of_agree' (QuietRel.of_not_isSNaN (hs hne h1')) (ha hne h1')

/-! ## The reference on NaN operands -/

section
variable (hf : f.WF) (rm : RoundingMode)
include hf

theorem ref_add_isNaN {a b : Bits f} (h : (a.isNaN || b.isNaN) = true) :
    (Spec.add refPolicy f rm a b).1.isNaN = true := by
  simp only [Spec.add, Policy.unpack2, refPolicy, refNaN, h, ite_true]
  exact refQNaN_isNaN hf _

theorem ref_sub_isNaN {a b : Bits f} (h : (a.isNaN || b.isNaN) = true) :
    (Spec.sub refPolicy f rm a b).1.isNaN = true := by
  simp only [Spec.sub, Policy.unpack2, refPolicy, refNaN, h, ite_true]
  exact refQNaN_isNaN hf _

theorem ref_mul_isNaN {a b : Bits f} (h : (a.isNaN || b.isNaN) = true) :
    (Spec.mul refPolicy f rm a b).1.isNaN = true := by
  simp only [Spec.mul, Policy.unpack2, refPolicy, refNaN, h, ite_true]
  exact refQNaN_isNaN hf _

theorem ref_div_isNaN {a b : Bits f} (h : (a.isNaN || b.isNaN) = true) :
    (Spec.div refPolicy f rm a b).1.isNaN = true := by
  simp only [Spec.div, Policy.unpack2, refPolicy, refNaN, h, ite_true]
  exact refQNaN_isNaN hf _

theorem ref_sqrt_isNaN {a : Bits f} (h : a.isNaN = true) :
    (Spec.sqrt refPolicy f rm a).1.isNaN = true := by
  simp only [Spec.sqrt, Policy.unpack1, refPolicy, refNaN, h, ite_true]
  exact refQNaN_isNaN hf _

theorem ref_fma_isNaN {x y z : Bits f} (h : (x.isNaN || y.isNaN || z.isNaN) = true) :
    (Spec.fma refPolicy f rm x y z).1.isNaN = true := by
  simp only [Spec.fma, Policy.unpack3, refPolicy, refNaN, h, ite_true, Bool.false_and, Bool.cond_false]
  exact refQNaN_isNaN hf _

end

theorem ref_convert_isNaN {src dst : Format} (hdst : dst.WF) (rm : RoundingMode) {a : Bits src}
    (h : a.isNaN = true) : (Spec.convert refPolicy rm src dst a).1.isNaN = true := by
  have : ∃ s m, decode a = .nan s m := by
    unfold Bits.isNaN at h
    cases hd : decode a <;> simp_all [Value.isNaN]
  obtain ⟨s, m, hd⟩ := this
  simp only [Spec.convert, Policy.unpack1, refPolicy, hd]
  exact refQNaN_isNaN hdst _

/-! ## Architecture policies -/

section
variable {P : Policy} (hP : P.nan.Lawful) (hR : P.SameRounding refPolicy) (hf : f.WF)
  (rm : RoundingMode)
include hP hR hf


/-- `P`'s addition agrees with the reference's, if a NaN operand gives `P` a NaN. -/
theorem add_agree (a b : Bits f) (hnan : (a.isNaN || b.isNaN) = true →
      (Spec.add P f rm a b).1.isNaN = true) :
    Agree (Spec.add P f rm a b).1 (Spec.add refPolicy f rm a b).1 := by
  cases hab : (a.isNaN || b.isNaN)
  · simp only [Bool.or_eq_false_iff] at hab
    exact Agree.of_eq (fun he => Spec.add_bits hR hP refNaN_lawful hf a b hab.1 hab.2 he)
      (fun hx => Spec.add_bits hR.symm refNaN_lawful hP hf a b hab.1 hab.2 hx)
  · exact Agree.of_isNaN (hnan hab) (ref_add_isNaN hf rm hab)

theorem sub_agree (a b : Bits f) (hnan : (a.isNaN || b.isNaN) = true →
      (Spec.sub P f rm a b).1.isNaN = true) :
    Agree (Spec.sub P f rm a b).1 (Spec.sub refPolicy f rm a b).1 := by
  cases hab : (a.isNaN || b.isNaN)
  · simp only [Bool.or_eq_false_iff] at hab
    exact Agree.of_eq (fun he => Spec.sub_bits hR hP refNaN_lawful hf a b hab.1 hab.2 he)
      (fun hx => Spec.sub_bits hR.symm refNaN_lawful hP hf a b hab.1 hab.2 hx)
  · exact Agree.of_isNaN (hnan hab) (ref_sub_isNaN hf rm hab)

theorem mul_agree (a b : Bits f) (hnan : (a.isNaN || b.isNaN) = true →
      (Spec.mul P f rm a b).1.isNaN = true) :
    Agree (Spec.mul P f rm a b).1 (Spec.mul refPolicy f rm a b).1 := by
  cases hab : (a.isNaN || b.isNaN)
  · simp only [Bool.or_eq_false_iff] at hab
    exact Agree.of_eq (fun he => Spec.mul_bits hR hP refNaN_lawful hf a b hab.1 hab.2 he)
      (fun hx => Spec.mul_bits hR.symm refNaN_lawful hP hf a b hab.1 hab.2 hx)
  · exact Agree.of_isNaN (hnan hab) (ref_mul_isNaN hf rm hab)

theorem div_agree (a b : Bits f) (hnan : (a.isNaN || b.isNaN) = true →
      (Spec.div P f rm a b).1.isNaN = true) :
    Agree (Spec.div P f rm a b).1 (Spec.div refPolicy f rm a b).1 := by
  cases hab : (a.isNaN || b.isNaN)
  · simp only [Bool.or_eq_false_iff] at hab
    exact Agree.of_eq (fun he => Spec.div_bits hR hP refNaN_lawful hf a b hab.1 hab.2 he)
      (fun hx => Spec.div_bits hR.symm refNaN_lawful hP hf a b hab.1 hab.2 hx)
  · exact Agree.of_isNaN (hnan hab) (ref_div_isNaN hf rm hab)

theorem sqrt_agree (a : Bits f) (hnan : a.isNaN = true → (Spec.sqrt P f rm a).1.isNaN = true) :
    Agree (Spec.sqrt P f rm a).1 (Spec.sqrt refPolicy f rm a).1 := by
  cases ha : a.isNaN
  · exact Agree.of_eq (fun he => Spec.sqrt_bits hR hP refNaN_lawful hf a ha he)
      (fun hx => Spec.sqrt_bits hR.symm refNaN_lawful hP hf a ha hx)
  · exact Agree.of_isNaN (hnan ha) (ref_sqrt_isNaN hf rm ha)

theorem fma_agree (x y z : Bits f) (hnan : (x.isNaN || y.isNaN || z.isNaN) = true →
      (Spec.fma P f rm x y z).1.isNaN = true) :
    Agree (Spec.fma P f rm x y z).1 (Spec.fma refPolicy f rm x y z).1 := by
  cases h : (x.isNaN || y.isNaN || z.isNaN)
  · simp only [Bool.or_eq_false_iff] at h
    exact Agree.of_eq (fun he => Spec.fma_bits hR hP refNaN_lawful hf x y z h.1.1 h.1.2 h.2 he)
      (fun hx => Spec.fma_bits hR.symm refNaN_lawful hP hf x y z h.1.1 h.1.2 h.2 hx)
  · exact Agree.of_isNaN (hnan h) (ref_fma_isNaN hf rm h)

end

/-- `P`'s conversion agrees with the reference's, if a NaN operand gives a NaN. -/
theorem convert_agree {P : Policy} (hR : P.SameRounding refPolicy) {src dst : Format}
    (hsrc : src.WF) (hdst : dst.WF) (rm : RoundingMode) (a : Bits src)
    (hnan : a.isNaN = true → (Spec.convert P rm src dst a).1.isNaN = true) :
    Agree (Spec.convert P rm src dst a).1 (Spec.convert refPolicy rm src dst a).1 := by
  cases ha : a.isNaN
  · exact Agree.of_eq (fun _ => Spec.convert_bits hR hsrc a ha)
      (fun _ => Spec.convert_bits hR.symm hsrc a ha)
  · exact Agree.of_isNaN (hnan ha) (ref_convert_isNaN hdst rm ha)

end C
end IEEEFloat
