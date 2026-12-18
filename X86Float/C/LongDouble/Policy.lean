/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Spec.Arith
public import X86Float.Theory.QuietNaN
public import X86Float.Theory.Policy
public import IEEEFloat.C.Conformance

open IEEEFloat

@[expose] public section

/-!
# The x87 policy against the reference, for the C view

The facts about `x87Policy` that the C contract needs
(`X86Float/C/LongDouble/Permitted.lean`), for every well-formed format:

* its NaN rules are lawful (`x87Policy_nan_lawful`) and it rounds as the
  reference does (`x87Policy_sameRounding`);
* an operation is its NaN selection when an operand is a NaN, and the SSE
  operation otherwise (`add_x87`, `sub_x87`, `mul_x87`, `div_x87`,
  `sqrt_x87`, `fma_x87`): `x87Policy` differs from `x86Policy` only in
  which NaN it returns;
* so a NaN operand gives a NaN result (`add_x87_isNaN` and the others), and
  no result is a signalling NaN (`add_x87_isSNaN` and the others).

These are stated in `X86Float.C.LongDouble` so that they do not depend on
the x87 arithmetic theory (`X86Float/X87/Theory/Arith.lean`).
-/

namespace X86Float
namespace C
namespace LongDouble

variable {f : Format}

/-! ## NaN selection -/

private theorem foldl_mem (p : Bits f → Bits f → Bool) (w : Bits f) (l : List (Bits f)) :
    l.foldl (fun w c => if p c w then c else w) w ∈ w :: l := by
  induction l generalizing w with
  | nil => exact List.mem_singleton.2 rfl
  | cons c l ih =>
    simp only [List.foldl_cons]
    split
    · exact List.mem_cons_of_mem _ (ih c)
    · rcases List.mem_cons.1 (ih w) with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- `X87.propagate` is `none` exactly when no operand is a NaN. -/
theorem propagate_eq_none_iff (ops : List (Bits f)) :
    X87.propagate ops = none ↔ ops.any Bits.isNaN = false := by
  unfold X87.propagate
  constructor
  · intro h
    cases hf : ops.filter Bits.isNaN with
    | nil =>
      have := List.filter_eq_nil_iff.1 hf
      simpa using this
    | cons n ns => rw [hf] at h; cases h
  · intro h
    have : ops.filter Bits.isNaN = [] := List.filter_eq_nil_iff.2 (by simpa using h)
    rw [this]

/-- A NaN chosen by `X87.propagate` is a quiet NaN. -/
theorem propagate_eq_some {ops : List (Bits f)} {r : Bits f × Flags} (hf : f.WF)
    (h : X87.propagate ops = some r) : r.1.isNaN = true ∧ r.1.isSNaN = false := by
  unfold X87.propagate at h
  split at h
  · cases h
  · rename_i n ns hl
    cases h
    have hm := foldl_mem (fun a b => X87.nanWins a b) n ns
    have hw : (ns.foldl (fun w c => if X87.nanWins c w then c else w) n).isNaN = true := by
      have : (ns.foldl (fun w c => if X87.nanWins c w then c else w) n) ∈ ops.filter Bits.isNaN := by
        rw [hl]; exact hm
      exact (List.mem_filter.1 this).2
    exact ⟨Bits.isNaN_quiet hf hw, Bits.isSNaN_quiet hf hw⟩

theorem propagate_none_of {ops : List (Bits f)} (h : ∀ a ∈ ops, a.isNaN = false) :
    X87.propagate ops = none :=
  (propagate_eq_none_iff ops).2 (by
    cases hc : ops.any Bits.isNaN
    · rfl
    · obtain ⟨a, ha, hn⟩ := List.any_eq_true.1 hc
      rw [h a ha] at hn; cases hn)

theorem propagate_some_of {ops : List (Bits f)} {a : Bits f} (ha : a ∈ ops) (hn : a.isNaN = true) :
    X87.propagate ops ≠ none := by
  rw [ne_eq, propagate_eq_none_iff]
  intro h
  have := List.any_eq_false.1 h a ha
  rw [hn] at this; exact this rfl

theorem nanPropagate_none_of {ops : List (Bits f)} (h : X87.propagate ops = none) :
    NaN.propagate ops = none := by
  rw [propagate_eq_none_iff] at h
  unfold NaN.propagate
  rw [List.find?_eq_none.2 (fun a ha => by simpa using List.any_eq_false.1 h a ha)]

/-! ## The policy -/

theorem x87Policy_nan_lawful : x87Policy.nan.Lawful where
  nan1_none a ha := propagate_none_of (by simpa using ha)
  nan2_none a b ha hb := propagate_none_of (by simp [ha, hb])
  nan3_none x y z hx hy hz := propagate_none_of (by simp [hx, hy, hz])
  defaultNaN_isNaN _ hf := NaN.default_isNaN hf

/-- `x87Policy` rounds and flushes as the reference does. -/
theorem x87Policy_sameRounding : x87Policy.SameRounding IEEEFloat.C.refPolicy :=
  ⟨fun _ h => absurd rfl h, rfl, rfl, rfl⟩

/-! ## The operations: NaN selection, then the SSE operation -/

variable (rm : RoundingMode)

theorem add_x87 (a b : Bits f) :
    IEEEFloat.Spec.add x87Policy f rm a b =
      match X87.propagate [a, b] with
      | some r => r
      | none => Spec.add x86Policy f rm a b := by
  cases h : X87.propagate [a, b] with
  | some r =>
    show (match X87.propagate [a, b] with | some r => r | none => _) = r
    rw [h]
  | none =>
    have h' := nanPropagate_none_of h
    show (match X87.propagate [a, b] with | some r => r | none => _) =
      (match NaN.propagate [a, b] with | some r => r | none => _)
    rw [h, h']; rfl

theorem sub_x87 (a b : Bits f) :
    IEEEFloat.Spec.sub x87Policy f rm a b =
      match X87.propagate [a, b] with
      | some r => r
      | none => Spec.sub x86Policy f rm a b := by
  cases h : X87.propagate [a, b] with
  | some r =>
    show (match X87.propagate [a, b] with | some r => r | none => _) = r
    rw [h]
  | none =>
    have h' := nanPropagate_none_of h
    show (match X87.propagate [a, b] with | some r => r | none => _) =
      (match NaN.propagate [a, b] with | some r => r | none => _)
    rw [h, h']; rfl

theorem mul_x87 (a b : Bits f) :
    IEEEFloat.Spec.mul x87Policy f rm a b =
      match X87.propagate [a, b] with
      | some r => r
      | none => Spec.mul x86Policy f rm a b := by
  cases h : X87.propagate [a, b] with
  | some r =>
    show (match X87.propagate [a, b] with | some r => r | none => _) = r
    rw [h]
  | none =>
    have h' := nanPropagate_none_of h
    show (match X87.propagate [a, b] with | some r => r | none => _) =
      (match NaN.propagate [a, b] with | some r => r | none => _)
    rw [h, h']; rfl

theorem div_x87 (a b : Bits f) :
    IEEEFloat.Spec.div x87Policy f rm a b =
      match X87.propagate [a, b] with
      | some r => r
      | none => Spec.div x86Policy f rm a b := by
  cases h : X87.propagate [a, b] with
  | some r =>
    show (match X87.propagate [a, b] with | some r => r | none => _) = r
    rw [h]
  | none =>
    have h' := nanPropagate_none_of h
    show (match X87.propagate [a, b] with | some r => r | none => _) =
      (match NaN.propagate [a, b] with | some r => r | none => _)
    rw [h, h']; rfl

theorem sqrt_x87 (a : Bits f) :
    IEEEFloat.Spec.sqrt x87Policy f rm a =
      match X87.propagate [a] with
      | some r => r
      | none => Spec.sqrt x86Policy f rm a := by
  cases h : X87.propagate [a] with
  | some r =>
    show (match X87.propagate [a] with | some r => r | none => _) = r
    rw [h]
  | none =>
    have h' := nanPropagate_none_of h
    show (match X87.propagate [a] with | some r => r | none => _) =
      (match NaN.propagate [a] with | some r => r | none => _)
    rw [h, h']; rfl

theorem fma_x87 (x y z : Bits f) :
    IEEEFloat.Spec.fma x87Policy f rm x y z =
      match X87.propagate [x, y, z] with
      | some r => r
      | none => Spec.fma x86Policy f rm x y z := by
  cases h : X87.propagate [x, y, z] with
  | some r =>
    show (match X87.propagate [x, y, z] with
      | some r => bif false && _ && _ && _ && _ then _ else r | none => _) = r
    rw [h]; rfl
  | none =>
    have h' := nanPropagate_none_of h
    show (match X87.propagate [x, y, z] with
      | some r => bif false && _ && _ && _ && _ then _ else r | none => _) =
      (match NaN.propagate [x, y, z] with
      | some r => bif false && _ && _ && _ && _ then _ else r | none => _)
    rw [h, h']; rfl

/-! ## NaN results -/

private theorem mem2 {a b : Bits f} (h : (a.isNaN || b.isNaN) = true) :
    ∃ c ∈ [a, b], c.isNaN = true := by
  cases ha : a.isNaN
  · rw [ha, Bool.false_or] at h; exact ⟨b, by simp, h⟩
  · exact ⟨a, by simp, ha⟩

private theorem mem3 {x y z : Bits f} (h : (x.isNaN || y.isNaN || z.isNaN) = true) :
    ∃ c ∈ [x, y, z], c.isNaN = true := by
  cases hx : x.isNaN
  · cases hy : y.isNaN
    · rw [hx, hy] at h; exact ⟨z, by simp, by simpa using h⟩
    · exact ⟨y, by simp, hy⟩
  · exact ⟨x, by simp, hx⟩

variable (hf : f.WF)
include hf

private theorem sel_isNaN {ops : List (Bits f)} {s : Bits f × Flags} {a : Bits f} (ha : a ∈ ops)
    (hn : a.isNaN = true) :
    (match X87.propagate ops with | some r => r | none => s).1.isNaN = true := by
  cases h : X87.propagate ops with
  | none => exact absurd h (propagate_some_of ha hn)
  | some r => exact (propagate_eq_some hf h).1

private theorem sel_isSNaN {ops : List (Bits f)} {s : Bits f × Flags} (hs : s.1.isSNaN = false) :
    (match X87.propagate ops with | some r => r | none => s).1.isSNaN = false := by
  cases h : X87.propagate ops with
  | none => exact hs
  | some r => exact (propagate_eq_some hf h).2

theorem add_x87_isNaN {a b : Bits f} (h : (a.isNaN || b.isNaN) = true) :
    (IEEEFloat.Spec.add x87Policy f rm a b).1.isNaN = true := by
  obtain ⟨c, hc, hn⟩ := mem2 h; rw [add_x87]; exact sel_isNaN hf hc hn
theorem sub_x87_isNaN {a b : Bits f} (h : (a.isNaN || b.isNaN) = true) :
    (IEEEFloat.Spec.sub x87Policy f rm a b).1.isNaN = true := by
  obtain ⟨c, hc, hn⟩ := mem2 h; rw [sub_x87]; exact sel_isNaN hf hc hn
theorem mul_x87_isNaN {a b : Bits f} (h : (a.isNaN || b.isNaN) = true) :
    (IEEEFloat.Spec.mul x87Policy f rm a b).1.isNaN = true := by
  obtain ⟨c, hc, hn⟩ := mem2 h; rw [mul_x87]; exact sel_isNaN hf hc hn
theorem div_x87_isNaN {a b : Bits f} (h : (a.isNaN || b.isNaN) = true) :
    (IEEEFloat.Spec.div x87Policy f rm a b).1.isNaN = true := by
  obtain ⟨c, hc, hn⟩ := mem2 h; rw [div_x87]; exact sel_isNaN hf hc hn
theorem sqrt_x87_isNaN {a : Bits f} (h : a.isNaN = true) :
    (IEEEFloat.Spec.sqrt x87Policy f rm a).1.isNaN = true := by
  rw [sqrt_x87]; exact sel_isNaN hf (List.mem_singleton.2 rfl) h
theorem fma_x87_isNaN {x y z : Bits f} (h : (x.isNaN || y.isNaN || z.isNaN) = true) :
    (IEEEFloat.Spec.fma x87Policy f rm x y z).1.isNaN = true := by
  obtain ⟨c, hc, hn⟩ := mem3 h; rw [fma_x87]; exact sel_isNaN hf hc hn

theorem add_x87_isSNaN (a b : Bits f) : (IEEEFloat.Spec.add x87Policy f rm a b).1.isSNaN = false := by
  rw [add_x87]; exact sel_isSNaN hf (SSE.add_isSNaN hf a b)
theorem sub_x87_isSNaN (a b : Bits f) : (IEEEFloat.Spec.sub x87Policy f rm a b).1.isSNaN = false := by
  rw [sub_x87]; exact sel_isSNaN hf (SSE.sub_isSNaN hf a b)
theorem mul_x87_isSNaN (a b : Bits f) : (IEEEFloat.Spec.mul x87Policy f rm a b).1.isSNaN = false := by
  rw [mul_x87]; exact sel_isSNaN hf (SSE.mul_isSNaN hf a b)
theorem div_x87_isSNaN (a b : Bits f) : (IEEEFloat.Spec.div x87Policy f rm a b).1.isSNaN = false := by
  rw [div_x87]; exact sel_isSNaN hf (SSE.div_isSNaN hf a b)
theorem sqrt_x87_isSNaN (a : Bits f) : (IEEEFloat.Spec.sqrt x87Policy f rm a).1.isSNaN = false := by
  rw [sqrt_x87]; exact sel_isSNaN hf (SSE.sqrt_isSNaN hf a)
theorem fma_x87_isSNaN (x y z : Bits f) :
    (IEEEFloat.Spec.fma x87Policy f rm x y z).1.isSNaN = false := by
  rw [fma_x87]; exact sel_isSNaN hf (SSE.fma_isSNaN hf x y z)

end LongDouble
end C
end X86Float
