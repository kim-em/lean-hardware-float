/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.API
public import IEEEFloat.Theory.PolicyIndependence

@[expose] public section

/-!
# First AArch64 theorems

* `nanRules_lawful`: the A64 NaN rules (for either `DN` setting) return no
  NaN result without a NaN operand, and the A64 default NaN is a NaN.  So
  the policy-independence theorems of `IEEEFloat.Theory.PolicyIndependence`
  apply to `aarch64Policy env`: `fadd_indep` and the rest state that
  replacing its NaN rules by any lawful ones (x86's, for instance) changes
  no result on non-NaN operands whose A64 result is not a NaN.  In
  particular `DN` does not affect such results (`fadd_dn_indep`, …).
* The FPCR layout round-trips: `Env.ofFPCR_toFPCR`.
* Default-environment projections: under `Env.default` nothing traps, so
  every `…Env` form completes with the `…With` result and flags
  (`EnvOps.finish_default`, `F64.addEnv_default`, …), and the
  default-environment functions are the `…With` forms at `Env.default`
  (by definition).
-/

namespace AArch64Float

open IEEEFloat

variable {f : Format}

theorem isSNaN_false_of_isNaN_false {a : Bits f} (h : a.isNaN = false) : a.isSNaN = false := by
  unfold Bits.isNaN at h; unfold Bits.isSNaN Value.isSNaN Value.cls
  cases hd : decode a <;> simp_all [Value.isNaN] <;> split <;> (try split) <;> decide

theorem selectNaN_none (dn : Bool) (ops : List (Bits f)) (h : ∀ a ∈ ops, a.isNaN = false) :
    selectNaN dn ops = none := by
  have h1 : ops.find? Bits.isSNaN = none :=
    List.find?_eq_none.2 fun a ha => by simp [isSNaN_false_of_isNaN_false (h a ha)]
  have h2 : ops.find? Bits.isNaN = none := List.find?_eq_none.2 fun a ha => by simp [h a ha]
  simp [selectNaN, h1, h2]

theorem defaultNaN_isNaN (hf : f.WF) : (defaultNaN f).isNaN = true := by
  have hq : Value.quietBit f < 2 ^ f.fracBits := by
    unfold Value.quietBit
    exact Nat.pow_lt_pow_right (by decide) (by unfold Format.fracBits; have := hf.2; omega)
  unfold defaultNaN Bits.isNaN
  rw [decode_encode (v := Value.nan false (Value.quietBit f)) ⟨Nat.two_pow_pos _, hq⟩]; rfl

/-- **The A64 NaN rules are lawful.** -/
theorem nanRules_lawful (dn : Bool) : (nanRules dn).Lawful where
  nan1_none a ha := selectNaN_none dn [a] (by simp [ha])
  nan2_none a b ha hb := selectNaN_none dn [a, b] (by simp [ha, hb])
  nan3_none x y z hx hy hz := selectNaN_none dn [z, x, y] (by simp [hx, hy, hz])
  defaultNaN_isNaN _ hf := defaultNaN_isNaN hf

theorem aarch64Policy_nan_lawful (env : Env) : (aarch64Policy env).nan.Lawful :=
  nanRules_lawful env.dn

/-! ## Policy independence at A64 -/

section
variable (hf : f.WF) (env : Env) (N : NaNRules) (hN : N.Lawful)
include hf hN

/-- `fadd` does not depend on the NaN rules for non-NaN operands and a
non-NaN result. -/
theorem fadd_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.fadd f env a b).1.isNaN = false) :
    IEEEFloat.Spec.add { aarch64Policy env with nan := N } f env.mode a b = Spec.fadd f env a b :=
  IEEEFloat.Spec.add_withNaN _ N (aarch64Policy_nan_lawful env) hN hf a b ha hb hr

theorem fsub_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.fsub f env a b).1.isNaN = false) :
    IEEEFloat.Spec.sub { aarch64Policy env with nan := N } f env.mode a b = Spec.fsub f env a b :=
  IEEEFloat.Spec.sub_withNaN _ N (aarch64Policy_nan_lawful env) hN hf a b ha hb hr

theorem fmul_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.fmul f env a b).1.isNaN = false) :
    IEEEFloat.Spec.mul { aarch64Policy env with nan := N } f env.mode a b = Spec.fmul f env a b :=
  IEEEFloat.Spec.mul_withNaN _ N (aarch64Policy_nan_lawful env) hN hf a b ha hb hr

theorem fdiv_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.fdiv f env a b).1.isNaN = false) :
    IEEEFloat.Spec.div { aarch64Policy env with nan := N } f env.mode a b = Spec.fdiv f env a b :=
  IEEEFloat.Spec.div_withNaN _ N (aarch64Policy_nan_lawful env) hN hf a b ha hb hr

theorem fsqrt_indep (a : Bits f) (ha : a.isNaN = false)
    (hr : (Spec.fsqrt f env a).1.isNaN = false) :
    IEEEFloat.Spec.sqrt { aarch64Policy env with nan := N } f env.mode a = Spec.fsqrt f env a :=
  IEEEFloat.Spec.sqrt_withNaN _ N (aarch64Policy_nan_lawful env) hN hf a ha hr

theorem fmadd_indep (n m a : Bits f) (hn : n.isNaN = false) (hm : m.isNaN = false)
    (ha : a.isNaN = false) (hr : (Spec.fmadd f env n m a).1.isNaN = false) :
    IEEEFloat.Spec.fma { aarch64Policy env with nan := N } f env.mode n m a =
      Spec.fmadd f env n m a :=
  IEEEFloat.Spec.fma_withNaN _ N (aarch64Policy_nan_lawful env) hN hf n m a hn hm ha hr

end

/-- `DN` does not change `fadd` on non-NaN operands with a non-NaN result. -/
theorem fadd_dn_indep (hf : f.WF) (env : Env) (a b : Bits f) (ha : a.isNaN = false)
    (hb : b.isNaN = false) (hr : (Spec.fadd f env a b).1.isNaN = false) :
    Spec.fadd f { env with dn := !env.dn } a b = Spec.fadd f env a b :=
  fadd_indep hf env _ (nanRules_lawful (!env.dn)) a b ha hb hr

/-- `DN` does not change `fmadd` on non-NaN operands with a non-NaN result. -/
theorem fmadd_dn_indep (hf : f.WF) (env : Env) (n m a : Bits f) (hn : n.isNaN = false)
    (hm : m.isNaN = false) (ha : a.isNaN = false) (hr : (Spec.fmadd f env n m a).1.isNaN = false) :
    Spec.fmadd f { env with dn := !env.dn } n m a = Spec.fmadd f env n m a :=
  fmadd_indep hf env _ (nanRules_lawful (!env.dn)) n m a hn hm ha hr

/-! ## The FPCR layout -/

theorem Env.ofFPCR_toFPCR (env : Env) : Env.ofFPCR env.toFPCR = env := by
  obtain ⟨r, fz, fz16, dn, ahp, ioe, dze, ofe, ufe, ixe, ide⟩ := env
  cases r <;> cases fz <;> cases fz16 <;> cases dn <;> cases ahp <;> cases ioe <;> cases dze <;>
    cases ofe <;> cases ufe <;> cases ixe <;> cases ide <;> decide +kernel

/-! ## Default-environment projections -/

theorem EnvOps.finish_default {α : Type} (impl : TrapImpl) (flushed : Bool) (r : α × Flags) :
    finish impl Env.default flushed r = .ok r.1 r.2 := by
  unfold finish enabled FlagSet.inter Env.traps Env.default
  simp [FlagSet.first]

/-- The outcome under `Env.default` is permitted exactly when it is the
untrapped result. -/
theorem Outcome.permitted_default {α : Type} (flushed : Bool) (r : α × Flags) (o : Outcome α) :
    o.Permitted Env.default flushed r ↔ o = .ok r.1 r.2 := by
  have h : FlagSet.first (enabled Env.default flushed r.2) = none := by
    unfold enabled FlagSet.inter Env.traps Env.default; simp [FlagSet.first]
  cases o with
  | ok x fl =>
    simp only [Outcome.Permitted, h, true_and, Outcome.ok.injEq]
  | trap rep fp => simp [Outcome.Permitted, h]

end AArch64Float
