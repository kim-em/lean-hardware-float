/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.API.Basic
public import IEEEFloat.Theory.PolicyIndependence
public import IEEEFloat.Ref.Generic
public import IEEEFloat.C.Permitted
public import IEEEFloat.Theory.PolicyBits
public import IEEEFloat.Theory.DefaultNaN

@[expose] public section

/-!
# The A64 policy: NaN rules, default NaN, reference operations and comparisons

* `nanRules_lawful`: the A64 NaN rules (for either `DN` setting) return no
  NaN result without a NaN operand, and the A64 default NaN is a NaN.  So
  the policy-independence theorems of `IEEEFloat.Theory.PolicyIndependence`
  apply to `aarch64Policy env`: `fadd_indep` and the rest state that
  replacing its NaN rules by any lawful ones (x86's, for instance) changes
  no result on non-NaN operands whose A64 result is not a NaN.  In
  particular `DN` does not affect such results (`fadd_dn_indep`, …).
* Invalid operations give the A64 default NaN (`FPDefaultNaN`, the positive
  quiet NaN `0x7FF8000000000000` / `0x7FC00000` / `0x7E00`,
  `defaultNaN_binary64` …): with no NaN operand, a NaN result of `fadd`,
  `fsub`, `fmul`, `fdiv`, `fsqrt` or `fmadd` is `defaultNaN f`, whatever
  the environment (`fadd_eq_defaultNaN` and the rest).
* The FPCR layout round-trips: `Env.ofFPCR_toFPCR`.
* Default-environment projections: under `Env.default` nothing traps, so
  every `…Env` form completes with the `…With` result and flags
  (`EnvOps.finish_default`, `F64.addEnv_default`, …), and the
  default-environment functions are the `…With` forms at `Env.default`
  (by definition).
* The generic reference operations at the A64 policy: `fadd_eq_ref` …
  `toFixed_eq_ref` give each arithmetic and conversion instruction as `IEEEFloat.Ref.* (aarch64Policy env)`
  (for `fdiv`/`fsqrt` through `nan2_none_right`/`nan1_none`).
* The comparisons are the `fcmp`/`fcmpe` NZCV read as predicates
  (`eq_fcmp`, `lt_fcmpe`, `le_fcmpe`, `unordered_fcmp`).
* Towards the C view: with `FZ`, `FZ16` and `AHP`
  clear, the A64 policy rounds as the core reference does
  (`aarch64Policy_sameRounding`), and float-to-integer with `FZ`/`FZ16`
  clear is permitted by C (`fcvtzs_permitted`, `fcvtzu_permitted`).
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
    exact Nat.pow_lt_pow_right (by decide) (by unfold Format.fracBits; have := hf.2; lia)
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

/-! ## Invalid operations give the default NaN -/

/-- The A64 default NaN of binary64: `0x7FF8000000000000`. -/
theorem defaultNaN_binary64 : defaultNaN Format.binary64 = 0x7FF8000000000000#64 := rfl
/-- The A64 default NaN of binary32: `0x7FC00000`. -/
theorem defaultNaN_binary32 : defaultNaN Format.binary32 = 0x7FC00000#32 := rfl
/-- The A64 default NaN of binary16: `0x7E00`. -/
theorem defaultNaN_binary16 : defaultNaN Format.binary16 = 0x7E00#16 := rfl

section
variable [hf : f.IsWF] (env : Env)

/-- **An invalid A64 addition gives the default NaN**: with no NaN operand, a
NaN result is `defaultNaN f` (`0x7FF8000000000000`, `0x7FC00000`), in every
environment. -/
theorem fadd_eq_defaultNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.fadd f env a b).1.isNaN = true) : (Spec.fadd f env a b).1 = defaultNaN f :=
  IEEEFloat.Spec.add_eq_defaultNaN (aarch64Policy_nan_lawful env) hf.wf ha hb h

/-- An invalid A64 subtraction gives the default NaN. -/
theorem fsub_eq_defaultNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.fsub f env a b).1.isNaN = true) : (Spec.fsub f env a b).1 = defaultNaN f :=
  IEEEFloat.Spec.sub_eq_defaultNaN (aarch64Policy_nan_lawful env) hf.wf ha hb h

/-- An invalid A64 multiplication gives the default NaN. -/
theorem fmul_eq_defaultNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.fmul f env a b).1.isNaN = true) : (Spec.fmul f env a b).1 = defaultNaN f :=
  IEEEFloat.Spec.mul_eq_defaultNaN (aarch64Policy_nan_lawful env) hf.wf ha hb h

/-- An invalid A64 division gives the default NaN. -/
theorem fdiv_eq_defaultNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (Spec.fdiv f env a b).1.isNaN = true) : (Spec.fdiv f env a b).1 = defaultNaN f :=
  IEEEFloat.Spec.div_eq_defaultNaN (aarch64Policy_nan_lawful env) hf.wf ha hb h

/-- An invalid A64 square root gives the default NaN. -/
theorem fsqrt_eq_defaultNaN {a : Bits f} (ha : a.isNaN = false)
    (h : (Spec.fsqrt f env a).1.isNaN = true) : (Spec.fsqrt f env a).1 = defaultNaN f :=
  IEEEFloat.Spec.sqrt_eq_defaultNaN (aarch64Policy_nan_lawful env) hf.wf ha h

/-- An invalid A64 fused multiply-add gives the default NaN. -/
theorem fmadd_eq_defaultNaN {n m a : Bits f} (hn : n.isNaN = false) (hm : m.isNaN = false)
    (ha : a.isNaN = false) (h : (Spec.fmadd f env n m a).1.isNaN = true) :
    (Spec.fmadd f env n m a).1 = defaultNaN f :=
  IEEEFloat.Spec.fma_eq_defaultNaN (aarch64Policy_nan_lawful env) hf.wf hn hm ha h

end

section
variable [hf : f.IsWF] (env : Env) (N : NaNRules) (hN : N.Lawful)
include hN

/-- `fadd` does not depend on the NaN rules for non-NaN operands and a
non-NaN result. -/
theorem fadd_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.fadd f env a b).1.isNaN = false) :
    IEEEFloat.Spec.add { aarch64Policy env with nan := N } f env.mode a b = Spec.fadd f env a b :=
  IEEEFloat.Spec.add_withNaN _ N (aarch64Policy_nan_lawful env) hN hf.wf a b ha hb hr

theorem fsub_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.fsub f env a b).1.isNaN = false) :
    IEEEFloat.Spec.sub { aarch64Policy env with nan := N } f env.mode a b = Spec.fsub f env a b :=
  IEEEFloat.Spec.sub_withNaN _ N (aarch64Policy_nan_lawful env) hN hf.wf a b ha hb hr

theorem fmul_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.fmul f env a b).1.isNaN = false) :
    IEEEFloat.Spec.mul { aarch64Policy env with nan := N } f env.mode a b = Spec.fmul f env a b :=
  IEEEFloat.Spec.mul_withNaN _ N (aarch64Policy_nan_lawful env) hN hf.wf a b ha hb hr

theorem fdiv_indep (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (Spec.fdiv f env a b).1.isNaN = false) :
    IEEEFloat.Spec.div { aarch64Policy env with nan := N } f env.mode a b = Spec.fdiv f env a b :=
  IEEEFloat.Spec.div_withNaN _ N (aarch64Policy_nan_lawful env) hN hf.wf a b ha hb hr

theorem fsqrt_indep (a : Bits f) (ha : a.isNaN = false)
    (hr : (Spec.fsqrt f env a).1.isNaN = false) :
    IEEEFloat.Spec.sqrt { aarch64Policy env with nan := N } f env.mode a = Spec.fsqrt f env a :=
  IEEEFloat.Spec.sqrt_withNaN _ N (aarch64Policy_nan_lawful env) hN hf.wf a ha hr

theorem fmadd_indep (n m a : Bits f) (hn : n.isNaN = false) (hm : m.isNaN = false)
    (ha : a.isNaN = false) (hr : (Spec.fmadd f env n m a).1.isNaN = false) :
    IEEEFloat.Spec.fma { aarch64Policy env with nan := N } f env.mode n m a =
      Spec.fmadd f env n m a :=
  IEEEFloat.Spec.fma_withNaN _ N (aarch64Policy_nan_lawful env) hN hf.wf n m a hn hm ha hr

end

/-- `DN` does not change `fadd` on non-NaN operands with a non-NaN result. -/
theorem fadd_dn_indep [f.IsWF] (env : Env) (a b : Bits f) (ha : a.isNaN = false)
    (hb : b.isNaN = false) (hr : (Spec.fadd f env a b).1.isNaN = false) :
    Spec.fadd f { env with dn := !env.dn } a b = Spec.fadd f env a b :=
  fadd_indep env _ (nanRules_lawful (!env.dn)) a b ha hb hr

/-- `DN` does not change `fmadd` on non-NaN operands with a non-NaN result. -/
theorem fmadd_dn_indep [f.IsWF] (env : Env) (n m a : Bits f) (hn : n.isNaN = false)
    (hm : m.isNaN = false) (ha : a.isNaN = false) (hr : (Spec.fmadd f env n m a).1.isNaN = false) :
    Spec.fmadd f { env with dn := !env.dn } n m a = Spec.fmadd f env n m a :=
  fmadd_indep env _ (nanRules_lawful (!env.dn)) n m a hn hm ha hr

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

/-! ## The generic reference operations at A64 -/

theorem selectNaN_none_isNaN {dn : Bool} {ops : List (Bits f)} (h : selectNaN dn ops = none)
    (a : Bits f) (ha : a ∈ ops) : a.isNaN = false := by
  unfold selectNaN at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  have := List.find?_eq_none.1 h2 a ha
  simpa using this

theorem nan2_none_right (env : Env) (a b : Bits f) (h : (aarch64Policy env).nan.nan2 a b = none) :
    b.isNaN = false :=
  selectNaN_none_isNaN h b (by simp)

theorem nan1_none (env : Env) (a : Bits f) (h : (aarch64Policy env).nan.nan1 a = none) :
    a.isNaN = false :=
  selectNaN_none_isNaN h a (by simp)

section
variable (env : Env)

theorem fadd_eq_ref (a b : Bits f) :
    Spec.fadd f env a b = IEEEFloat.Ref.add (aarch64Policy env) f env.mode a b :=
  (IEEEFloat.Ref.add_eq_spec _ _ _ a b).symm
theorem fsub_eq_ref (a b : Bits f) :
    Spec.fsub f env a b = IEEEFloat.Ref.sub (aarch64Policy env) f env.mode a b :=
  (IEEEFloat.Ref.sub_eq_spec _ _ _ a b).symm
theorem fmul_eq_ref (a b : Bits f) :
    Spec.fmul f env a b = IEEEFloat.Ref.mul (aarch64Policy env) f env.mode a b :=
  (IEEEFloat.Ref.mul_eq_spec _ _ _ a b).symm
theorem fdiv_eq_ref (a b : Bits f) :
    Spec.fdiv f env a b = IEEEFloat.Ref.div (aarch64Policy env) f env.mode a b :=
  (IEEEFloat.Ref.div_eq_spec _ _ _ (nan2_none_right env) a b).symm
theorem fsqrt_eq_ref (a : Bits f) :
    Spec.fsqrt f env a = IEEEFloat.Ref.sqrt (aarch64Policy env) f env.mode a :=
  (IEEEFloat.Ref.sqrt_eq_spec _ _ _ (nan1_none env) a).symm
theorem fmadd_eq_ref (n m a : Bits f) :
    Spec.fmadd f env n m a = IEEEFloat.Ref.fma (aarch64Policy env) f env.mode n m a :=
  (IEEEFloat.Ref.fma_eq_spec _ _ _ n m a).symm
theorem fcvt_eq_ref (src dst : Format) (a : Bits src) :
    Spec.fcvt env src dst a = IEEEFloat.Ref.convert (fcvtPolicy env) env.mode src dst a :=
  (IEEEFloat.Ref.convert_eq_spec _ _ src dst a).symm
theorem scvtf_eq_ref {w : Nat} (x : BitVec w) :
    Spec.scvtf f env x = IEEEFloat.Ref.ofInt (aarch64Policy env) f env.mode x.toInt :=
  (IEEEFloat.Ref.ofInt_eq_spec _ _ _ x.toInt).symm
theorem toFixed_eq_ref (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    Spec.toFixed f env rm signed w a = IEEEFloat.Ref.toInt (aarch64Policy env) f rm signed w a :=
  (IEEEFloat.Ref.toInt_eq_spec _ _ _ signed w a).symm

/-! ## The comparisons are `fcmp`/`fcmpe` read as predicates -/

theorem eq_fcmp (a b : Bits f) :
    IEEEFloat.Spec.eq (aarch64Policy env) f a b = ((Spec.fcmp f env a b).1 == 0b0110, (Spec.fcmp f env a b).2) := by
  simp only [Spec.fcmp, Spec.fpCompare, IEEEFloat.Spec.eq]
  cases (IEEEFloat.Spec.compare (aarch64Policy env) f false a b).1 <;> rfl
theorem lt_fcmpe (a b : Bits f) :
    IEEEFloat.Spec.lt (aarch64Policy env) f a b = ((Spec.fcmpe f env a b).1 == 0b1000, (Spec.fcmpe f env a b).2) := by
  simp only [Spec.fcmpe, Spec.fpCompare, IEEEFloat.Spec.lt]
  cases (IEEEFloat.Spec.compare (aarch64Policy env) f true a b).1 <;> rfl
theorem le_fcmpe (a b : Bits f) :
    IEEEFloat.Spec.le (aarch64Policy env) f a b = (((Spec.fcmpe f env a b).1 == 0b1000 || (Spec.fcmpe f env a b).1 == 0b0110),
      (Spec.fcmpe f env a b).2) := by
  simp only [Spec.fcmpe, Spec.fpCompare, IEEEFloat.Spec.le]
  cases (IEEEFloat.Spec.compare (aarch64Policy env) f true a b).1 <;> rfl
theorem unordered_fcmp (a b : Bits f) :
    IEEEFloat.Spec.unordered (aarch64Policy env) f a b = ((Spec.fcmp f env a b).1 == 0b0011, (Spec.fcmp f env a b).2) := by
  simp only [Spec.fcmp, Spec.fpCompare, IEEEFloat.Spec.unordered]
  cases (IEEEFloat.Spec.compare (aarch64Policy env) f false a b).1 <;> rfl

end

/-! ## Towards the C view -/

theorem flushInput_none (env : Env) (h : env.fz = false) (h16 : env.fz16 = false) (f : Format) :
    flushInput env f = none := by
  unfold flushInput; split <;> simp [h, h16]

theorem flushOutput_none (env : Env) (h : env.fz = false) (h16 : env.fz16 = false) (f : Format) :
    flushOutput env f = none := by
  unfold flushOutput; split <;> simp [h, h16]

/-- With `FZ`, `FZ16` and `AHP` clear, the A64 policy rounds and flushes as
the core reference policy does (its NaN rules, tininess before rounding
and exact-tiny underflow may differ). -/
theorem aarch64Policy_sameRounding (env : Env) (h : env.fz = false) (h16 : env.fz16 = false)
    (hahp : env.ahp = false) : (aarch64Policy env).SameRounding IEEEFloat.C.refPolicy where
  tininess f hf := absurd (flushOutput_none env h h16 f) hf
  flushInput := funext (flushInput_none env h h16)
  flushOutput := funext (flushOutput_none env h h16)
  convertHook := by funext rm src dst a; simp [aarch64Policy, IEEEFloat.C.refPolicy, hahp]

/-- `fcvtzs` with `FZ`/`FZ16` clear is a permitted C conversion `(T)a`. -/
theorem fcvtzs_permitted (env : Env) (h : env.fz = false) (h16 : env.fz16 = false)
    (w : Nat) (a : Bits f) :
    IEEEFloat.C.ToIntPermitted true w a (Spec.fcvtzs f env w a).1 (Spec.fcvtzs f env w a).2 :=
  IEEEFloat.C.toInt_permitted (aarch64Policy env) (flushInput_none env h h16 f)
    (fun _ _ _ => ⟨rfl, rfl⟩) true w a

/-- `fcvtzu` with `FZ`/`FZ16` clear is a permitted C conversion `(T)a`. -/
theorem fcvtzu_permitted (env : Env) (h : env.fz = false) (h16 : env.fz16 = false)
    (w : Nat) (a : Bits f) :
    IEEEFloat.C.ToIntPermitted false w a (Spec.fcvtzu f env w a).1 (Spec.fcvtzu f env w a).2 :=
  IEEEFloat.C.toInt_permitted (aarch64Policy env) (flushInput_none env h h16 f)
    (fun _ _ _ => ⟨rfl, rfl⟩) false w a

end AArch64Float
