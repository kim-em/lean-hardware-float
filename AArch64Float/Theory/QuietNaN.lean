/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Theory.Policy
public import IEEEFloat.Theory.Characterisation
public import IEEEFloat.Theory.Tininess

@[expose] public section

/-!
# A64 NaN results are quiet, and a NaN operand gives a NaN

The facts about NaNs that the C view of `AArch64Float/C/Permitted.lean`
needs, in **every** FPCR setting (the arithmetic does not use the conversion
hook, so `AHP` plays no part there):

* `selectNaN_isQNaN`, `defaultNaN_isQNaN`, `convertNaN_isQNaN`: every NaN
  the A64 NaN rules produce (`FPProcessNaN`, `FPDefaultNaN`,
  `FPConvertNaN`) is a *quiet* NaN (IEEE 754-2019 §6.2, the quiet bit is the
  most significant fraction bit; DDI 0487 `FPProcessNaN` sets it), with `DN`
  set or not;
* `add_isSNaN` … `fma_isSNaN`, `minMax_isSNaN`, `minMaxNum_isSNaN`: no
  arithmetic instruction (`fadd fsub fmul fdiv fsqrt fmadd fmin fmax fminnm
  fmaxnm`) returns a signalling NaN; `convert_isSNaN` the same for `fcvt`
  with `AHP` clear (under `AHP` a conversion to half writes the
  alternative format, whose exponent field 31 is finite, so the bits can
  read as an IEEE signalling NaN);
* `add_isNaN` … `fma_isNaN`, `convert_isNaN`: a NaN operand gives a NaN
  result (input flushing never changes a NaN; for `fcvt`, with `AHP`
  clear).

These are the hypotheses of the core conformance lemmas
(`IEEEFloat.C.add_agree`, …, `IEEEFloat.C.permitted_of_agree`).
-/

namespace AArch64Float
namespace C
open IEEEFloat.C

open IEEEFloat

variable {f : Format}

/-! ## Bits -/

theorem testBit_frac (b : Bits f) (i : Nat) :
    b.frac.testBit i = (decide (i < f.fracBits) && b.getLsbD i) := by
  unfold Bits.frac; rw [Nat.testBit_mod_two_pow, BitVec.testBit_toNat]

theorem testBit_bexp (b : Bits f) (i : Nat) :
    b.bexp.testBit i = (decide (i < f.e) && b.getLsbD (i + f.fracBits)) := by
  unfold Bits.bexp; rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]

theorem getLsbD_quietMask (hf : f.WF) (i : Nat) :
    (Bits.quietMask f).getLsbD i = decide (i = f.fracBits - 1) := by
  unfold Bits.quietMask Value.quietBit
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  unfold Format.width Format.fracBits at *
  have := hf.2
  by_cases h : i = f.p - 1 - 1
  · subst h; simp; lia
  · simp [h]; lia

theorem frac_quiet (hf : f.WF) (b : Bits f) : (Bits.quiet b).frac = b.frac ||| Value.quietBit f := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_frac, Nat.testBit_or, testBit_frac, Bits.quiet, BitVec.getLsbD_or, getLsbD_quietMask hf,
    Value.quietBit, Nat.testBit_two_pow]
  have := hf.2
  unfold Format.fracBits at *
  by_cases h : i = f.p - 1 - 1
  · subst h; simp; lia
  · simp [h]; grind

theorem bexp_quiet (hf : f.WF) (b : Bits f) : (Bits.quiet b).bexp = b.bexp := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_bexp, testBit_bexp, Bits.quiet, BitVec.getLsbD_or, getLsbD_quietMask hf]
  have : ¬ (i + f.fracBits = f.fracBits - 1) := by have := hf.2; unfold Format.fracBits; lia
  simp [this]

theorem quietBit_pos (f : Format) : 0 < Value.quietBit f := Nat.two_pow_pos _

theorem quietBit_lt (hf : f.WF) : Value.quietBit f < 2 ^ f.fracBits := by
  unfold Value.quietBit
  exact Nat.pow_lt_pow_right (by decide) (by unfold Format.fracBits; have := hf.2; lia)

/-- The quiet bit is set in `m ||| quietBit`. -/
theorem quietBit_or_self (f : Format) (m : Nat) :
    (m ||| Value.quietBit f) / Value.quietBit f % 2 = 1 := by
  have := (Nat.testBit_eq_decide_div_mod_eq (i := f.fracBits - 1)
    (x := m ||| Value.quietBit f)).symm
  rw [Nat.testBit_or, Value.quietBit, Nat.testBit_two_pow] at this
  unfold Value.quietBit
  simpa using this

theorem isNaN_of_isQNaN {a : Bits f} (h : a.isQNaN = true) : a.isNaN = true :=
  (Bits.isNaN_iff a).2 ⟨((Bits.isQNaN_iff a).1 h).1, ((Bits.isQNaN_iff a).1 h).2.1⟩

theorem isNaN_of_isSNaN {a : Bits f} (h : a.isSNaN = true) : a.isNaN = true :=
  (Bits.isNaN_iff a).2 ⟨((Bits.isSNaN_iff a).1 h).1, ((Bits.isSNaN_iff a).1 h).2.1⟩

theorem isSNaN_of_isQNaN {a : Bits f} (h : a.isQNaN = true) : a.isSNaN = false := by
  cases hs : a.isSNaN
  · rfl
  · have := ((Bits.isQNaN_iff a).1 h).2.2
    rw [((Bits.isSNaN_iff a).1 hs).2.2] at this; cases this

theorem isQNaN_of_not_isSNaN {a : Bits f} (hn : a.isNaN = true) (hs : a.isSNaN = false) :
    a.isQNaN = true := by
  obtain ⟨h1, h2⟩ := (Bits.isNaN_iff a).1 hn
  refine (Bits.isQNaN_iff a).2 ⟨h1, h2, ?_⟩
  have h3 : a.frac / Value.quietBit f % 2 ≠ 0 := fun h => by
    have := (Bits.isSNaN_iff a).2 ⟨h1, h2, h⟩; rw [hs] at this; cases this
  lia

/-- Quieting a NaN gives a quiet NaN. -/
theorem quiet_isQNaN (hf : f.WF) {a : Bits f} (ha : a.isNaN = true) : (Bits.quiet a).isQNaN = true := by
  obtain ⟨h1, _⟩ := (Bits.isNaN_iff a).1 ha
  refine (Bits.isQNaN_iff _).2 ⟨by rw [bexp_quiet hf, h1], ?_, ?_⟩
  · rw [frac_quiet hf]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (quietBit_pos f) Nat.right_le_or)
  · rw [frac_quiet hf]; exact quietBit_or_self f _

/-! ## Encodings of values -/

theorem isSNaN_encode {v : Value f} (hv : v.Valid) (hn : v.isNaN = false) :
    (encode v).isSNaN = false := by
  unfold Bits.isSNaN; rw [decode_encode hv]
  cases v with
  | nan _ _ => cases hn
  | inf _ => rfl
  | finite _ _ _ => simp only [Value.isSNaN, Value.cls]; split <;> (try split) <;> rfl

theorem isNaN_encode {v : Value f} (hv : v.Valid) (hn : v.isNaN = false) :
    (encode v).isNaN = false := by
  unfold Bits.isNaN; rw [decode_encode hv]; exact hn

/-- The quiet NaN of sign `s` and fraction `m ||| quietBit` (for `m` a fraction). -/
theorem encode_nan_isQNaN (hf : f.WF) (s : Bool) {m : Nat} (hm : m < 2 ^ f.fracBits) :
    (encode (Value.nan s (m ||| Value.quietBit f)) : Bits f).isQNaN = true := by
  have hv : (Value.nan s (m ||| Value.quietBit f) : Value f).Valid :=
    ⟨Nat.lt_of_lt_of_le (quietBit_pos f) Nat.right_le_or, Nat.or_lt_two_pow hm (quietBit_lt hf)⟩
  unfold Bits.isQNaN; rw [decode_encode hv]
  simp [Value.isQNaN, Value.cls, quietBit_or_self]

theorem zero_valid (hf : f.WF) (s : Bool) : (Value.zero s : Value f).Valid := by
  refine ⟨?_, Nat.two_pow_pos _⟩
  have := Bits.zero_ne_maxBExp (f := f) (by have := hf.1; lia)
  lia

theorem inf_isSNaN (s : Bool) : (IEEEFloat.Spec.inf f s).isSNaN = false :=
  isSNaN_encode (v := .inf s) trivial rfl

theorem inf_isNaN (s : Bool) : (IEEEFloat.Spec.inf f s).isNaN = false :=
  isNaN_encode (v := .inf s) trivial rfl

theorem zero_isSNaN (hf : f.WF) (s : Bool) : (IEEEFloat.Spec.zero f s).isSNaN = false :=
  isSNaN_encode (zero_valid hf s) rfl

theorem encode_inf_isSNaN (s : Bool) : (encode (Value.inf s) : Bits f).isSNaN = false :=
  inf_isSNaN s

theorem encode_zero_isSNaN (hf : f.WF) (s : Bool) : (encode (Value.zero s) : Bits f).isSNaN = false :=
  zero_isSNaN hf s

/-! ## The A64 NaN rules give quiet NaNs -/

/-- The A64 default NaN is a quiet NaN. -/
theorem defaultNaN_isQNaN (hf : f.WF) : (defaultNaN f).isQNaN = true := by
  have h := encode_nan_isQNaN (f := f) hf false (m := 0) (Nat.two_pow_pos _)
  rwa [Nat.zero_or] at h

/-- `FPProcessNaN` of a NaN is a quiet NaN (`DN` set or not). -/
theorem processNaN_isQNaN (hf : f.WF) (dn : Bool) {a : Bits f} (ha : a.isNaN = true) :
    (processNaN dn a).isQNaN = true := by
  unfold processNaN; cases dn
  · exact quiet_isQNaN hf ha
  · exact defaultNaN_isQNaN hf

/-- **Every NaN chosen by A64 NaN selection is a quiet NaN.** -/
theorem selectNaN_isQNaN (hf : f.WF) {dn : Bool} {ops : List (Bits f)} {r : Bits f × Flags}
    (h : selectNaN dn ops = some r) : r.1.isQNaN = true := by
  unfold selectNaN at h
  split at h
  · rename_i n hn
    cases h
    exact processNaN_isQNaN hf dn (isNaN_of_isSNaN (List.find?_some hn))
  · split at h
    · rename_i n _ hn
      cases h
      exact processNaN_isQNaN hf dn (List.find?_some hn)
    · cases h

/-- A64 NaN selection finds a NaN whenever an operand is one. -/
theorem selectNaN_isSome {dn : Bool} {ops : List (Bits f)} {a : Bits f} (ha : a ∈ ops)
    (hn : a.isNaN = true) : ∃ r, selectNaN dn ops = some r := by
  unfold selectNaN
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · rename_i h
      have := List.find?_eq_none.1 h a ha
      simp [hn] at this

theorem frac_lt (a : Bits f) : a.frac < 2 ^ f.fracBits := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- **`FPConvertNaN` gives a quiet NaN** (also under `DN`). -/
theorem convertNaN_isQNaN {src dst : Format} (hdst : dst.WF) (dn : Bool) (a : Bits src) :
    (convertNaN dn src dst a).1.isQNaN = true := by
  unfold convertNaN
  cases dn
  · simp only [Bool.cond_false]
    apply encode_nan_isQNaN hdst
    have hm := frac_lt a
    split
    · rename_i h
      calc a.frac * 2 ^ (dst.fracBits - src.fracBits)
          < 2 ^ src.fracBits * 2 ^ (dst.fracBits - src.fracBits) :=
            Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
        _ = 2 ^ dst.fracBits := by rw [← Nat.pow_add]; congr 1; lia
    · rename_i h
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by lia))
  · exact defaultNaN_isQNaN hdst

theorem nan1_eq (env : Env) (a : Bits f) : (aarch64Policy env).nan.nan1 a = selectNaN env.dn [a] := rfl
theorem nan2_eq (env : Env) (a b : Bits f) :
    (aarch64Policy env).nan.nan2 a b = selectNaN env.dn [a, b] := rfl
theorem nan3_eq (env : Env) (x y z : Bits f) :
    (aarch64Policy env).nan.nan3 x y z = selectNaN env.dn [z, x, y] := rfl
theorem defaultNaN_eq (env : Env) (f : Format) : (aarch64Policy env).nan.defaultNaN f = defaultNaN f :=
  rfl

/-! ## Rounded results are numbers -/

theorem policy_round_valid (P : Policy) (hf : f.WF) (rm : RoundingMode) (q : Rat) :
    (P.round f rm q).1.Valid ∧ (P.round f rm q).1.isNaN = false := by
  have h1 := round_valid hf rm q
  have h2 := round_not_nan hf rm q
  unfold Policy.round
  split
  · simp only
    cases P.exactTinyUnderflow && P.isTiny f rm q <;>
      simp only [Bool.cond_false, Bool.cond_true, IEEEFloat.roundWith_fst] <;> exact ⟨h1, h2⟩
  · split
    · exact ⟨zero_valid hf _, rfl⟩
    · rw [IEEEFloat.roundWith_fst]; exact ⟨h1, h2⟩

/-- `Policy.finite` never gives a NaN (and so no signalling NaN). -/
theorem policy_finite (P : Policy) (hf : f.WF) (rm : RoundingMode) (q : Rat) (zs : Bool) :
    (P.finite f rm q zs).1.isNaN = false ∧ (P.finite f rm q zs).1.isSNaN = false := by
  unfold Policy.finite
  split
  · exact ⟨isNaN_encode (zero_valid hf zs) rfl, isSNaN_encode (zero_valid hf zs) rfl⟩
  · unfold Policy.roundBits
    obtain ⟨h1, h2⟩ := policy_round_valid P hf rm q
    exact ⟨isNaN_encode h1 h2, isSNaN_encode h1 h2⟩

/-! ## Unpacking keeps NaNs -/

theorem flushIn_of_isNaN (fl : Flags) {a : Bits f} (ha : a.isNaN = true) : flushIn fl a = (a, {}) := by
  have : a.isSubnormal = false := by
    unfold Bits.isNaN at ha; unfold Bits.isSubnormal
    cases hd : decode a <;> simp_all [Value.isNaN, Value.isSubnormal, Value.cls]
    split <;> simp
  simp [flushIn, this]

/-- A property of every continuation result holds of the unpacked result. -/
theorem unpack1_prop {α : Type} (P : Policy) (Q : α → Prop) (a : Bits f) (k : Bits f → α × Flags)
    (h : ∀ a', (a.isNaN = true → a' = a) → Q (k a').1) : Q (P.unpack1 a k).1 := by
  unfold Policy.unpack1
  split
  · exact h a (fun _ => rfl)
  · simp only
    exact h _ (fun ha => by rw [flushIn_of_isNaN _ ha])

theorem unpack2_prop {α : Type} (P : Policy) (Q : α → Prop) (a b : Bits f)
    (k : Bits f → Bits f → α × Flags)
    (h : ∀ a' b', (a.isNaN = true → a' = a) → (b.isNaN = true → b' = b) → Q (k a' b').1) :
    Q (P.unpack2 a b k).1 := by
  unfold Policy.unpack2
  split
  · exact h a b (fun _ => rfl) (fun _ => rfl)
  · simp only
    exact h _ _ (fun ha => by rw [flushIn_of_isNaN _ ha]) (fun hb => by rw [flushIn_of_isNaN _ hb])

theorem unpack3_prop {α : Type} (P : Policy) (Q : α → Prop) (x y z : Bits f)
    (k : Bits f → Bits f → Bits f → α × Flags)
    (h : ∀ x' y' z', (x.isNaN = true → x' = x) → (y.isNaN = true → y' = y) →
      (z.isNaN = true → z' = z) → Q (k x' y' z').1) :
    Q (P.unpack3 x y z k).1 := by
  unfold Policy.unpack3
  split
  · exact h x y z (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · simp only
    exact h _ _ _ (fun hx => by rw [flushIn_of_isNaN _ hx]) (fun hy => by rw [flushIn_of_isNaN _ hy])
      (fun hz => by rw [flushIn_of_isNaN _ hz])

/-! ## No A64 arithmetic result is a signalling NaN -/

theorem invalid_isSNaN (hf : f.WF) (env : Env) : ((aarch64Policy env).invalid f).1.isSNaN = false :=
  isSNaN_of_isQNaN (defaultNaN_isQNaN hf)

/-- Close one row of an operation's case split: an infinity, a zero, the
default NaN, an operand that is not a NaN, or a rounded result. -/
local macro "snan_row" : tactic => `(tactic| ((try dsimp only); first
  | with_reducible exact inf_isSNaN _
  | with_reducible exact zero_isSNaN ‹_› _
  | with_reducible exact invalid_isSNaN ‹_› _
  | with_reducible exact (policy_finite _ ‹_› _ _ _).2
  | (rename_i heq; have h' := congrArg Prod.fst heq; dsimp only at h'; rw [← h'];
     with_reducible exact (policy_finite _ ‹_› _ _ _).2)))

theorem isSNaN_of_decode_isZero {a : Bits f} (h : (decode a).isZero = true) : a.isSNaN = false := by
  unfold Bits.isSNaN; unfold Value.isZero at h
  generalize decode a = v at *
  cases v with
  | finite s be m =>
    simp only [Value.isSNaN, Value.cls] at *; split at h <;> (try split at h) <;> simp_all
  | inf _ => simp [Value.cls] at h
  | nan _ _ => simp only [Value.cls] at *; split at h <;> simp_all

theorem cond_prop {α : Sort _} (Q : α → Prop) (c : Bool) {x y : α} (hx : Q x) (hy : Q y) :
    Q (bif c then x else y) := by
  cases c <;> assumption

theorem roundBits_isSNaN (hf : f.WF) (rm : RoundingMode) (q : Rat) :
    (roundBits f rm q).1.isSNaN = false :=
  isSNaN_encode (round_valid hf rm q) (round_not_nan hf rm q)

theorem sqrtPosWith_isSNaN (hf : f.WF) (t : Tininess) (rm : RoundingMode) (x : Rat) :
    (IEEEFloat.Spec.sqrtPosWith t f rm x).1.isSNaN = false := by
  unfold IEEEFloat.Spec.sqrtPosWith
  exact roundBits_isSNaN hf rm _

theorem sqrtPosP_isSNaN (hf : f.WF) (P : Policy) (rm : RoundingMode) (x : Rat) :
    (IEEEFloat.Spec.sqrtPosP P f rm x).1.isSNaN = false := by
  unfold IEEEFloat.Spec.sqrtPosP
  split
  · exact cond_prop (fun r : Bits f × Flags => r.1.isSNaN = false) _
      (sqrtPosWith_isSNaN hf P.tininess rm x) (sqrtPosWith_isSNaN hf P.tininess rm x)
  · split
    · exact zero_isSNaN hf false
    · exact sqrtPosWith_isSNaN hf P.tininess rm x

section
variable (hf : f.WF) (env : Env) (rm : RoundingMode)
include hf

theorem add_isSNaN (a b : Bits f) :
    (IEEEFloat.Spec.add (aarch64Policy env) f rm a b).1.isSNaN = false := by
  unfold IEEEFloat.Spec.add
  refine unpack2_prop _ (fun r : Bits f => r.isSNaN = false) a b _ (fun a b _ _ => ?_)
  split
  · rename_i r h; exact isSNaN_of_isQNaN (selectNaN_isQNaN hf h)
  · repeat' split
    all_goals snan_row

theorem sub_isSNaN (a b : Bits f) :
    (IEEEFloat.Spec.sub (aarch64Policy env) f rm a b).1.isSNaN = false := by
  unfold IEEEFloat.Spec.sub
  refine unpack2_prop _ (fun r : Bits f => r.isSNaN = false) a b _ (fun a b _ _ => ?_)
  split
  · rename_i r h; exact isSNaN_of_isQNaN (selectNaN_isQNaN hf h)
  · repeat' split
    all_goals snan_row

theorem mul_isSNaN (a b : Bits f) :
    (IEEEFloat.Spec.mul (aarch64Policy env) f rm a b).1.isSNaN = false := by
  unfold IEEEFloat.Spec.mul
  refine unpack2_prop _ (fun r : Bits f => r.isSNaN = false) a b _ (fun a b _ _ => ?_)
  split
  · rename_i r h; exact isSNaN_of_isQNaN (selectNaN_isQNaN hf h)
  · repeat' split
    all_goals snan_row

theorem div_isSNaN (a b : Bits f) :
    (IEEEFloat.Spec.div (aarch64Policy env) f rm a b).1.isSNaN = false := by
  unfold IEEEFloat.Spec.div
  refine unpack2_prop _ (fun r : Bits f => r.isSNaN = false) a b _ (fun a b _ _ => ?_)
  split
  · rename_i r h; exact isSNaN_of_isQNaN (selectNaN_isQNaN hf h)
  · repeat' split
    all_goals snan_row

theorem sqrt_isSNaN (a : Bits f) :
    (IEEEFloat.Spec.sqrt (aarch64Policy env) f rm a).1.isSNaN = false := by
  unfold IEEEFloat.Spec.sqrt
  refine unpack1_prop _ (fun r : Bits f => r.isSNaN = false) a _ (fun a _ => ?_)
  split
  · rename_i r h; exact isSNaN_of_isQNaN (selectNaN_isQNaN hf h)
  · repeat' split
    all_goals first
      | snan_row
      | exact isSNaN_of_decode_isZero ‹_›
      | (rename_i heq; have h' := congrArg Prod.fst heq; dsimp only at h'; rw [← h'];
         exact sqrtPosP_isSNaN hf _ _ _)

theorem fma_isSNaN (x y z : Bits f) :
    (IEEEFloat.Spec.fma (aarch64Policy env) f rm x y z).1.isSNaN = false := by
  unfold IEEEFloat.Spec.fma
  refine unpack3_prop _ (fun r : Bits f => r.isSNaN = false) x y z _ (fun x y z _ _ _ => ?_)
  dsimp only
  split
  · rename_i r h
    exact cond_prop (fun r : Bits f × Flags => r.1.isSNaN = false) _ (invalid_isSNaN hf env)
      (isSNaN_of_isQNaN (selectNaN_isQNaN hf h))
  · repeat' split
    all_goals snan_row

end

private theorem minMaxCore_isSNaN (hf : f.WF) (env : Env) (max : Bool) {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (AArch64Float.Spec.minMaxCore f env max a b).1.isSNaN = false := by
  unfold AArch64Float.Spec.minMaxCore
  dsimp only
  obtain ⟨r, hr, hrn⟩ : ∃ r, (if (bif max then IEEEFloat.Spec.cmp f a b == .gt
      else IEEEFloat.Spec.cmp f a b == .lt) = true then a else b) = r ∧ r.isNaN = false :=
    ⟨_, rfl, by split <;> assumption⟩
  rw [hr]
  split
  · exact isSNaN_false_of_isNaN_false hrn
  · split
    · exact zero_isSNaN hf _
    · exact (policy_finite _ hf _ _ _).2

theorem minMax_isSNaN (hf : f.WF) (env : Env) (max : Bool) (a b : Bits f) :
    (AArch64Float.Spec.minMax f env max a b).1.isSNaN = false := by
  unfold AArch64Float.Spec.minMax
  refine unpack2_prop _ (fun r : Bits f => r.isSNaN = false) a b _ (fun a b _ _ => ?_)
  split
  · rename_i r h; exact isSNaN_of_isQNaN (selectNaN_isQNaN hf h)
  · rename_i h
    exact minMaxCore_isSNaN hf env max (selectNaN_none_isNaN h a (by simp))
      (selectNaN_none_isNaN h b (by simp))

theorem minMaxNum_isSNaN (hf : f.WF) (env : Env) (max : Bool) (a b : Bits f) :
    (AArch64Float.Spec.minMaxNum f env max a b).1.isSNaN = false :=
  minMax_isSNaN hf env max _ _

/-- With `AHP` clear, `fcvt` (and every conversion of the A64 policy) gives no
signalling NaN. -/
theorem convert_isSNaN {src dst : Format} (hdst : dst.WF) (env : Env) (hahp : env.ahp = false)
    (rm : RoundingMode) (a : Bits src) :
    (IEEEFloat.Spec.convert (aarch64Policy env) rm src dst a).1.isSNaN = false := by
  unfold IEEEFloat.Spec.convert
  have hh : (aarch64Policy env).convertHook rm src dst a = none := by
    simp [aarch64Policy, hahp]
  rw [hh]
  dsimp only
  refine unpack1_prop _ (fun r : Bits dst => r.isSNaN = false) a _ (fun a _ => ?_)
  split
  · exact isSNaN_of_isQNaN (convertNaN_isQNaN hdst _ _)
  · exact encode_inf_isSNaN _
  · exact (policy_finite _ hdst _ _ _).2

/-! ## A NaN operand gives a NaN result -/

theorem exists_nan2 {a b a' b' : Bits f} (h : (a.isNaN || b.isNaN) = true)
    (ha : a.isNaN = true → a' = a) (hb : b.isNaN = true → b' = b) :
    ∃ c ∈ [a', b'], c.isNaN = true := by
  cases hA : a.isNaN
  · have hB : b.isNaN = true := by simpa [hA] using h
    exact ⟨b', by simp, by rw [hb hB]; exact hB⟩
  · exact ⟨a', by simp, by rw [ha hA]; exact hA⟩

private theorem exists_nan3 {x y z x' y' z' : Bits f} (h : (x.isNaN || y.isNaN || z.isNaN) = true)
    (hx : x.isNaN = true → x' = x) (hy : y.isNaN = true → y' = y) (hz : z.isNaN = true → z' = z) :
    ∃ c ∈ [z', x', y'], c.isNaN = true := by
  cases hX : x.isNaN
  · cases hY : y.isNaN
    · have hZ : z.isNaN = true := by simpa [hX, hY] using h
      exact ⟨z', by simp, by rw [hz hZ]; exact hZ⟩
    · exact ⟨y', by simp, by rw [hy hY]; exact hY⟩
  · exact ⟨x', by simp, by rw [hx hX]; exact hX⟩

section
variable (hf : f.WF) (env : Env) (rm : RoundingMode)
include hf

/-- Close the NaN case of a two-operand operation. -/
local macro "nan2_case" : tactic => `(tactic| (
  obtain ⟨c, hc, hcn⟩ := exists_nan2 ‹_› ‹_› ‹_›
  obtain ⟨r, hr⟩ := selectNaN_isSome (dn := env.dn) hc hcn
  rw [nan2_eq, hr]
  exact isNaN_of_isQNaN (selectNaN_isQNaN hf hr)))

theorem add_isNaN (a b : Bits f) (h : (a.isNaN || b.isNaN) = true) :
    (IEEEFloat.Spec.add (aarch64Policy env) f rm a b).1.isNaN = true := by
  unfold IEEEFloat.Spec.add
  refine unpack2_prop _ (fun r : Bits f => r.isNaN = true) a b _ (fun a' b' ha hb => ?_)
  nan2_case

theorem sub_isNaN (a b : Bits f) (h : (a.isNaN || b.isNaN) = true) :
    (IEEEFloat.Spec.sub (aarch64Policy env) f rm a b).1.isNaN = true := by
  unfold IEEEFloat.Spec.sub
  refine unpack2_prop _ (fun r : Bits f => r.isNaN = true) a b _ (fun a' b' ha hb => ?_)
  nan2_case

theorem mul_isNaN (a b : Bits f) (h : (a.isNaN || b.isNaN) = true) :
    (IEEEFloat.Spec.mul (aarch64Policy env) f rm a b).1.isNaN = true := by
  unfold IEEEFloat.Spec.mul
  refine unpack2_prop _ (fun r : Bits f => r.isNaN = true) a b _ (fun a' b' ha hb => ?_)
  nan2_case

theorem div_isNaN (a b : Bits f) (h : (a.isNaN || b.isNaN) = true) :
    (IEEEFloat.Spec.div (aarch64Policy env) f rm a b).1.isNaN = true := by
  unfold IEEEFloat.Spec.div
  refine unpack2_prop _ (fun r : Bits f => r.isNaN = true) a b _ (fun a' b' ha hb => ?_)
  nan2_case

theorem sqrt_isNaN (a : Bits f) (h : a.isNaN = true) :
    (IEEEFloat.Spec.sqrt (aarch64Policy env) f rm a).1.isNaN = true := by
  unfold IEEEFloat.Spec.sqrt
  refine unpack1_prop _ (fun r : Bits f => r.isNaN = true) a _ (fun a' ha => ?_)
  obtain ⟨r, hr⟩ := selectNaN_isSome (dn := env.dn) (ops := [a']) (a := a') (by simp) (by rw [ha h]; exact h)
  rw [nan1_eq, hr]
  exact isNaN_of_isQNaN (selectNaN_isQNaN hf hr)

theorem fma_isNaN (x y z : Bits f) (h : (x.isNaN || y.isNaN || z.isNaN) = true) :
    (IEEEFloat.Spec.fma (aarch64Policy env) f rm x y z).1.isNaN = true := by
  unfold IEEEFloat.Spec.fma
  refine unpack3_prop _ (fun r : Bits f => r.isNaN = true) x y z _ (fun x' y' z' hx hy hz => ?_)
  obtain ⟨c, hc, hcn⟩ := exists_nan3 h hx hy hz
  obtain ⟨r, hr⟩ := selectNaN_isSome (dn := env.dn) hc hcn
  dsimp only
  rw [nan3_eq, hr]
  exact cond_prop (fun r : Bits f × Flags => r.1.isNaN = true) _ (defaultNaN_isNaN hf)
    (isNaN_of_isQNaN (selectNaN_isQNaN hf hr))

end

/-- With `AHP` clear, a conversion of a NaN gives a NaN. -/
theorem convert_isNaN {src dst : Format} (hdst : dst.WF) (env : Env) (hahp : env.ahp = false)
    (rm : RoundingMode) (a : Bits src) (h : a.isNaN = true) :
    (IEEEFloat.Spec.convert (aarch64Policy env) rm src dst a).1.isNaN = true := by
  unfold IEEEFloat.Spec.convert
  have hh : (aarch64Policy env).convertHook rm src dst a = none := by
    simp [aarch64Policy, hahp]
  rw [hh]
  dsimp only
  refine unpack1_prop _ (fun r : Bits dst => r.isNaN = true) a _ (fun a' ha => ?_)
  rw [ha h]
  obtain ⟨s, m, hd⟩ : ∃ s m, decode a = .nan s m := by
    unfold Bits.isNaN at h
    cases hd : decode a <;> simp_all [Value.isNaN]
  rw [hd]
  exact isNaN_of_isQNaN (convertNaN_isQNaN hdst _ _)

end C
end AArch64Float
