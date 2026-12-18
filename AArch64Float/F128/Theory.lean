/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Basic
public import AArch64Float.Theory.Policy
public import AArch64Float.Theory.QuietNaN
public import IEEEFloat.Theory.DefaultNaN
public import IEEEFloat.Theory.PolicyIndependence
public import IEEEFloat.Theory.DoubleRounding
public import IEEEFloat.Theory.Representable
public import IEEEFloat.Theory.BitFields
public import AArch64Float.Theory.ClassTables

@[expose] public section

/-!
# binary128 theory

The theorems of the *Theory* groups (PLAN.md) at binary128 under the
observed policy `f128Policy`, as instances of the generic ones:

* **The NaN rules are lawful** (`nanRules_lawful`, `sqrtNaNRules_lawful`), so
  the policy-independence theorems apply: on non-NaN operands with a non-NaN
  result, any other lawful NaN rules give the same result and flags
  (`F128.add_indep` and the rest).
* **The relation to the A64 policy** (`f128Policy_eq`): `f128Policy` is
  `aarch64Policy Env.default` (FPCR = 0) with two fields replaced, the NaN
  rules (`nanRules`: the soft-float default NaN, and `fmal`'s quiet-NaN
  order) and the float-to-integer result for a NaN (`saturateSign`: the
  bound on the NaN's sign side, where A64 gives 0).  So in every rounding
  mode the binary128 operations are the A64 specification at
  `Format.binary128` in the FPCR with that rounding mode: for an FPCR
  `env`, `F128.addWith env.mode` is A64 at `a64Env env = { rmode := env.rmode }`:
  - on every operand, the comparisons (`compareWith_eq`, `eqWith_eq`
    …), the conversions between formats (`toF64With_eq_fcvt` …,
    `ofF64With_eq_fcvt` …), the integer to binary128 conversions
    (`ofInt128With_eq_scvtf` …; the exact 32- and 64-bit ones, like the
    exact widenings, at FPCR = 0: `ofInt64With_eq_scvtf` …) and `sqrtl`
    (`sqrtWith_eq_fsqrt`);
  - on non-NaN operands with a non-NaN result, `+ - * /` and `fmal`
    (`addWith_eq_fadd` …, `fmaWith_eq_fmadd`);
  - on non-NaN operands, the truncating conversions to integers
    (`truncInt32With_eq_fcvtzs` …).

  The differences are stated as bit examples: the default NaN
  `0x7FFF_FFFF_…_FFFF` (`div_zero_zero`), against A64's
  `0x7FFF_8000_…_0000` (which `sqrtl` keeps, `sqrt_neg_one`), `fmal`'s
  quiet-NaN order (`fma_qnan_order`), and NaN to integer by sign
  (`truncInt32_nan`).
* **Invalid operations give the default NaN** (`addWith_eq_softDefaultNaN`
  …, `sqrtWith_eq_defaultNaN`), and with a NaN operand invalid is raised
  exactly for a signalling one (`addWith_of_isNaN` …).
* **Exact widening** from binary16, binary32 and binary64
  (`ofF64With_exact` …, `toF64_ofF64` …: narrowing back is the identity on
  every non-NaN encoding, in every rounding mode, without flags), and its
  NaN rule (`ofF64With_nan`: a quiet NaN, sign kept, invalid exactly for a
  signalling one).
* **Exact integers**: every integer of magnitude at most `2^113` is exact
  (`ofInt_exact`), so all 32- and 64-bit integers (`ofInt64With_exact` …);
  `2^113 + 1` is not (`ofInt128_two_pow_113_add_one`).
* **Double rounding**: binary128 is a valid round-to-odd intermediate for
  binary64 and binary32 (`round_round_odd_binary64`), and since
  `113 ≥ 2 · 53 + 2`, an exact binary64 sum, difference or product rounded
  to nearest at binary128 and then to binary64 is rounded once
  (`add_toF64` …).
-/

namespace AArch64Float

open IEEEFloat

namespace F128

open IEEEFloat.F128 (lift)

variable {f : Format}

/-! ## The NaN rules -/

theorem softDefaultNaN_valid (hf : f.WF) :
    (Value.nan false (2 ^ f.fracBits - 1) : Value f).Valid := by
  have h1 : 1 ≤ f.fracBits := by unfold Format.fracBits; have := hf.2; lia
  have h2 : 2 ≤ 2 ^ f.fracBits := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) h1; simpa using this
  exact ⟨by lia, by lia⟩

theorem softDefaultNaN_isNaN (hf : f.WF) : (softDefaultNaN f).isNaN = true := by
  unfold softDefaultNaN Bits.isNaN
  rw [decode_encode (softDefaultNaN_valid hf)]; rfl

theorem softDefaultNaN_isQNaN (hf : f.WF) : (softDefaultNaN f).isQNaN = true := by
  have h1 : 1 ≤ f.fracBits := by unfold Format.fracBits; have := hf.2; lia
  have he : (2 ^ f.fracBits - 1) ||| Value.quietBit f = 2 ^ f.fracBits - 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Value.quietBit, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases h : f.fracBits - 1 = i
    · subst h; simp; lia
    · simp [h]
  have := C.encode_nan_isQNaN (f := f) hf false (m := 2 ^ f.fracBits - 1)
    (by have := Nat.two_pow_pos f.fracBits; lia)
  rwa [he] at this

/-- The binary128 soft-float default NaN, `0x7FFF_FFFF_…_FFFF`. -/
theorem softDefaultNaN_binary128 :
    (softDefaultNaN Format.binary128).toNat = 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF := by
  decide +kernel

/-- The A64 default NaN at binary128 (`sqrtl`'s), `0x7FFF_8000_…_0000`. -/
theorem defaultNaN_binary128 :
    (AArch64Float.defaultNaN Format.binary128).toNat = 0x7FFF8000000000000000000000000000 := by
  decide +kernel

theorem selectNaN3_none {x y z : Bits f} (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : z.isNaN = false) : selectNaN3 x y z = none := by
  unfold selectNaN3
  simp [List.find?, isSNaN_false_of_isNaN_false hx, isSNaN_false_of_isNaN_false hy,
    isSNaN_false_of_isNaN_false hz, hx, hy, hz]

/-- **The binary128 NaN rules are lawful**, for any default NaN that is a NaN. -/
theorem nanRulesWith_lawful (dflt : (f : Format) → Bits f)
    (h : ∀ f : Format, f.WF → (dflt f).isNaN = true) : (nanRulesWith dflt).Lawful where
  nan1_none a ha := selectNaN_none false [a] (by simp [ha])
  nan2_none a b ha hb := selectNaN_none false [a, b] (by simp [ha, hb])
  nan3_none _ _ _ hx hy hz := selectNaN3_none hx hy hz
  defaultNaN_isNaN := h

theorem nanRules_lawful : nanRules.Lawful := nanRulesWith_lawful _ fun _ hf => softDefaultNaN_isNaN hf

theorem sqrtNaNRules_lawful : (nanRulesWith AArch64Float.defaultNaN).Lawful :=
  nanRulesWith_lawful _ fun _ hf => AArch64Float.defaultNaN_isNaN hf

theorem f128Policy_nan_lawful : f128Policy.nan.Lawful := nanRules_lawful
theorem f128SqrtPolicy_nan_lawful : f128SqrtPolicy.nan.Lawful := sqrtNaNRules_lawful

/-- Every NaN the binary128 NaN selection returns is quiet. -/
theorem selectNaN3_isQNaN (hf : f.WF) {x y z : Bits f} {r : Bits f × Flags}
    (h : selectNaN3 x y z = some r) : r.1.isQNaN = true := by
  unfold selectNaN3 at h
  split at h
  · rename_i n hn; cases h
    exact C.processNaN_isQNaN hf false (C.isNaN_of_isSNaN (List.find?_some hn))
  · split at h
    · rename_i n _ hn; cases h
      exact C.processNaN_isQNaN hf false (List.find?_some hn)
    · cases h

/-- With a NaN operand the binary128 `fmal` NaN selection finds one. -/
theorem selectNaN3_isSome {x y z : Bits f} (h : (x.isNaN || y.isNaN || z.isNaN) = true) :
    ∃ r, selectNaN3 x y z = some r := by
  unfold selectNaN3
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · rename_i h2
      exfalso
      have hx := List.find?_eq_none.1 h2 x (by simp)
      have hy := List.find?_eq_none.1 h2 y (by simp)
      have hz := List.find?_eq_none.1 h2 z (by simp)
      simp_all

/-- The flags of A64 NaN selection: invalid exactly when an operand is a
signalling NaN. -/
theorem selectNaN_flags {dn : Bool} {ops : List (Bits f)} {r : Bits f × Flags}
    (h : selectNaN dn ops = some r) : r.2 = { invalid := ops.any Bits.isSNaN } := by
  unfold selectNaN at h
  split at h
  · rename_i n hn; cases h
    have : ops.any Bits.isSNaN = true := List.any_eq_true.2 ⟨n, List.mem_of_find?_eq_some hn,
      List.find?_some hn⟩
    rw [this]
  · rename_i hn
    split at h
    · cases h
      have : ops.any Bits.isSNaN = false := by
        rw [Bool.eq_false_iff]; intro h'
        obtain ⟨a, ha, has⟩ := List.any_eq_true.1 h'
        have := List.find?_eq_none.1 hn a ha; simp_all
      rw [this]
    · cases h

/-! ## The relation to the A64 policy -/

/-- **`f128Policy` is the A64 policy at FPCR = 0 with its NaN rules and its
float-to-integer NaN result replaced.**  The remaining fields (tininess
before rounding, `0 × ∞ + qNaN` the default NaN with invalid, no flushing,
no denormal-operand flag, no exact-tiny underflow, no conversion hook) are
A64's with `FZ`, `FZ16`, `DN`, `AHP` and `UFE` clear. -/
theorem f128Policy_eq :
    f128Policy = { aarch64Policy Env.default with nan := nanRules, intInvalid := saturateSign } := by
  have h1 : AArch64Float.flushInput Env.default = fun _ => none := by
    funext f; unfold AArch64Float.flushInput; split <;> rfl
  have h2 : AArch64Float.flushOutput Env.default = fun _ => none := by
    funext f; unfold AArch64Float.flushOutput; split <;> rfl
  unfold f128Policy aarch64Policy basePolicy
  rw [h1, h2]
  rfl

/-- The same, read the other way: replacing the binary128 NaN rules and the
float-to-integer results by A64's gives `aarch64Policy Env.default`. -/
theorem f128Policy_with_a64 :
    { f128Policy with nan := (aarch64Policy Env.default).nan, intInvalid := saturate } =
      aarch64Policy Env.default := by
  rw [f128Policy_eq]; rfl

/-- The square-root policy is the A64 policy at FPCR = 0 with `fmal`'s NaN
rule (the only NaN rule `sqrt` does not read) and the integer rule
replaced. -/
theorem f128SqrtPolicy_eq :
    f128SqrtPolicy = { aarch64Policy Env.default with
      nan := (nanRulesWith AArch64Float.defaultNaN), intInvalid := saturateSign } := by
  unfold f128SqrtPolicy; rw [f128Policy_eq]

/-- The FPCR with the rounding mode of `env` and every other control clear:
the environment whose A64 specification the binary128 operations follow. -/
def a64Env (env : Env) : Env := { rmode := env.rmode }

theorem a64Env_mode (env : Env) : (a64Env env).mode = env.mode := rfl

theorem aarch64Policy_a64Env (env : Env) : aarch64Policy (a64Env env) = aarch64Policy Env.default :=
  rfl

theorem fcvtPolicy_a64Env (env : Env) : fcvtPolicy (a64Env env) = aarch64Policy Env.default := rfl

/-! ### Operations that do not read the replaced fields -/

section
variable (P : Policy) (N : NaNRules) (g : {f : Format} → Bool → (w : Nat) → Bits f → BitVec w × Flags)
  (rm : RoundingMode)

theorem compare_withIntInvalid (s : Bool) (a b : Bits f) :
    IEEEFloat.Spec.compare { P with nan := N, intInvalid := g } f s a b =
      IEEEFloat.Spec.compare P f s a b := rfl

theorem ofInt_withIntInvalid (n : Int) :
    IEEEFloat.Spec.ofInt { P with nan := N, intInvalid := g } f rm n = IEEEFloat.Spec.ofInt P f rm n :=
  rfl

theorem add_withIntInvalid (a b : Bits f) :
    IEEEFloat.Spec.add { P with intInvalid := g } f rm a b = IEEEFloat.Spec.add P f rm a b := rfl
theorem sub_withIntInvalid (a b : Bits f) :
    IEEEFloat.Spec.sub { P with intInvalid := g } f rm a b = IEEEFloat.Spec.sub P f rm a b := rfl
theorem mul_withIntInvalid (a b : Bits f) :
    IEEEFloat.Spec.mul { P with intInvalid := g } f rm a b = IEEEFloat.Spec.mul P f rm a b := rfl
theorem div_withIntInvalid (a b : Bits f) :
    IEEEFloat.Spec.div { P with intInvalid := g } f rm a b = IEEEFloat.Spec.div P f rm a b := rfl
theorem sqrt_withIntInvalid (a : Bits f) :
    IEEEFloat.Spec.sqrt { P with intInvalid := g } f rm a = IEEEFloat.Spec.sqrt P f rm a := rfl
theorem fma_withIntInvalid (x y z : Bits f) :
    IEEEFloat.Spec.fma { P with intInvalid := g } f rm x y z = IEEEFloat.Spec.fma P f rm x y z := rfl
theorem convert_withIntInvalid {src dst : Format} (a : Bits src) :
    IEEEFloat.Spec.convert { P with intInvalid := g } rm src dst a =
      IEEEFloat.Spec.convert P rm src dst a := rfl

end

/-! ### On every operand -/

/-- The square root at `f128SqrtPolicy` is the A64 one at FPCR = 0, in
every rounding mode, on every operand. -/
theorem sqrt_eq_a64 (rm : RoundingMode) (a : Bits fmt) :
    IEEEFloat.Spec.sqrt f128SqrtPolicy fmt rm a =
      IEEEFloat.Spec.sqrt (aarch64Policy Env.default) fmt rm a := by
  rw [f128SqrtPolicy_eq]; rfl

/-- Conversions between formats at `f128Policy` are the A64 ones at FPCR =
0, in every rounding mode, on every operand. -/
theorem convert_eq_a64 (rm : RoundingMode) {src dst : Format} (a : Bits src) :
    IEEEFloat.Spec.convert f128Policy rm src dst a =
      IEEEFloat.Spec.convert (aarch64Policy Env.default) rm src dst a := by
  rw [f128Policy_eq]; rfl

/-- **The comparisons are A64's** (`fcmp`/`fcmpe` at binary128), NaNs
included: the comparison reads neither the NaN rules nor the integer rule. -/
theorem compareWith_eq (signaling : Bool) (a b : F128) :
    compareWith signaling a b =
      IEEEFloat.Spec.compare (aarch64Policy Env.default) fmt signaling a.toBits b.toBits := by
  unfold compareWith; rw [f128Policy_eq]; rfl

theorem eqWith_eq (a b : F128) :
    eqWith a b = IEEEFloat.Spec.eq (aarch64Policy Env.default) fmt a.toBits b.toBits := by
  unfold eqWith; rw [f128Policy_eq]; rfl
theorem ltWith_eq (a b : F128) :
    ltWith a b = IEEEFloat.Spec.lt (aarch64Policy Env.default) fmt a.toBits b.toBits := by
  unfold ltWith; rw [f128Policy_eq]; rfl
theorem leWith_eq (a b : F128) :
    leWith a b = IEEEFloat.Spec.le (aarch64Policy Env.default) fmt a.toBits b.toBits := by
  unfold leWith; rw [f128Policy_eq]; rfl
theorem unorderedWith_eq (a b : F128) :
    unorderedWith a b = IEEEFloat.Spec.unordered (aarch64Policy Env.default) fmt a.toBits b.toBits := by
  unfold unorderedWith; rw [f128Policy_eq]; rfl

section
variable (env : Env)

/-- `sqrtl` is A64 `fsqrt` at binary128 on every operand, in the rounding
mode of the FPCR `env`: it reads only the one-operand NaN rule and the
default NaN, which are A64's. -/
theorem sqrtWith_eq_fsqrt (a : F128) :
    sqrtWith env.mode a = lift (AArch64Float.Spec.fsqrt fmt (a64Env env) a.toBits) :=
  congrArg lift (sqrt_eq_a64 _ a.toBits)

/-- Conversions from binary128 are A64 `fcvt` at FPCR = 0 with the rounding
mode of `env`, on every operand (NaNs by `FPConvertNaN`, as on A64); the
exact widenings are `fcvt` at FPCR = 0. -/
theorem toF16With_eq_fcvt (a : F128) :
    toF16With env.mode a = F16.lift (Spec.fcvt (a64Env env) fmt Format.binary16 a.toBits) := by
  unfold toF16With; rw [f128Policy_eq]; rfl
theorem toF32With_eq_fcvt (a : F128) :
    toF32With env.mode a = F32.lift (Spec.fcvt (a64Env env) fmt Format.binary32 a.toBits) := by
  unfold toF32With; rw [f128Policy_eq]; rfl
theorem toF64With_eq_fcvt (a : F128) :
    toF64With env.mode a = F64.lift (Spec.fcvt (a64Env env) fmt Format.binary64 a.toBits) := by
  unfold toF64With; rw [f128Policy_eq]; rfl
theorem ofF16With_eq_fcvt (a : F16) :
    ofF16With a = lift (Spec.fcvt Env.default Format.binary16 fmt a.toBits) := by
  unfold ofF16With; rw [f128Policy_eq]; rfl
theorem ofF32With_eq_fcvt (a : F32) :
    ofF32With a = lift (Spec.fcvt Env.default Format.binary32 fmt a.toBits) := by
  unfold ofF32With; rw [f128Policy_eq]; rfl
theorem ofF64With_eq_fcvt (a : F64) :
    ofF64With a = lift (Spec.fcvt Env.default Format.binary64 fmt a.toBits) := by
  unfold ofF64With; rw [f128Policy_eq]; rfl

/-- Integer to binary128 is A64 `scvtf`/`ucvtf` at binary128: at FPCR = 0
for the exact 32- and 64-bit sources, in the rounding mode of `env` for the
128-bit ones. -/
theorem ofInt32With_eq_scvtf (x : Int32) :
    ofInt32With x = lift (Spec.scvtf fmt Env.default x.toBitVec) := by
  unfold ofInt32With; rw [f128Policy_eq]; rfl
theorem ofInt64With_eq_scvtf (x : Int64) :
    ofInt64With x = lift (Spec.scvtf fmt Env.default x.toBitVec) := by
  unfold ofInt64With; rw [f128Policy_eq]; rfl
theorem ofInt128With_eq_scvtf (x : BitVec 128) :
    ofInt128With env.mode x = lift (Spec.scvtf fmt (a64Env env) x) := by
  unfold ofInt128With; rw [f128Policy_eq]; rfl
theorem ofUInt32With_eq_ucvtf (x : UInt32) :
    ofUInt32With x = lift (Spec.ucvtf fmt Env.default x.toBitVec) := by
  unfold ofUInt32With; rw [f128Policy_eq]; rfl
theorem ofUInt64With_eq_ucvtf (x : UInt64) :
    ofUInt64With x = lift (Spec.ucvtf fmt Env.default x.toBitVec) := by
  unfold ofUInt64With; rw [f128Policy_eq]; rfl
theorem ofUInt128With_eq_ucvtf (x : BitVec 128) :
    ofUInt128With env.mode x = lift (Spec.ucvtf fmt (a64Env env) x) := by
  unfold ofUInt128With; rw [f128Policy_eq]; rfl

end

/-! ### On non-NaN operands with a non-NaN result -/

/-- `f128Policy` differs from `{ aarch64Policy Env.default with nan := nanRules }`
only in its integer rule. -/
theorem f128Policy_eqExceptNaN :
    Policy.EqExceptNaN { aarch64Policy Env.default with nan := nanRules } (aarch64Policy Env.default) :=
  rfl

section
variable (rm : RoundingMode)

theorem add_eq_withNaN (a b : Bits fmt) : IEEEFloat.Spec.add f128Policy fmt rm a b =
    IEEEFloat.Spec.add { aarch64Policy Env.default with nan := nanRules } fmt rm a b := by
  rw [f128Policy_eq]; rfl
theorem sub_eq_withNaN (a b : Bits fmt) : IEEEFloat.Spec.sub f128Policy fmt rm a b =
    IEEEFloat.Spec.sub { aarch64Policy Env.default with nan := nanRules } fmt rm a b := by
  rw [f128Policy_eq]; rfl
theorem mul_eq_withNaN (a b : Bits fmt) : IEEEFloat.Spec.mul f128Policy fmt rm a b =
    IEEEFloat.Spec.mul { aarch64Policy Env.default with nan := nanRules } fmt rm a b := by
  rw [f128Policy_eq]; rfl
theorem div_eq_withNaN (a b : Bits fmt) : IEEEFloat.Spec.div f128Policy fmt rm a b =
    IEEEFloat.Spec.div { aarch64Policy Env.default with nan := nanRules } fmt rm a b := by
  rw [f128Policy_eq]; rfl
theorem fma_eq_withNaN (x y z : Bits fmt) : IEEEFloat.Spec.fma f128Policy fmt rm x y z =
    IEEEFloat.Spec.fma { aarch64Policy Env.default with nan := nanRules } fmt rm x y z := by
  rw [f128Policy_eq]; rfl

end

section
variable (env : Env)

/-- **`+` is A64 `fadd` at binary128** on non-NaN operands whose binary128
result is not a NaN (that is, outside `∞ - ∞`), result and flags. -/
theorem addWith_eq_fadd (a b : F128) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : ((addWith env.mode a b).1).isNaN = false) :
    addWith env.mode a b = lift (Spec.fadd fmt (a64Env env) a.toBits b.toBits) := by
  have hr' := (IEEEFloat.F128.isNaN_ofBits _).symm.trans hr
  have e := add_eq_withNaN env.mode a.toBits b.toBits
  rw [e] at hr'
  show lift _ = _
  rw [e]
  exact congrArg lift (IEEEFloat.Spec.add_indep f128Policy_eqExceptNaN nanRules_lawful
    (aarch64Policy_nan_lawful _) Format.binary128_wf a.toBits b.toBits ha hb hr').symm

/-- `-` is A64 `fsub` at binary128 on non-NaN operands with a non-NaN result. -/
theorem subWith_eq_fsub (a b : F128) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : ((subWith env.mode a b).1).isNaN = false) :
    subWith env.mode a b = lift (Spec.fsub fmt (a64Env env) a.toBits b.toBits) := by
  have hr' := (IEEEFloat.F128.isNaN_ofBits _).symm.trans hr
  have e := sub_eq_withNaN env.mode a.toBits b.toBits
  rw [e] at hr'
  show lift _ = _
  rw [e]
  exact congrArg lift (IEEEFloat.Spec.sub_indep f128Policy_eqExceptNaN nanRules_lawful
    (aarch64Policy_nan_lawful _) Format.binary128_wf a.toBits b.toBits ha hb hr').symm

/-- `*` is A64 `fmul` at binary128 on non-NaN operands with a non-NaN result. -/
theorem mulWith_eq_fmul (a b : F128) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : ((mulWith env.mode a b).1).isNaN = false) :
    mulWith env.mode a b = lift (Spec.fmul fmt (a64Env env) a.toBits b.toBits) := by
  have hr' := (IEEEFloat.F128.isNaN_ofBits _).symm.trans hr
  have e := mul_eq_withNaN env.mode a.toBits b.toBits
  rw [e] at hr'
  show lift _ = _
  rw [e]
  exact congrArg lift (IEEEFloat.Spec.mul_indep f128Policy_eqExceptNaN nanRules_lawful
    (aarch64Policy_nan_lawful _) Format.binary128_wf a.toBits b.toBits ha hb hr').symm

/-- `/` is A64 `fdiv` at binary128 on non-NaN operands with a non-NaN result. -/
theorem divWith_eq_fdiv (a b : F128) (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : ((divWith env.mode a b).1).isNaN = false) :
    divWith env.mode a b = lift (Spec.fdiv fmt (a64Env env) a.toBits b.toBits) := by
  have hr' := (IEEEFloat.F128.isNaN_ofBits _).symm.trans hr
  have e := div_eq_withNaN env.mode a.toBits b.toBits
  rw [e] at hr'
  show lift _ = _
  rw [e]
  exact congrArg lift (IEEEFloat.Spec.div_indep f128Policy_eqExceptNaN nanRules_lawful
    (aarch64Policy_nan_lawful _) Format.binary128_wf a.toBits b.toBits ha hb hr').symm

/-- `fmal(x, y, z)` is A64 `fmadd` (`n = x`, `m = y`, `a = z`) at binary128
on non-NaN operands with a non-NaN result. -/
theorem fmaWith_eq_fmadd (x y z : F128) (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : z.isNaN = false) (hr : (fmaWith env.mode x y z).1.isNaN = false) :
    fmaWith env.mode x y z = lift (Spec.fmadd fmt (a64Env env) x.toBits y.toBits z.toBits) := by
  have hr' := (IEEEFloat.F128.isNaN_ofBits _).symm.trans hr
  have e := fma_eq_withNaN env.mode x.toBits y.toBits z.toBits
  rw [e] at hr'
  show lift _ = _
  rw [e]
  exact congrArg lift (IEEEFloat.Spec.fma_indep f128Policy_eqExceptNaN nanRules_lawful
    (aarch64Policy_nan_lawful _) Format.binary128_wf x.toBits y.toBits z.toBits hx hy hz hr').symm

end

/-! ### Conversions to integers -/

theorem saturateSign_eq_saturate (signed : Bool) (w : Nat) {a : Bits f} (ha : a.isNaN = false) :
    saturateSign signed w a = saturate signed w a := by
  unfold saturateSign saturate; simp [ha]

theorem toInt_eq_a64 (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits fmt)
    (ha : Bits.isNaN (f := fmt) a = false) :
    IEEEFloat.Spec.toInt f128Policy fmt rm signed w a =
      IEEEFloat.Spec.toInt (aarch64Policy Env.default) fmt rm signed w a := by
  rw [f128Policy_eq]
  show (match IEEEFloat.Spec.toIntRound? fmt rm _ _ a with
    | none => saturateSign (f := fmt) signed w a | some t => _) =
      (match IEEEFloat.Spec.toIntRound? fmt rm _ _ a with
    | none => saturate (f := fmt) signed w a | some t => _)
  rw [saturateSign_eq_saturate signed w ha]

/-- On non-NaN operands the truncating conversions are A64 `fcvtzs`/`fcvtzu`
at binary128 (saturating, with invalid, outside the range). -/
theorem truncInt32With_eq_fcvtzs (a : F128) (ha : a.isNaN = false) :
    truncInt32With a =
      (Int32.ofBitVec (Spec.fcvtzs fmt Env.default 32 a.toBits).1, (Spec.fcvtzs fmt Env.default 32 a.toBits).2) :=
  congrArg (fun r => (Int32.ofBitVec r.1, r.2)) (toInt_eq_a64 _ _ _ a.toBits ha)
theorem truncInt64With_eq_fcvtzs (a : F128) (ha : a.isNaN = false) :
    truncInt64With a =
      (Int64.ofBitVec (Spec.fcvtzs fmt Env.default 64 a.toBits).1, (Spec.fcvtzs fmt Env.default 64 a.toBits).2) :=
  congrArg (fun r => (Int64.ofBitVec r.1, r.2)) (toInt_eq_a64 _ _ _ a.toBits ha)
theorem truncInt128With_eq_fcvtzs (a : F128) (ha : a.isNaN = false) :
    truncInt128With a = Spec.fcvtzs fmt Env.default 128 a.toBits := toInt_eq_a64 _ _ _ a.toBits ha
theorem truncUInt32With_eq_fcvtzu (a : F128) (ha : a.isNaN = false) :
    truncUInt32With a =
      (UInt32.ofBitVec (Spec.fcvtzu fmt Env.default 32 a.toBits).1, (Spec.fcvtzu fmt Env.default 32 a.toBits).2) :=
  congrArg (fun r => (UInt32.ofBitVec r.1, r.2)) (toInt_eq_a64 _ _ _ a.toBits ha)
theorem truncUInt64With_eq_fcvtzu (a : F128) (ha : a.isNaN = false) :
    truncUInt64With a =
      (UInt64.ofBitVec (Spec.fcvtzu fmt Env.default 64 a.toBits).1, (Spec.fcvtzu fmt Env.default 64 a.toBits).2) :=
  congrArg (fun r => (UInt64.ofBitVec r.1, r.2)) (toInt_eq_a64 _ _ _ a.toBits ha)
theorem truncUInt128With_eq_fcvtzu (a : F128) (ha : a.isNaN = false) :
    truncUInt128With a = Spec.fcvtzu fmt Env.default 128 a.toBits := toInt_eq_a64 _ _ _ a.toBits ha

/-! ### The differences, on bits -/

/-- `0/0`: the soft-float default NaN `0x7FFF_FFFF_…_FFFF` with invalid,
where A64 `fdiv` gives `0x7FFF_8000_…_0000`. -/
theorem div_zero_zero :
    divWith .nearestEven (IEEEFloat.F128.ofBits 0) (IEEEFloat.F128.ofBits 0) =
        (IEEEFloat.F128.ofBits 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF#128, { invalid := true }) ∧
      (Spec.fdiv fmt Env.default 0 0).1.toNat = 0x7FFF8000000000000000000000000000 ∧
      (Spec.fdiv fmt Env.default 0 0).2 = { invalid := true } := by
  decide +kernel

/-- `sqrtl(-1)`: the A64 default NaN. -/
theorem sqrt_neg_one :
    sqrtWith .nearestEven (IEEEFloat.F128.ofBits 0xBFFF0000000000000000000000000000#128) =
      (IEEEFloat.F128.ofBits 0x7FFF8000000000000000000000000000#128, { invalid := true }) := by
  decide +kernel

/-- `fmal(qNaN₁, qNaN₂, qNaN₃)` is `qNaN₁`; A64 `fmadd` (addend first) gives
`qNaN₃`. -/
theorem fma_qnan_order :
    fma (IEEEFloat.F128.ofBits 0x7FFF8000000000000000000000000001#128)
        (IEEEFloat.F128.ofBits 0x7FFF8000000000000000000000000002#128)
        (IEEEFloat.F128.ofBits 0x7FFF8000000000000000000000000003#128) =
        IEEEFloat.F128.ofBits 0x7FFF8000000000000000000000000001#128 ∧
      (Spec.fmadd fmt Env.default 0x7FFF8000000000000000000000000001#128
        0x7FFF8000000000000000000000000002#128 0x7FFF8000000000000000000000000003#128).1.toNat =
        0x7FFF8000000000000000000000000003 := by decide +kernel

/-- A signalling NaN is still chosen first in the order `z, x, y`, as on A64. -/
example : fma (IEEEFloat.F128.ofBits 0x7FFF8000000000000000000000000001#128)
    (IEEEFloat.F128.ofBits 0x7FFF0000000000000000000000000002#128)
    (IEEEFloat.F128.ofBits 0x7FFF0000000000000000000000000003#128) =
    IEEEFloat.F128.ofBits 0x7FFF8000000000000000000000000003#128 := by
  decide +kernel

/-- `(int) NaN`: the bound on the NaN's sign side, with invalid; A64 `fcvtzs`
gives 0. -/
theorem truncInt32_nan :
    truncInt32With (IEEEFloat.F128.ofBits 0x7FFF8000000000000000000000000000#128) =
        (Int32.maxValue, { invalid := true }) ∧
      truncInt32With (IEEEFloat.F128.ofBits 0xFFFF8000000000000000000000000000#128) =
        (Int32.minValue, { invalid := true }) ∧
      Spec.fcvtzs fmt Env.default 32 0x7FFF8000000000000000000000000000#128 =
        (0#32, { invalid := true }) := by decide +kernel

/-- `(unsigned) -NaN` is 0 and `(unsigned) +NaN` is `UINT_MAX`, with invalid. -/
example : truncUInt64With (IEEEFloat.F128.ofBits 0xFFFF8000000000000000000000000000#128) =
      (0, { invalid := true }) ∧
    truncUInt64With (IEEEFloat.F128.ofBits 0x7FFF8000000000000000000000000000#128) =
      (UInt64.ofNat (2 ^ 64 - 1), { invalid := true }) := by
  decide +kernel

/-! ## Policy independence at binary128 -/

section
variable (rm : RoundingMode) (N : NaNRules) (hN : N.Lawful)
include hN

/-- `+` does not depend on the NaN rules on non-NaN operands with a non-NaN
result. -/
theorem add_indep (a b : Bits fmt) (ha : Bits.isNaN (f := fmt) a = false) (hb : Bits.isNaN (f := fmt) b = false)
    (hr : (IEEEFloat.Spec.add f128Policy fmt rm a b).1.isNaN = false) :
    IEEEFloat.Spec.add { f128Policy with nan := N } fmt rm a b = IEEEFloat.Spec.add f128Policy fmt rm a b :=
  IEEEFloat.Spec.add_withNaN _ N nanRules_lawful hN Format.binary128_wf a b ha hb hr
theorem sub_indep (a b : Bits fmt) (ha : Bits.isNaN (f := fmt) a = false) (hb : Bits.isNaN (f := fmt) b = false)
    (hr : (IEEEFloat.Spec.sub f128Policy fmt rm a b).1.isNaN = false) :
    IEEEFloat.Spec.sub { f128Policy with nan := N } fmt rm a b = IEEEFloat.Spec.sub f128Policy fmt rm a b :=
  IEEEFloat.Spec.sub_withNaN _ N nanRules_lawful hN Format.binary128_wf a b ha hb hr
theorem mul_indep (a b : Bits fmt) (ha : Bits.isNaN (f := fmt) a = false) (hb : Bits.isNaN (f := fmt) b = false)
    (hr : (IEEEFloat.Spec.mul f128Policy fmt rm a b).1.isNaN = false) :
    IEEEFloat.Spec.mul { f128Policy with nan := N } fmt rm a b = IEEEFloat.Spec.mul f128Policy fmt rm a b :=
  IEEEFloat.Spec.mul_withNaN _ N nanRules_lawful hN Format.binary128_wf a b ha hb hr
theorem div_indep (a b : Bits fmt) (ha : Bits.isNaN (f := fmt) a = false) (hb : Bits.isNaN (f := fmt) b = false)
    (hr : (IEEEFloat.Spec.div f128Policy fmt rm a b).1.isNaN = false) :
    IEEEFloat.Spec.div { f128Policy with nan := N } fmt rm a b = IEEEFloat.Spec.div f128Policy fmt rm a b :=
  IEEEFloat.Spec.div_withNaN _ N nanRules_lawful hN Format.binary128_wf a b ha hb hr
theorem sqrt_indep (a : Bits fmt) (ha : Bits.isNaN (f := fmt) a = false)
    (hr : (IEEEFloat.Spec.sqrt f128SqrtPolicy fmt rm a).1.isNaN = false) :
    IEEEFloat.Spec.sqrt { f128SqrtPolicy with nan := N } fmt rm a =
      IEEEFloat.Spec.sqrt f128SqrtPolicy fmt rm a :=
  IEEEFloat.Spec.sqrt_withNaN _ N sqrtNaNRules_lawful hN Format.binary128_wf a ha hr
theorem fma_indep (x y z : Bits fmt) (hx : Bits.isNaN (f := fmt) x = false)
    (hy : Bits.isNaN (f := fmt) y = false) (hz : Bits.isNaN (f := fmt) z = false)
    (hr : (IEEEFloat.Spec.fma f128Policy fmt rm x y z).1.isNaN = false) :
    IEEEFloat.Spec.fma { f128Policy with nan := N } fmt rm x y z =
      IEEEFloat.Spec.fma f128Policy fmt rm x y z :=
  IEEEFloat.Spec.fma_withNaN _ N nanRules_lawful hN Format.binary128_wf x y z hx hy hz hr

end

/-! ## Invalid operations give the default NaN -/

section
variable (rm : RoundingMode)

/-- An invalid binary128 addition (`∞ - ∞`) gives `0x7FFF_FFFF_…_FFFF`. -/
theorem addWith_eq_softDefaultNaN {a b : F128} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (addWith rm a b).1.isNaN = true) : (addWith rm a b).1 = IEEEFloat.F128.ofBits (softDefaultNaN fmt) :=
  congrArg IEEEFloat.F128.ofBits (IEEEFloat.Spec.add_eq_defaultNaN nanRules_lawful Format.binary128_wf ha hb
    ((IEEEFloat.F128.isNaN_ofBits _).symm.trans h))
theorem subWith_eq_softDefaultNaN {a b : F128} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (subWith rm a b).1.isNaN = true) : (subWith rm a b).1 = IEEEFloat.F128.ofBits (softDefaultNaN fmt) :=
  congrArg IEEEFloat.F128.ofBits (IEEEFloat.Spec.sub_eq_defaultNaN nanRules_lawful Format.binary128_wf ha hb
    ((IEEEFloat.F128.isNaN_ofBits _).symm.trans h))
/-- An invalid multiplication (`0 × ∞`) gives `0x7FFF_FFFF_…_FFFF`. -/
theorem mulWith_eq_softDefaultNaN {a b : F128} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (mulWith rm a b).1.isNaN = true) : (mulWith rm a b).1 = IEEEFloat.F128.ofBits (softDefaultNaN fmt) :=
  congrArg IEEEFloat.F128.ofBits (IEEEFloat.Spec.mul_eq_defaultNaN nanRules_lawful Format.binary128_wf ha hb
    ((IEEEFloat.F128.isNaN_ofBits _).symm.trans h))
/-- An invalid division (`0/0`, `∞/∞`) gives `0x7FFF_FFFF_…_FFFF`. -/
theorem divWith_eq_softDefaultNaN {a b : F128} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (divWith rm a b).1.isNaN = true) : (divWith rm a b).1 = IEEEFloat.F128.ofBits (softDefaultNaN fmt) :=
  congrArg IEEEFloat.F128.ofBits (IEEEFloat.Spec.div_eq_defaultNaN nanRules_lawful Format.binary128_wf ha hb
    ((IEEEFloat.F128.isNaN_ofBits _).symm.trans h))
/-- An invalid `fmal` gives `0x7FFF_FFFF_…_FFFF`. -/
theorem fmaWith_eq_softDefaultNaN {x y z : F128} (hx : x.isNaN = false) (hy : y.isNaN = false)
    (hz : z.isNaN = false) (h : (fmaWith rm x y z).1.isNaN = true) :
    (fmaWith rm x y z).1 = IEEEFloat.F128.ofBits (softDefaultNaN fmt) :=
  congrArg IEEEFloat.F128.ofBits (IEEEFloat.Spec.fma_eq_defaultNaN nanRules_lawful Format.binary128_wf hx hy hz
    ((IEEEFloat.F128.isNaN_ofBits _).symm.trans h))
/-- An invalid `sqrtl` (of a negative nonzero number or `-∞`) gives the A64
default NaN `0x7FFF_8000_…_0000`. -/
theorem sqrtWith_eq_defaultNaN {a : F128} (ha : a.isNaN = false) (h : (sqrtWith rm a).1.isNaN = true) :
    (sqrtWith rm a).1 = IEEEFloat.F128.ofBits (AArch64Float.defaultNaN fmt) :=
  congrArg IEEEFloat.F128.ofBits (IEEEFloat.Spec.sqrt_eq_defaultNaN sqrtNaNRules_lawful Format.binary128_wf ha
    ((IEEEFloat.F128.isNaN_ofBits _).symm.trans h))

end

/-! ## NaN operands -/

section
variable (P : Policy) (hfl : P.flushInput fmt = none) (rm : RoundingMode)
include hfl

theorem add_of_nan2 {a b : Bits fmt} {r : Bits fmt × Flags} (h : P.nan.nan2 (f := fmt) a b = some r) :
    IEEEFloat.Spec.add P fmt rm a b = r := by
  unfold IEEEFloat.Spec.add Policy.unpack2; rw [hfl]; (simp only [h]) <;> rfl
theorem sub_of_nan2 {a b : Bits fmt} {r : Bits fmt × Flags} (h : P.nan.nan2 (f := fmt) a b = some r) :
    IEEEFloat.Spec.sub P fmt rm a b = r := by
  unfold IEEEFloat.Spec.sub Policy.unpack2; rw [hfl]; (simp only [h]) <;> rfl
theorem mul_of_nan2 {a b : Bits fmt} {r : Bits fmt × Flags} (h : P.nan.nan2 (f := fmt) a b = some r) :
    IEEEFloat.Spec.mul P fmt rm a b = r := by
  unfold IEEEFloat.Spec.mul Policy.unpack2; rw [hfl]; (simp only [h]) <;> rfl
theorem div_of_nan2 {a b : Bits fmt} {r : Bits fmt × Flags} (h : P.nan.nan2 (f := fmt) a b = some r) :
    IEEEFloat.Spec.div P fmt rm a b = r := by
  unfold IEEEFloat.Spec.div Policy.unpack2; rw [hfl]; (simp only [h]) <;> rfl
theorem sqrt_of_nan1 {a : Bits fmt} {r : Bits fmt × Flags} (h : P.nan.nan1 (f := fmt) a = some r) :
    IEEEFloat.Spec.sqrt P fmt rm a = r := by
  unfold IEEEFloat.Spec.sqrt Policy.unpack1; rw [hfl]; (simp only [h]) <;> rfl
/-- With a selected NaN, `fma` returns it, or the default NaN for a
`0 × ∞ + qNaN` when the policy asks for that. -/
theorem fma_of_nan3 {x y z : Bits fmt} {r : Bits fmt × Flags} (h : P.nan.nan3 (f := fmt) x y z = some r) :
    IEEEFloat.Spec.fma P fmt rm x y z = r ∨ IEEEFloat.Spec.fma P fmt rm x y z = P.invalid fmt := by
  unfold IEEEFloat.Spec.fma Policy.unpack3; rw [hfl]; simp only [h]
  generalize (P.fmaZeroInfQNaN && _ && _ && _ && _) = c
  cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

end

private theorem any_pair {α : Type} (p : α → Bool) (x y : α) : [x, y].any p = (p x || p y) := by simp
private theorem any_single {α : Type} (p : α → Bool) (x : α) : [x].any p = p x := by simp

theorem nan2_some {a b : Bits fmt} (h : (Bits.isNaN (f := fmt) a || Bits.isNaN (f := fmt) b) = true) :
    ∃ r, f128Policy.nan.nan2 (f := fmt) a b = some r := by
  cases ha : Bits.isNaN (f := fmt) a
  · rw [ha, Bool.false_or] at h
    exact C.selectNaN_isSome (dn := false) (ops := ([a, b] : List (Bits fmt))) (a := b) (by simp) h
  · exact C.selectNaN_isSome (dn := false) (ops := ([a, b] : List (Bits fmt))) (a := a) (by simp) ha

/-- With a NaN operand, `+` returns a quiet NaN (A64 NaN selection), raising
invalid exactly when an operand is signalling. -/
theorem addWith_of_isNaN (rm : RoundingMode) {a b : F128} (h : (a.isNaN || b.isNaN) = true) :
    (addWith rm a b).1.isQNaN = true ∧ (addWith rm a b).2 = { invalid := a.isSNaN || b.isSNaN } := by
  obtain ⟨r, hr⟩ := nan2_some h
  have e := add_of_nan2 f128Policy rfl rm (a := a.toBits) (b := b.toBits) hr
  show (IEEEFloat.F128.ofBits _).isQNaN = true ∧ _
  rw [IEEEFloat.F128.isQNaN_ofBits]
  show Bits.isQNaN (f := fmt) (IEEEFloat.Spec.add f128Policy fmt rm a.toBits b.toBits).1 = true ∧
    (IEEEFloat.Spec.add f128Policy fmt rm a.toBits b.toBits).2 = _
  rw [e]
  refine ⟨C.selectNaN_isQNaN Format.binary128_wf hr, ?_⟩
  rw [selectNaN_flags hr]
  exact congrArg (fun b => ({ invalid := b } : Flags)) (any_pair _ _ _)

theorem subWith_of_isNaN (rm : RoundingMode) {a b : F128} (h : (a.isNaN || b.isNaN) = true) :
    (subWith rm a b).1.isQNaN = true ∧ (subWith rm a b).2 = { invalid := a.isSNaN || b.isSNaN } := by
  obtain ⟨r, hr⟩ := nan2_some h
  have e := sub_of_nan2 f128Policy rfl rm (a := a.toBits) (b := b.toBits) hr
  show (IEEEFloat.F128.ofBits _).isQNaN = true ∧ _
  rw [IEEEFloat.F128.isQNaN_ofBits]
  show Bits.isQNaN (f := fmt) (IEEEFloat.Spec.sub f128Policy fmt rm a.toBits b.toBits).1 = true ∧
    (IEEEFloat.Spec.sub f128Policy fmt rm a.toBits b.toBits).2 = _
  rw [e]
  refine ⟨C.selectNaN_isQNaN Format.binary128_wf hr, ?_⟩
  rw [selectNaN_flags hr]
  exact congrArg (fun b => ({ invalid := b } : Flags)) (any_pair _ _ _)

theorem mulWith_of_isNaN (rm : RoundingMode) {a b : F128} (h : (a.isNaN || b.isNaN) = true) :
    (mulWith rm a b).1.isQNaN = true ∧ (mulWith rm a b).2 = { invalid := a.isSNaN || b.isSNaN } := by
  obtain ⟨r, hr⟩ := nan2_some h
  have e := mul_of_nan2 f128Policy rfl rm (a := a.toBits) (b := b.toBits) hr
  show (IEEEFloat.F128.ofBits _).isQNaN = true ∧ _
  rw [IEEEFloat.F128.isQNaN_ofBits]
  show Bits.isQNaN (f := fmt) (IEEEFloat.Spec.mul f128Policy fmt rm a.toBits b.toBits).1 = true ∧
    (IEEEFloat.Spec.mul f128Policy fmt rm a.toBits b.toBits).2 = _
  rw [e]
  refine ⟨C.selectNaN_isQNaN Format.binary128_wf hr, ?_⟩
  rw [selectNaN_flags hr]
  exact congrArg (fun b => ({ invalid := b } : Flags)) (any_pair _ _ _)

theorem divWith_of_isNaN (rm : RoundingMode) {a b : F128} (h : (a.isNaN || b.isNaN) = true) :
    (divWith rm a b).1.isQNaN = true ∧ (divWith rm a b).2 = { invalid := a.isSNaN || b.isSNaN } := by
  obtain ⟨r, hr⟩ := nan2_some h
  have e := div_of_nan2 f128Policy rfl rm (a := a.toBits) (b := b.toBits) hr
  show (IEEEFloat.F128.ofBits _).isQNaN = true ∧ _
  rw [IEEEFloat.F128.isQNaN_ofBits]
  show Bits.isQNaN (f := fmt) (IEEEFloat.Spec.div f128Policy fmt rm a.toBits b.toBits).1 = true ∧
    (IEEEFloat.Spec.div f128Policy fmt rm a.toBits b.toBits).2 = _
  rw [e]
  refine ⟨C.selectNaN_isQNaN Format.binary128_wf hr, ?_⟩
  rw [selectNaN_flags hr]
  exact congrArg (fun b => ({ invalid := b } : Flags)) (any_pair _ _ _)

theorem sqrtWith_of_isNaN (rm : RoundingMode) {a : F128} (h : a.isNaN = true) :
    (sqrtWith rm a).1.isQNaN = true ∧ (sqrtWith rm a).2 = { invalid := a.isSNaN } := by
  obtain ⟨r, hr⟩ := C.selectNaN_isSome (dn := false) (ops := ([a.toBits] : List (Bits fmt)))
    (a := a.toBits) (List.mem_singleton.2 rfl) h
  have e := sqrt_of_nan1 f128SqrtPolicy rfl rm (a := a.toBits) hr
  show (IEEEFloat.F128.ofBits _).isQNaN = true ∧ _
  rw [IEEEFloat.F128.isQNaN_ofBits]
  show Bits.isQNaN (f := fmt) (IEEEFloat.Spec.sqrt f128SqrtPolicy fmt rm a.toBits).1 = true ∧
    (IEEEFloat.Spec.sqrt f128SqrtPolicy fmt rm a.toBits).2 = _
  rw [e]
  refine ⟨C.selectNaN_isQNaN Format.binary128_wf hr, ?_⟩
  rw [selectNaN_flags hr]
  exact congrArg (fun b => ({ invalid := b } : Flags)) (any_single _ _)

/-! ## Exact widening -/

/-- An exact rounding under `f128Policy` is the plain rounding. -/
theorem round_f128Policy {g : Format} (rm : RoundingMode) {q : Rat} (h : (round g rm q).2 = {}) :
    f128Policy.round g rm q = round g rm q := by
  unfold Policy.round
  show (bif false && _ then _ else roundWith .beforeRounding g rm q) = _
  rw [Bool.false_and, Bool.cond_false, roundWith_eq]
  exact Prod.ext rfl (by rw [h]; rfl)

theorem toRat?_of_isFinite {g : Format} {v : Value g} (h : v.isFinite = true) :
    v.toRat? = some v.rat := by
  cases v with
  | finite => rfl
  | _ => simp [Value.isFinite] at h

section Widen
variable {src dst : Format} (hsrc : src.WF) (hdst : dst.WF) (hp : src.p ≤ dst.p) (he : src.e ≤ dst.e)
include hsrc hdst hp he

/-- **Widening is exact** under `f128Policy`: a finite operand converts to a
finite encoding of the same value and sign, raising nothing, in every
rounding mode. -/
theorem convert_widen_finite (rm : RoundingMode) {a : Bits src} (hfin : a.isFinite = true) :
    (IEEEFloat.Spec.convert f128Policy rm src dst a).2 = {} ∧
      (decode (IEEEFloat.Spec.convert f128Policy rm src dst a).1).rat = (decode a).rat ∧
      (decode (IEEEFloat.Spec.convert f128Policy rm src dst a).1).sign = (decode a).sign ∧
      (decode (IEEEFloat.Spec.convert f128Policy rm src dst a).1).isFinite = true := by
  rw [IEEEFloat.Spec.convert_of_isFinite rfl rfl hfin]
  show (Policy.finite f128Policy dst rm _ _).2 ||| {} = {} ∧ _
  rw [Flags.or_empty]
  unfold Policy.finite
  split
  · rename_i h0
    have hv := C.zero_valid hdst (decode a).sign
    rw [decode_encode hv]
    refine ⟨rfl, ?_, rfl, rfl⟩
    rw [h0]; simp [Value.zero, Value.rat, Value.toRat?, Value.sig]
  · rename_i h0
    have hrep : Representable dst (decode a).rat :=
      Representable.widen hsrc hdst hp he ⟨_, decode_valid a, toRat?_of_isFinite hfin⟩
    obtain ⟨be, m, h1, h2, h3, hfl⟩ := round_of_representable hdst rm hrep h0
    unfold Policy.roundBits
    rw [round_f128Policy rm hfl]
    generalize hR : round dst rm (decode a).rat = R at h1 h3 hfl
    obtain ⟨R1, R2⟩ := R
    simp only at h1 h3 hfl ⊢
    subst h1 hfl
    rw [decode_encode h2]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · have hr : ∀ {v : Value dst} {q : Rat}, v.toRat? = some q → v.rat = q := by
        intro v q h; unfold Value.rat; rw [h]; rfl
      exact hr h3
    · show decide ((decode a).rat < 0) = (decode a).sign
      have hq := toRat?_of_isFinite hfin
      generalize decode a = x at hq h0 ⊢
      cases x with
      | finite s be m => exact Value.sign_eq_of_toRat? hq h0
      | _ => simp [Value.toRat?] at hq

omit hsrc hdst hp he in
theorem convert_inf (rm : RoundingMode) {a : Bits src} {s : Bool} (h : decode a = .inf s) :
    IEEEFloat.Spec.convert f128Policy rm src dst a = (encode (Value.inf s), {}) := by
  unfold IEEEFloat.Spec.convert Policy.unpack1
  show (match decode a with
    | .nan _ _ => _ | .inf s => ((encode (Value.inf s) : Bits dst), ({} : Flags)) | x => _) = _
  rw [h]

/-- **Widening then narrowing is the identity** on every non-NaN encoding,
in every pair of rounding modes, with no flags from either step. -/
theorem convert_widen_narrow (rm rm' : RoundingMode) {a : Bits src} (ha : a.isNaN = false) :
    (IEEEFloat.Spec.convert f128Policy rm src dst a).2 = {} ∧
      IEEEFloat.Spec.convert f128Policy rm' dst src (IEEEFloat.Spec.convert f128Policy rm src dst a).1 =
        (a, {}) := by
  cases hi : a.isInf
  · have hfin : a.isFinite = true := Bits.isFinite_of_not ha hi
    obtain ⟨h1, h2, h3, h4⟩ := convert_widen_finite hsrc hdst hp he rm hfin
    refine ⟨h1, ?_⟩
    generalize IEEEFloat.Spec.convert f128Policy rm src dst a = r at h1 h2 h3 h4
    rw [IEEEFloat.Spec.convert_of_isFinite (dst := src) rfl rfl h4, h2, h3]
    show ((Policy.finite f128Policy src rm' _ _).1, (Policy.finite f128Policy src rm' _ _).2 ||| {}) = _
    rw [Flags.or_empty]
    unfold Policy.finite
    split
    · rename_i h0
      have hz := IEEEFloat.Spec.isZero_of_rat_eq_zero hfin h0
      conv => rhs; rw [IEEEFloat.Spec.eq_zero_of_isZero hsrc hz]
      rw [IEEEFloat.Ref.decode_sign]; rfl
    · rename_i h0
      have hr := roundBits_rat hsrc rm' a hfin h0
      have hfl : (round src rm' (decode a).rat).2 = {} := congrArg Prod.snd hr
      unfold Policy.roundBits
      rw [round_f128Policy rm' hfl]
      exact hr
  · have hd := AArch64Float.decode_eq_inf hi
    rw [convert_inf rm hd]
    refine ⟨rfl, ?_⟩
    rw [convert_inf (src := dst) (dst := src) rm' (decode_encode (v := (Value.inf a.sign : Value dst)) trivial)]
    conv => rhs; rw [← encode_decode a, hd]

end Widen

variable (rm : RoundingMode)

/-- `(long double) d` is exact: no flags, and narrowing back in any rounding
mode gives `d` again, without flags. -/
theorem ofF64With_exact {a : F64} (ha : a.isNaN = false) :
    (ofF64With a).2 = {} ∧ toF64With rm (ofF64With a).1 = (a, {}) := by
  obtain ⟨h1, h2⟩ := convert_widen_narrow Format.binary64_wf Format.binary128_wf (by decide) (by decide)
    .nearestEven rm (a := a.toBits) ha
  refine ⟨h1, ?_⟩
  show F64.lift (IEEEFloat.Spec.convert f128Policy rm fmt Format.binary64
    (IEEEFloat.F128.ofBits (IEEEFloat.Spec.convert f128Policy .nearestEven Format.binary64 fmt a.toBits).1).toBits) = _
  rw [IEEEFloat.F128.toBits_ofBits (IEEEFloat.Spec.convert f128Policy .nearestEven Format.binary64 fmt a.toBits).1, h2]
  rfl
theorem ofF32With_exact {a : F32} (ha : a.isNaN = false) :
    (ofF32With a).2 = {} ∧ toF32With rm (ofF32With a).1 = (a, {}) := by
  obtain ⟨h1, h2⟩ := convert_widen_narrow Format.binary32_wf Format.binary128_wf (by decide) (by decide)
    .nearestEven rm (a := a.toBits) ha
  refine ⟨h1, ?_⟩
  show F32.lift (IEEEFloat.Spec.convert f128Policy rm fmt Format.binary32
    (IEEEFloat.F128.ofBits (IEEEFloat.Spec.convert f128Policy .nearestEven Format.binary32 fmt a.toBits).1).toBits) = _
  rw [IEEEFloat.F128.toBits_ofBits (IEEEFloat.Spec.convert f128Policy .nearestEven Format.binary32 fmt a.toBits).1, h2]
  rfl
theorem ofF16With_exact {a : F16} (ha : a.isNaN = false) :
    (ofF16With a).2 = {} ∧ toF16With rm (ofF16With a).1 = (a, {}) := by
  obtain ⟨h1, h2⟩ := convert_widen_narrow Format.binary16_wf Format.binary128_wf (by decide) (by decide)
    .nearestEven rm (a := a.toBits) ha
  refine ⟨h1, ?_⟩
  show F16.lift (IEEEFloat.Spec.convert f128Policy rm fmt Format.binary16
    (IEEEFloat.F128.ofBits (IEEEFloat.Spec.convert f128Policy .nearestEven Format.binary16 fmt a.toBits).1).toBits) = _
  rw [IEEEFloat.F128.toBits_ofBits (IEEEFloat.Spec.convert f128Policy .nearestEven Format.binary16 fmt a.toBits).1, h2]
  rfl

omit rm in
theorem toF64_ofF64 {a : F64} (ha : a.isNaN = false) : toF64 (ofF64 a) = a :=
  congrArg Prod.fst (ofF64With_exact .nearestEven ha).2
omit rm in
theorem toF32_ofF32 {a : F32} (ha : a.isNaN = false) : toF32 (ofF32 a) = a :=
  congrArg Prod.fst (ofF32With_exact .nearestEven ha).2
omit rm in
theorem toF16_ofF16 {a : F16} (ha : a.isNaN = false) : toF16 (ofF16 a) = a :=
  congrArg Prod.fst (ofF16With_exact .nearestEven ha).2

/-- **Widening a NaN** quiets it (`FPConvertNaN`): a quiet NaN with the sign
kept and the payload shifted up, with invalid exactly for a signalling
one. -/
theorem ofF64With_nan {a : F64} (ha : a.isNaN = true) :
    ofF64With a = lift (AArch64Float.convertNaN false Format.binary64 fmt a.toBits) ∧
      (ofF64With a).1.isQNaN = true := by
  have h : ofF64With a = lift (AArch64Float.convertNaN false Format.binary64 fmt a.toBits) := by
    rw [ofF64With_eq_fcvt]; exact congrArg lift (fcvt_nan Env.default rfl ha)
  refine ⟨h, ?_⟩
  rw [h]
  exact (IEEEFloat.F128.isQNaN_ofBits _).trans
    (C.convertNaN_isQNaN (src := Format.binary64) Format.binary128_wf false a.toBits)

/-- A signalling NaN through widening and narrowing comes back quieted, sign
and payload kept, with invalid from the widening only. -/
example : ofF64With (F64.ofBits 0xFFF0000000000001#64) =
      (IEEEFloat.F128.ofBits (0xFFFF8000000000000000000000000000#128 ||| (1 <<< 60)), { invalid := true }) ∧
    toF64With .nearestEven (ofF64 (F64.ofBits 0xFFF0000000000001#64)) =
      (F64.ofBits 0xFFF8000000000001#64, {}) := by
  decide +kernel

/-! ## Exact integers -/

/-- **Integers of magnitude at most `2^113` are exact** at binary128: in
every rounding mode the conversion gives the integer and raises nothing. -/
theorem ofInt_exact (rm : RoundingMode) {n : Int} (hn : n.natAbs ≤ 2 ^ 113) :
    (IEEEFloat.Spec.ofInt f128Policy fmt rm n).1.toRat? = some (n : Rat) ∧
      (IEEEFloat.Spec.ofInt f128Policy fmt rm n).2 = {} := by
  have hrep : Representable fmt (n : Rat) :=
    representable_int_of_natAbs_le_two_pow Format.binary128_wf (by decide) hn
  unfold IEEEFloat.Spec.ofInt Policy.finite
  split
  · rename_i h0
    refine ⟨?_, rfl⟩
    unfold Bits.toRat?
    rw [decode_encode (C.zero_valid Format.binary128_wf false), h0]
    simp [Value.zero, Value.toRat?, Value.sig]
  · rename_i h0
    obtain ⟨be, m, h1, h2, h3, hfl⟩ := round_of_representable Format.binary128_wf rm hrep h0
    unfold Policy.roundBits
    rw [round_f128Policy rm hfl]
    generalize hR : round fmt rm (n : Rat) = R at h1 h3 hfl
    obtain ⟨R1, R2⟩ := R
    simp only at h1 h3 hfl ⊢
    refine ⟨?_, hfl⟩
    unfold Bits.toRat?; rw [h1, decode_encode h2, ← h1, h3]

/-- Every 32- and 64-bit integer, signed or unsigned, converts exactly. -/
theorem ofInt64With_exact (x : Int64) :
    (ofInt64With x).1.toRat? = some (x.toInt : Rat) ∧ (ofInt64With x).2 = {} := by
  have h := ofInt_exact .nearestEven (n := x.toInt) (by have := Int64.le_toInt x; have := Int64.toInt_lt x; simp at *; lia)
  exact ⟨(IEEEFloat.F128.toRat?_ofBits _).trans h.1, h.2⟩
theorem ofUInt64With_exact (x : UInt64) :
    (ofUInt64With x).1.toRat? = some ((x.toNat : Int) : Rat) ∧ (ofUInt64With x).2 = {} := by
  have h := ofInt_exact .nearestEven (n := (x.toNat : Int)) (by have := x.toNat_lt; simp; lia)
  exact ⟨(IEEEFloat.F128.toRat?_ofBits _).trans h.1, h.2⟩
theorem ofInt32With_exact (x : Int32) :
    (ofInt32With x).1.toRat? = some (x.toInt : Rat) ∧ (ofInt32With x).2 = {} := by
  have h := ofInt_exact .nearestEven (n := x.toInt) (by have := Int32.le_toInt x; have := Int32.toInt_lt x; simp at *; lia)
  exact ⟨(IEEEFloat.F128.toRat?_ofBits _).trans h.1, h.2⟩
theorem ofUInt32With_exact (x : UInt32) :
    (ofUInt32With x).1.toRat? = some ((x.toNat : Int) : Rat) ∧ (ofUInt32With x).2 = {} := by
  have h := ofInt_exact .nearestEven (n := (x.toNat : Int)) (by have := x.toNat_lt; simp; lia)
  exact ⟨(IEEEFloat.F128.toRat?_ofBits _).trans h.1, h.2⟩

/-- The 113-bit threshold: `2^113` converts exactly, `2^113 + 1` (114
significant bits) rounds to it, inexact. -/
theorem ofUInt128_two_pow_113_add_one :
    ofUInt128With .nearestEven (1 <<< 113) = (IEEEFloat.F128.ofBits 0x40700000000000000000000000000000#128, {}) ∧
      ofUInt128With .nearestEven ((1 <<< 113) + 1) =
        (IEEEFloat.F128.ofBits 0x40700000000000000000000000000000#128, { precision := true }) := by
  decide +kernel

/-! ## Double rounding -/

/-- **binary128 is a round-to-odd intermediate for binary64**
(`113 ≥ 53 + 2`, and its exponent range covers binary64's): rounding to odd
at binary128 and then to binary64 in any mode is rounding once, value and
flags. -/
theorem round_round_odd_binary64 (rm : RoundingMode) (q : Rat) :
    round Format.binary64 rm (round Format.binary128 .odd q).1.rat = round Format.binary64 rm q :=
  round_round_odd Format.binary64_wf Format.binary128_wf (by decide) (by decide +kernel)
    (by decide +kernel) rm q

/-- The same for binary32. -/
theorem round_round_odd_binary32 (rm : RoundingMode) (q : Rat) :
    round Format.binary32 rm (round Format.binary128 .odd q).1.rat = round Format.binary32 rm q :=
  round_round_odd Format.binary32_wf Format.binary128_wf (by decide) (by decide +kernel)
    (by decide +kernel) rm q

/-- The same for binary16. -/
theorem round_round_odd_binary16 (rm : RoundingMode) (q : Rat) :
    round Format.binary16 rm (round Format.binary128 .odd q).1.rat = round Format.binary16 rm q :=
  round_round_odd Format.binary16_wf Format.binary128_wf (by decide) (by decide +kernel)
    (by decide +kernel) rm q

end F128

end AArch64Float
