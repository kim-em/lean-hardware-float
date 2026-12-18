/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Theory.Unpack

@[expose] public section

/-!
# A64 comparisons

`fcmp`/`fcmpe` (`FPCompare`) and the IEEE predicates compare the *unpacked*
operands (`unpacked env a`: with `FZ`, or `FZ16` for half, a subnormal is the
zero of its sign) with the four-way `IEEEFloat.Spec.cmp`:

* `fpCompare_eq`, `fcmp_eq`, `fcmpe_eq`: the `NZCV` result is
  `Spec.nzcv (cmp (unpacked env a) (unpacked env b))`; the flags are invalid
  (`fcmp`: a signalling NaN operand, `fcmpe`: any NaN operand) and `IDC`
  exactly when an operand is flushed under `FZ` (not for half), nothing
  else.  With input flushing off the operands are `a` and `b` themselves
  (`fcmp_fst_of_flushes_false`);
* each pair is exactly one of less, equal, greater, unordered
  (`fcmp_cases`), unordered exactly when an operand is a NaN;
* the `NZCV` bits: `N` iff less, `Z` iff equal, `C` iff not less (greater,
  equal or unordered), `V` iff unordered (`fcmp_n`, `fcmp_z`, `fcmp_c`,
  `fcmp_v`; the same for `fcmpe`), with the semantic forms for finite
  operands (`fcmp_n_iff_of_finite`, …);
* the IEEE predicates `IEEEFloat.Spec.eq/lt/le/unordered` at
  `aarch64Policy env` in terms of the same
  classification, with their flags (`eq_eq`, `lt_eq`, `le_eq`,
  `unordered_eq`), and their relationships (`le_fst`, `lt_swap_iff`,
  `eq_comm'`, `eq_refl_of_not_isNaN`, `lt_irrefl`, `fcmp_swap`);
* with `FZ = 1`, a single (or any non-half) subnormal compares equal to a
  zero and raises `IDC` (`fcmp_subnormal_zero_fz`, and the concrete
  `F32.cmpEnv_subnormal_zero_fz`: `0110` with `IDC`).
-/

namespace AArch64Float

open IEEEFloat

variable {f : Format}

/-! ## The `NZCV` image of a comparison result -/

/-- `N` (bit 3): less. -/
theorem nzcv_n (c : IEEEFloat.Spec.Cmp) : (Spec.nzcv c).getLsbD 3 = (c == .lt) := by
  cases c <;> decide
/-- `Z` (bit 2): equal. -/
theorem nzcv_z (c : IEEEFloat.Spec.Cmp) : (Spec.nzcv c).getLsbD 2 = (c == .eq) := by
  cases c <;> decide
/-- `C` (bit 1): not less (greater, equal or unordered). -/
theorem nzcv_c (c : IEEEFloat.Spec.Cmp) : (Spec.nzcv c).getLsbD 1 = (c != .lt) := by
  cases c <;> decide
/-- `V` (bit 0): unordered. -/
theorem nzcv_v (c : IEEEFloat.Spec.Cmp) : (Spec.nzcv c).getLsbD 0 = (c == .unordered) := by
  cases c <;> decide

/-- The four `NZCV` values are distinct, so the result determines the
comparison. -/
theorem nzcv_injective {c d : IEEEFloat.Spec.Cmp} (h : Spec.nzcv c = Spec.nzcv d) : c = d := by
  cases c <;> cases d <;> first | rfl | (revert h; decide)

theorem nzcv_eq_iff (c d : IEEEFloat.Spec.Cmp) : Spec.nzcv c = Spec.nzcv d ↔ c = d :=
  ⟨nzcv_injective, fun h => h ▸ rfl⟩

/-- `N` and `Z` are never both set, nor `N` and `C`, nor `N` and `V`: the
bits not shown are 0. -/
theorem nzcv_eq_bits (c : IEEEFloat.Spec.Cmp) :
    Spec.nzcv c = (if c == .lt then 0b1000 else 0) + (if c == .eq then 0b0100 else 0) +
      (if c != .lt then 0b0010 else 0) + (if c == .unordered then 0b0001 else 0) := by
  cases c <;> decide

/-! ## `fcmp` and `fcmpe` -/

section
variable [hf : f.IsWF] (env : Env) (a b : Bits f)

/-- The core comparison under the A64 policy: `cmp` of the unpacked operands,
invalid for a signalling NaN (or any NaN if `signaling`), `IDC` for an operand
flushed under `FZ`, no other flag. -/
theorem core_compare_eq (signaling : Bool) :
    IEEEFloat.Spec.compare (aarch64Policy env) f signaling a b =
      (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b),
        { invalid := bif signaling then a.isNaN || b.isNaN else a.isSNaN || b.isSNaN,
          denormal := decide (f ≠ Format.binary16) && env.fz && (a.isSubnormal || b.isSubnormal) }) := by
  unfold IEEEFloat.Spec.compare
  rw [unpack2_eq]
  simp only [IEEEFloat.Spec.cmpFlags, isNaN_unpacked, isSNaN_unpacked, unpackFlags]
  refine Prod.ext rfl ?_
  simp only [HOr.hOr, OrOp.or]
  show Flags.mk _ _ _ _ _ _ = Flags.mk _ _ _ _ _ _
  congr 1
  · cases signaling <;> simp
  · show (false && _ || _ || _) = _
    cases decide (f ≠ Format.binary16) <;> cases env.fz <;> simp

/-- **`FPCompare`**: the `NZCV` of the comparison of the unpacked operands;
invalid for a signalling NaN (or any NaN if `signalNaNs`), `IDC` for an
operand flushed under `FZ`, no other flag. -/
theorem fpCompare_eq (signalNaNs : Bool) :
    Spec.fpCompare f env signalNaNs a b =
      (Spec.nzcv (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b)),
        { invalid := bif signalNaNs then a.isNaN || b.isNaN else a.isSNaN || b.isSNaN,
          denormal := decide (f ≠ Format.binary16) && env.fz && (a.isSubnormal || b.isSubnormal) }) := by
  unfold Spec.fpCompare; rw [core_compare_eq]

theorem fcmp_eq :
    Spec.fcmp f env a b =
      (Spec.nzcv (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b)),
        { invalid := a.isSNaN || b.isSNaN,
          denormal := decide (f ≠ Format.binary16) && env.fz && (a.isSubnormal || b.isSubnormal) }) :=
  fpCompare_eq env a b false

theorem fcmpe_eq :
    Spec.fcmpe f env a b =
      (Spec.nzcv (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b)),
        { invalid := a.isNaN || b.isNaN,
          denormal := decide (f ≠ Format.binary16) && env.fz && (a.isSubnormal || b.isSubnormal) }) :=
  fpCompare_eq env a b true

theorem fcmpe_fst : (Spec.fcmpe f env a b).1 = (Spec.fcmp f env a b).1 := by
  rw [fcmp_eq, fcmpe_eq]

/-- `fcmp` raises invalid only for a signalling NaN operand. -/
theorem fcmp_invalid : (Spec.fcmp f env a b).2.invalid = (a.isSNaN || b.isSNaN) := by
  rw [fcmp_eq]

/-- `fcmpe` raises invalid for any NaN operand. -/
theorem fcmpe_invalid : (Spec.fcmpe f env a b).2.invalid = (a.isNaN || b.isNaN) := by
  rw [fcmpe_eq]

/-- `IDC` exactly when an operand is flushed: a subnormal under `FZ`, for
any format but half (`FZ16` flushes without `IDC`). -/
theorem fcmp_idc : (Spec.fcmp f env a b).2.denormal =
    (decide (f ≠ Format.binary16) && env.fz && (a.isSubnormal || b.isSubnormal)) := by
  rw [fcmp_eq]

theorem fcmpe_idc : (Spec.fcmpe f env a b).2.denormal =
    (decide (f ≠ Format.binary16) && env.fz && (a.isSubnormal || b.isSubnormal)) := by
  rw [fcmpe_eq]

/-- With input flushing off (`FZ = 0`, or `FZ16 = 0` for half) the operands
are compared as they are. -/
theorem fcmp_fst_of_flushes_false (h : flushes env f = false) :
    (Spec.fcmp f env a b).1 = Spec.nzcv (IEEEFloat.Spec.cmp f a b) := by
  rw [fcmp_eq, unpacked_of_flushes_false h, unpacked_of_flushes_false h]

/-- An operand that is not subnormal is compared as it is. -/
theorem fcmp_fst_of_not_isSubnormal (ha : a.isSubnormal = false) (hb : b.isSubnormal = false) :
    (Spec.fcmp f env a b).1 = Spec.nzcv (IEEEFloat.Spec.cmp f a b) := by
  rw [fcmp_eq, unpacked_of_not_isSubnormal env ha, unpacked_of_not_isSubnormal env hb]

/-- **Exactly one of less, equal, greater, unordered**, read off the `NZCV`
value: `1000`, `0110`, `0010`, `0011` (these four values are distinct). -/
theorem fcmp_cases :
    let c := IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b)
    ((Spec.fcmp f env a b).1 = 0b1000 ∧ c = .lt) ∨ ((Spec.fcmp f env a b).1 = 0b0110 ∧ c = .eq) ∨
    ((Spec.fcmp f env a b).1 = 0b0010 ∧ c = .gt) ∨
    ((Spec.fcmp f env a b).1 = 0b0011 ∧ c = .unordered) := by
  rw [fcmp_eq]
  cases IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) <;> simp [Spec.nzcv]

/-- Unordered exactly when an operand is a NaN. -/
theorem cmp_unpacked_unordered_iff :
    IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .unordered ↔
      a.isNaN = true ∨ b.isNaN = true := by
  rw [IEEEFloat.Spec.cmp_unordered_iff, isNaN_unpacked, isNaN_unpacked]

/-- `N`: less. -/
theorem fcmp_n : (Spec.fcmp f env a b).1.getLsbD 3 = true ↔
    IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .lt := by
  rw [fcmp_eq, nzcv_n]; simp

/-- `Z`: equal. -/
theorem fcmp_z : (Spec.fcmp f env a b).1.getLsbD 2 = true ↔
    IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .eq := by
  rw [fcmp_eq, nzcv_z]; simp

/-- `C`: not less, that is greater, equal or unordered. -/
theorem fcmp_c : (Spec.fcmp f env a b).1.getLsbD 1 = true ↔
    (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .gt ∨
      IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .eq ∨
      IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .unordered) := by
  rw [fcmp_eq, nzcv_c]
  cases IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) <;> simp

/-- `V`: unordered, that is an operand is a NaN. -/
theorem fcmp_v : (Spec.fcmp f env a b).1.getLsbD 0 = true ↔ a.isNaN = true ∨ b.isNaN = true := by
  rw [fcmp_eq, nzcv_v, ← cmp_unpacked_unordered_iff env a b]; simp

theorem fcmpe_n : (Spec.fcmpe f env a b).1.getLsbD 3 = true ↔
    IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .lt := by
  rw [fcmpe_fst]; exact fcmp_n env a b
theorem fcmpe_z : (Spec.fcmpe f env a b).1.getLsbD 2 = true ↔
    IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .eq := by
  rw [fcmpe_fst]; exact fcmp_z env a b
theorem fcmpe_c : (Spec.fcmpe f env a b).1.getLsbD 1 = true ↔
    (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .gt ∨
      IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .eq ∨
      IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .unordered) := by
  rw [fcmpe_fst]; exact fcmp_c env a b
theorem fcmpe_v : (Spec.fcmpe f env a b).1.getLsbD 0 = true ↔ a.isNaN = true ∨ b.isNaN = true := by
  rw [fcmpe_fst]; exact fcmp_v env a b

/-! ### Semantic forms on finite operands -/

section
variable {a b} (ha : a.isFinite = true) (hb : b.isFinite = true)
include ha hb

/-- `N` on finite operands: the value of the unpacked `a` (`0` if flushed,
`rat_unpacked`) is less than that of the unpacked `b`. -/
theorem fcmp_n_iff_of_finite : (Spec.fcmp f env a b).1.getLsbD 3 = true ↔
    (decode (unpacked env a)).rat < (decode (unpacked env b)).rat := by
  rw [fcmp_n, IEEEFloat.Spec.cmp_lt_iff_of_finite (by rw [isFinite_unpacked]; exact ha)
    (by rw [isFinite_unpacked]; exact hb)]

/-- `Z` on finite operands: equal values (so `-0 = +0`, and under flushing a
subnormal equals a zero). -/
theorem fcmp_z_iff_of_finite : (Spec.fcmp f env a b).1.getLsbD 2 = true ↔
    (decode (unpacked env a)).rat = (decode (unpacked env b)).rat := by
  rw [fcmp_z, IEEEFloat.Spec.cmp_eq_iff_of_finite (by rw [isFinite_unpacked]; exact ha)
    (by rw [isFinite_unpacked]; exact hb)]

/-- `C` on finite operands: not less. -/
theorem fcmp_c_iff_of_finite : (Spec.fcmp f env a b).1.getLsbD 1 = true ↔
    ¬ (decode (unpacked env a)).rat < (decode (unpacked env b)).rat := by
  rw [fcmp_eq, nzcv_c, ← fcmp_n_iff_of_finite env ha hb, fcmp_eq, nzcv_n]
  cases IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) <;> simp

end

/-! ### Symmetry -/

/-- Exchanging the operands swaps less and greater; the flags are the same. -/
theorem fcmp_swap :
    Spec.fcmp f env b a =
      (Spec.nzcv (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b)).swap,
        (Spec.fcmp f env a b).2) := by
  rw [fcmp_eq, fcmp_eq, IEEEFloat.Spec.cmp_swap (unpacked env a)]
  simp only [Bool.or_comm]

theorem fcmpe_swap :
    Spec.fcmpe f env b a =
      (Spec.nzcv (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b)).swap,
        (Spec.fcmpe f env a b).2) := by
  rw [fcmpe_eq, fcmpe_eq, IEEEFloat.Spec.cmp_swap (unpacked env a)]
  simp only [Bool.or_comm]

/-! ### Flushed subnormals -/

/-- With `FZ = 1`, a subnormal of a format other than half compares equal to
any zero (it is unpacked as a zero), raising `IDC` and nothing else. -/
theorem fcmp_subnormal_zero_fz (hf16 : f ≠ Format.binary16) (hfz : env.fz = true)
    {a b : Bits f} (ha : a.isSubnormal = true) (hb : b.isZero = true) :
    Spec.fcmp f env a b = (0b0110, { denormal := true }) := by
  have hfl : flushes env f = true := by simp [flushes, hf16, hfz]
  have hbs : b.isSubnormal = false := by
    cases h : b.isSubnormal
    · rfl
    · rw [isZero_eq_false_of_isSubnormal h] at hb; cases hb
  have hbn : b.isNaN = false := Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero hb)
  have han : a.isNaN = false := Bits.isNaN_eq_false_of_isFinite (isFinite_of_isSubnormal ha)
  rw [fcmp_eq, unpacked_of_isSubnormal hfl ha, unpacked_of_not_isSubnormal env hbs,
    IEEEFloat.Spec.cmp_of_isZero (IEEEFloat.Spec.zero_isZero hf.wf _) hb,
    Bits.isSNaN_of_not_isNaN han, Bits.isSNaN_of_not_isNaN hbn, ha]
  simp [hf16, hfz, Spec.nzcv]

/-! ## The IEEE predicates -/

/-- `compareQuietEqual`: equal on the unpacked operands; the `fcmp` flags
(invalid only for a signalling NaN). -/
theorem eq_eq :
    IEEEFloat.Spec.eq (aarch64Policy env) f a b =
      (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) == .eq, (Spec.fcmp f env a b).2) := by
  unfold IEEEFloat.Spec.eq; rw [core_compare_eq, fcmp_eq]; rfl

/-- `compareSignalingLess`: less on the unpacked operands; the `fcmpe` flags
(invalid for any NaN). -/
theorem lt_eq :
    IEEEFloat.Spec.lt (aarch64Policy env) f a b =
      (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) == .lt, (Spec.fcmpe f env a b).2) := by
  unfold IEEEFloat.Spec.lt; rw [core_compare_eq, fcmpe_eq]; rfl

/-- `compareSignalingLessEqual`: less or equal on the unpacked operands; the
`fcmpe` flags. -/
theorem le_eq :
    IEEEFloat.Spec.le (aarch64Policy env) f a b =
      (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) == .lt ||
        IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) == .eq, (Spec.fcmpe f env a b).2) := by
  unfold IEEEFloat.Spec.le; rw [core_compare_eq, fcmpe_eq]; rfl

/-- `compareQuietUnordered`: unordered on the unpacked operands, that is an
operand is a NaN; the `fcmp` flags. -/
theorem unordered_eq :
    IEEEFloat.Spec.unordered (aarch64Policy env) f a b = (a.isNaN || b.isNaN, (Spec.fcmp f env a b).2) := by
  unfold IEEEFloat.Spec.unordered; rw [core_compare_eq, fcmp_eq]
  refine Prod.ext ?_ rfl
  show (IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) == .unordered) = _
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Bool.or_eq_true]
  exact cmp_unpacked_unordered_iff env a b

theorem eq_invalid : (IEEEFloat.Spec.eq (aarch64Policy env) f a b).2.invalid = (a.isSNaN || b.isSNaN) := by
  rw [eq_eq, fcmp_invalid]
theorem unordered_invalid : (IEEEFloat.Spec.unordered (aarch64Policy env) f a b).2.invalid = (a.isSNaN || b.isSNaN) := by
  rw [unordered_eq, fcmp_invalid]
theorem lt_invalid : (IEEEFloat.Spec.lt (aarch64Policy env) f a b).2.invalid = (a.isNaN || b.isNaN) := by
  rw [lt_eq, fcmpe_invalid]
theorem le_invalid : (IEEEFloat.Spec.le (aarch64Policy env) f a b).2.invalid = (a.isNaN || b.isNaN) := by
  rw [le_eq, fcmpe_invalid]

/-! ### Relationships between the predicates -/

/-- `≤` is `<` or `=`. -/
theorem le_fst : (IEEEFloat.Spec.le (aarch64Policy env) f a b).1 = ((IEEEFloat.Spec.lt (aarch64Policy env) f a b).1 || (IEEEFloat.Spec.eq (aarch64Policy env) f a b).1) := by
  rw [le_eq, lt_eq, eq_eq]

/-- `b < a` is "greater" on the unpacked operands. -/
theorem lt_swap_iff : (IEEEFloat.Spec.lt (aarch64Policy env) f b a).1 = true ↔
    IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) = .gt := by
  rw [lt_eq, IEEEFloat.Spec.cmp_swap (unpacked env a)]
  cases IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) <;> simp [IEEEFloat.Spec.Cmp.swap]

theorem eq_comm' : (IEEEFloat.Spec.eq (aarch64Policy env) f a b).1 = (IEEEFloat.Spec.eq (aarch64Policy env) f b a).1 := by
  rw [eq_eq, eq_eq, IEEEFloat.Spec.cmp_swap (unpacked env a)]
  cases IEEEFloat.Spec.cmp f (unpacked env a) (unpacked env b) <;> rfl

/-- Equality is reflexive on non-NaN operands. -/
theorem eq_refl_of_not_isNaN (h : a.isNaN = false) : (IEEEFloat.Spec.eq (aarch64Policy env) f a a).1 = true := by
  rw [eq_eq, IEEEFloat.Spec.cmp_self _ (by rw [isNaN_unpacked]; exact h)]; rfl

/-- A NaN is not equal to itself. -/
theorem eq_self_of_isNaN (h : a.isNaN = true) : (IEEEFloat.Spec.eq (aarch64Policy env) f a a).1 = false := by
  rw [eq_eq, (cmp_unpacked_unordered_iff env a a).2 (.inl h)]; rfl

/-- `<` is irreflexive. -/
theorem lt_irrefl : (IEEEFloat.Spec.lt (aarch64Policy env) f a a).1 = false := by
  rw [lt_eq]
  cases h : a.isNaN
  · rw [IEEEFloat.Spec.cmp_self _ (by rw [isNaN_unpacked]; exact h)]; rfl
  · rw [(cmp_unpacked_unordered_iff env a a).2 (.inl h)]; rfl

/-- `fcmp` read as the predicates: `Z` and not `V` is `eq`, `N` is `lt`. -/
theorem eq_fst_iff_fcmp : (IEEEFloat.Spec.eq (aarch64Policy env) f a b).1 = true ↔ (Spec.fcmp f env a b).1 = 0b0110 := by
  rw [eq_eq, fcmp_eq, show (0b0110 : BitVec 4) = Spec.nzcv .eq from rfl, nzcv_eq_iff]; simp

theorem lt_fst_iff_fcmpe : (IEEEFloat.Spec.lt (aarch64Policy env) f a b).1 = true ↔ (Spec.fcmpe f env a b).1 = 0b1000 := by
  rw [lt_eq, fcmpe_eq, show (0b1000 : BitVec 4) = Spec.nzcv .lt from rfl, nzcv_eq_iff]; simp

end

/-! ## Concrete instances -/

/-- With `FZ = 1`, `fcmp` of the smallest positive single subnormal against
`+0` reports equal (`0110`) and raises `IDC`. -/
theorem F32.cmpEnv_subnormal_zero_fz :
    F32.cmpEnv { fz := true } (.ofBits 0x00000001#32) (.ofBits 0x00000000#32) =
      .ok 0b0110 { denormal := true } := by
  decide +kernel

/-- With `FZ = 0` the same comparison is greater (`0010`), without flags. -/
theorem F32.cmpWith_subnormal_zero :
    F32.cmpWith (.ofBits 0x00000001#32) (.ofBits 0x00000000#32) = (0b0010, {}) := by
  decide +kernel

/-- The same for double precision under `FZ = 1`. -/
theorem F64.cmpEnv_subnormal_zero_fz :
    F64.cmpEnv { fz := true } (.ofBits 0x0000000000000001#64) (.ofBits 0#64) =
      .ok 0b0110 { denormal := true } := by
  decide +kernel

/-- Half precision is flushed by `FZ16`, without `IDC`. -/
theorem F16.cmpEnv_subnormal_zero_fz16 :
    F16.cmpEnv { fz16 := true } (.ofBits 0x0001#16) (.ofBits 0x0000#16) = .ok 0b0110 {} := by
  decide +kernel

/-- `FZ` does not flush half precision. -/
theorem F16.cmpEnv_subnormal_zero_fz :
    F16.cmpEnv { fz := true } (.ofBits 0x0001#16) (.ofBits 0x0000#16) = .ok 0b0010 {} := by
  decide +kernel

end AArch64Float
