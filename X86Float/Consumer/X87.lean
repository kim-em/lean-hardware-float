/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Consumer.FloatToUInt
public import X86Float.X87.Env
public import X86Float.X87.Theory.Basic
public import X86Float.X87.APIEnv
public import X86Float.C.LongDouble.Policy

open IEEEFloat

@[expose] public section

/-!
# The x87 consumer sequences

x86-64 has no x87 instruction for the unsigned 64-bit conversions, and
code for processors without SSE3 has no `fisttp`, so compilers emit
instruction sequences.  Each is written here instruction by instruction
over the x87 specification (`X86Float.X87`) and proved.

* **`uint64 → long double`** (`u64ToF80With`): `fild m64int` of the bits,
  which reads them as a signed integer, then, when the top bit is set, an
  `fadd m32fp` of `2^64`:
  ```
          fild    qword [rsp-8]
          test    rdi, rdi
          jns     .Ldone
          fadd    dword [two64]    ; 0x5F800000
  .Ldone:
  ```
  Every 64-bit integer is exact at the x87 format, so both steps are exact:
  the sequence is `ofInt` of the unsigned value, with no flags and `C1`
  clear, in every rounding control (`u64ToF80With_eq`).
* **`long double → uint64`** (`f80ToU64With`): compare with `2^63`,
  subtract `2^63` when the input is at least that (exact, by
  representability), truncate with `fisttp m64int`, and restore the top
  bit:
  ```
          fld     dword [two63]    ; 0x5F000000
          fxch
          fcomi   st, st(1)
          jnb     .Lbig            ; CF = 0: x ≥ 2^63
          fstp    st(1)
          fisttp  qword [rsp-8]
          ...
  .Lbig:  fsub    st, st(1)        ; exact
          fisttp  qword [rsp-8]
          ...
          btc     rax, 63
  ```
  It agrees with `X87.toUInt64?` whenever that is `some`, without invalid
  (`f80ToU64With_of_toUInt64?`).  Outside that domain the C conversion is
  undefined, and the sequence is not an Annex F conversion: `-1.0` gives
  all ones with no flag (`f80ToU64_neg_one`).
* **Truncation without `fisttp`** (`fistTruncEnv`): save the control word,
  set `RC` to toward zero (`or ah, 0x0C`), `fistp`, restore the control
  word:
  ```
          fnstcw  word [rsp-2]
          movzx   eax, word [rsp-2]
          or      ah, 0x0C
          mov     word [rsp-4], ax
          fldcw   word [rsp-4]
          fistp   qword [rsp-16]
          fldcw   word [rsp-2]
  ```
  In every environment it is `fisttp` (`fistTruncEnv_eq`), result,
  flags, `C1` and the restored control word included.

The sequences are written twice: over the specification's encodings
(`u64ToF80With`, `f80ToU64With`, `fistTruncEnv`), where the theorems
are proved, and over the value type `X87.Ext` with its compiled
instructions (`u64ToExtWith`, `extToU64With`, `fistTrunc16Env` …), which
the hardware differential tests run; `u64ToExtWith_eq`, `extToU64With_eq`
and `fistTrunc16Env_eq` … equate the two.
-/

namespace X86Float
namespace Consumer

open X87 RatPow Grid

/-! ## Constants -/

/-- `2^64` as a `float`, the `fadd m32fp` constant. -/
def F32two64 : BitVec 32 := 0x5F800000#32

/-- `2^64` in the x87 format (without `J`). -/
def x87two64 : Bits X87.fmt := BitVec.ofNat 79 (0x403F * 2 ^ 63)

/-- `2^63` in the x87 format (without `J`). -/
def x87two63 : Bits X87.fmt := BitVec.ofNat 79 (0x403E * 2 ^ 63)

theorem mem32_two64 : mem32 F32two64 = some (x87two64, false) := by decide +kernel

theorem fld32_two63 : fld32 F32two63 = (ofCanon x87two63, {}) := by decide +kernel

theorem x87two64_toRat : (decode x87two64).toRat? = some (2 ^ (64 : Int)) := by decide +kernel

theorem x87two63_toRat : (decode x87two63).toRat? = some (2 ^ (63 : Int)) := by decide +kernel

/-! ## The sequences -/

/-- `uint64 → long double`, instruction by instruction (see the module
doc).  `rm` is the rounding control; both steps are exact. -/
def u64ToF80With (rm : RoundingMode) (n : BitVec 64) : F80 × Status :=
  let r0 := fild 64 n                            -- fild m64int
  if n.msb then                                  -- test; jns
    let r1 := arithM32 .add rm r0.1 F32two64     -- fadd m32fp [2^64]
    (r1.1, { flags := r0.2.flags ||| r1.2.flags, c1 := r1.2.c1 })
  else r0

/-- The sequence `long double → uint64` after its first instruction, the
load of the constant `2^63`, which left `K` in `st(1)` and the status `s`. -/
def f80ToU64Seq (K : F80) (s : Status) (rm : RoundingMode) (x : F80) : BitVec 64 × Status :=
  let r0 := fcomi x K                            -- fcomi st, st(1)
  let cf := match r0.codes with
    | some (_, _, cf) => cf
    | none => false
  if cf then                                     -- jb: x < 2^63, or unordered
    let r1 := fisttp 64 x                        -- fisttp m64int
    (r1.1, { flags := s.flags ||| r0.status.flags ||| r1.2.flags, c1 := r1.2.c1 })
  else
    let r1 := arithReg .sub rm x K               -- fsub st, st(1)
    let r2 := fisttp 64 r1.1                     -- fisttp m64int
    (r2.1 ^^^ signBit64,                         -- btc rax, 63
      { flags := s.flags ||| r0.status.flags ||| r1.2.flags ||| r2.2.flags, c1 := r2.2.c1 })

/-- `long double → uint64`, instruction by instruction (see the module
doc).  `rm` is the rounding control of the `fsub`. -/
def f80ToU64With (rm : RoundingMode) (x : F80) : BitVec 64 × Status :=
  f80ToU64Seq (fld32 F32two63).1 (fld32 F32two63).2 rm x   -- fld m32fp [2^63]; ...

theorem f80ToU64With_eq_seq (rm : RoundingMode) (x : F80) :
    f80ToU64With rm x = f80ToU64Seq (ofCanon x87two63) {} rm x := by
  unfold f80ToU64With
  rw [fld32_two63]

/-- The truncation sequence around an integer store `op` (run in the
environment it is given): `fnstcw`, `RC` set to toward zero, `fldcw`, the
store, `fldcw` of the saved word. -/
private def truncSeq {α : Type} (op : X87.Env → Option (α × X87.Env)) (env : X87.Env) :
    Option (α × X87.Env) :=
  let saved := env.fnstcw                        -- fnstcw [m]
  let env1 := env.fldcw (saved ||| 0x0C00#16)    -- or ah, 0x0C; fldcw [t]
  match op env1 with                             -- fistp m(w)int
  | some (r, env2) => some (r, env2.fldcw saved) -- fldcw [m]
  | none => none

/-- Truncation without `fisttp`, in an environment: `fnstcw`, `RC` set to
toward zero, `fldcw`, `fistp`, `fldcw` of the saved word. -/
@[no_expose] def fistTruncEnv (w : Nat) (env : X87.Env) (x : F80) : Option (BitVec w × X87.Env) :=
  truncSeq (fun e => Masked.fistEnv e w x) env

/-! ## Arithmetic on two canonical operands -/

private theorem markDE_false (ops : List (Bits X87.fmt)) (fl : Flags) : markDE false ops fl = fl := rfl

private theorem roundedUp_of_precision {g : Format} {q : Rat} {v : Value g} {fl : Flags}
    (h : fl.precision = false) : roundedUp q v fl = false := by
  unfold roundedUp; rw [h]; rfl

/-- An exact sum or difference of finite x87 values: the result is
canonical with the exact value, and no flags but the denormal-operand one. -/
private theorem exact_result {q : Rat} (hq : Representable X87.fmt q) (rm : RoundingMode) (zs : Bool) :
    (decode (IEEEFloat.Spec.finite X87.fmt rm q zs).1).toRat? = some q ∧
      (IEEEFloat.Spec.finite X87.fmt rm q zs).2 = {} ∧
      (decode (IEEEFloat.Spec.finite X87.fmt rm q zs).1).isFinite = true :=
  finite_of_representable Format.x87_wf rm zs hq

private theorem not_isNaN_of_toRat {b : Bits X87.fmt} {q : Rat} (h : (decode b).toRat? = some q) :
    b.isNaN = false := by
  unfold Bits.isNaN; cases hd : decode b <;> simp_all [Value.toRat?, Value.isNaN]

private theorem isFinite_of_toRat {b : Bits X87.fmt} {q : Rat} (h : (decode b).toRat? = some q) :
    b.isFinite = true := by
  unfold Bits.isFinite; cases hd : decode b <;> simp_all [Value.toRat?, Value.isFinite]

private theorem rat_of_toRat {b : Bits X87.fmt} {q : Rat} (h : (decode b).toRat? = some q) :
    (decode b).rat = q := by
  unfold Value.rat; rw [h]; rfl

private theorem not_subnormal_of_toRat {b : Bits X87.fmt} {q : Rat} (h : (decode b).toRat? = some q)
    (hq : 1 ≤ q.abs) : b.isSubnormal = false := by
  have h1 : (2 : Rat) ^ X87.fmt.emin ≤ 1 := by decide +kernel
  exact isSubnormal_false_of_le (decode_valid b) h (Rat.le_trans h1 hq)

/-! ## `uint64 → long double` -/

private theorem toInt_of_msb {n : BitVec 64} (h : n.msb = true) :
    n.toInt = (n.toNat : Int) - 2 ^ 64 := by
  rw [BitVec.toInt_eq_msb_cond, h]; simp

private theorem toInt_of_not_msb {n : BitVec 64} (h : n.msb = false) : n.toInt = (n.toNat : Int) :=
  BitVec.toInt_eq_toNat_of_msb h

private theorem two_pow_63_le_of_msb {n : BitVec 64} (h : n.msb = true) : 2 ^ 63 ≤ n.toNat := by
  rw [BitVec.msb_eq_decide] at h; simpa using h

/-- The canonical x87 encodings with a nonzero value `q` are equal. -/
private theorem eq_of_toRat {x y : F80} (hx : x.isCanonical = true) (hy : y.isCanonical = true)
    {q : Rat} (hq0 : q ≠ 0) (hxq : x.toRat? = some q) (hyq : y.toRat? = some q) : x = y := by
  rcases (XBits.toRat?_canonical_eq_iff Format.x87_wf hx hy hxq).1 hyq with h | ⟨h1, -⟩
  · exact h
  · exfalso
    obtain ⟨b, rfl⟩ := (IEEEFloat.isCanonical_iff x).1 hx
    rw [XBits.cls_ofCanon, XClass.canonical.injEq] at h1
    rw [XBits.toRat?_ofCanon, Bits.toRat?_of_isZero (by rw [Bits.isZero_eq_cls, h1]; rfl)] at hxq
    exact hq0 (Option.some.inj hxq).symm

/-- **`uint64 → long double`**: the sequence is `ofInt` of the unsigned
value, exactly, with no flags and `C1` clear, in every rounding control. -/
theorem u64ToF80With_eq (rm : RoundingMode) (n : BitVec 64) :
    u64ToF80With rm n = ofInt .nearestEven (n.toNat : Int) := by
  unfold u64ToF80With
  cases hm : n.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold fild; rw [toInt_of_not_msb hm]
  · simp only [↓reduceIte]
    have h63 := two_pow_63_le_of_msb hm
    have hlt : n.toNat < 2 ^ 64 := n.isLt
    -- the `fild` step
    have hfe := fild_exact (by decide) n
    rw [toInt_of_msb hm] at hfe
    obtain ⟨hf1, hf2⟩ := hfe
    have hcan : (fild 64 n).1.isCanonical = true := fild_isCanonical 64 n
    obtain ⟨B, hB⟩ := (IEEEFloat.isCanonical_iff _).1 hcan
    rw [hB, XBits.toRat?_ofCanon] at hf1
    rw [hB, hf2]
    -- the `fadd` step
    have hBn := not_isNaN_of_toRat hf1
    have hBf := isFinite_of_toRat hf1
    have hW := x87two64_toRat
    have hWn := not_isNaN_of_toRat hW
    have hWf := isFinite_of_toRat hW
    have hq : (decode B).rat + (decode x87two64).rat = ((n.toNat : Int) : Rat) := by
      rw [rat_of_toRat hf1, rat_of_toRat hW, Rat.intCast_sub]
      rw [show ((2 ^ 64 : Int) : Rat) = (2 : Rat) ^ (64 : Int) from by
        rw [show (2 ^ 64 : Int) = ((2 ^ 64 : Nat) : Int) from rfl, Rat.intCast_natCast]
        exact (two_zpow_natCast 64).symm]
      grind
    have hrep : Representable X87.fmt ((n.toNat : Int) : Rat) :=
      representable_int_of_natAbs_le_two_pow Format.x87_wf (by decide)
        (by rw [Int.natAbs_natCast]; exact Nat.le_of_lt hlt)
    have hadd : IEEEFloat.Spec.add x87Policy X87.fmt rm B x87two64 =
        ((IEEEFloat.Spec.finite X87.fmt rm ((n.toNat : Int) : Rat)
          (Spec.sumZeroSign X87.fmt rm (decode B) (decode x87two64))).1,
         (IEEEFloat.Spec.finite X87.fmt rm ((n.toNat : Int) : Rat)
          (Spec.sumZeroSign X87.fmt rm (decode B) (decode x87two64))).2 |||
           Spec.denormalFlag X87.fmt [B, x87two64]) := by
      rw [C.LongDouble.add_x87, C.LongDouble.propagate_none_of (by simp [hBn, hWn])]
      show Spec.add x86Policy X87.fmt rm B x87two64 = _
      rw [SSE.add_finite hBf hWf, hq]
    obtain ⟨e1, e2, -⟩ := exact_result hrep rm (Spec.sumZeroSign X87.fmt rm (decode B) (decode x87two64))
    have hBs : B.isSubnormal = false := not_subnormal_of_toRat hf1 (by
      rw [Grid.abs_intCast]
      have : 0 < ((n.toNat : Int) - 2 ^ 64).natAbs := Int.natAbs_pos.2 (by lia)
      exact_mod_cast this)
    have hWs : x87two64.isSubnormal = false := by decide +kernel
    have hden : Spec.denormalFlag X87.fmt [B, x87two64] = {} := by
      simp [Spec.denormalFlag, hBs, hWs]
    -- the result
    have hres : (arithM32 .add rm (XBits.ofCanon B) F32two64) =
        (ofCanon (IEEEFloat.Spec.add x87Policy X87.fmt rm B x87two64).1,
          { flags := (IEEEFloat.Spec.add x87Policy X87.fmt rm B x87two64).2,
            c1 := roundedUp ((decode B).rat + (decode x87two64).rat)
              (decode (IEEEFloat.Spec.add x87Policy X87.fmt rm B x87two64).1)
              (IEEEFloat.Spec.add x87Policy X87.fmt rm B x87two64).2 }) := by
      unfold arithM32 arith
      rw [mem32_two64, show reg (XBits.ofCanon B) = some (B, false) from XBits.operand_ofCanon B]
      rfl
    rw [hres, hadd, e2, hden]
    have hfl : ({} ||| {} : Flags) = {} := rfl
    have hoi := ofInt_exact .nearestEven (n := (n.toNat : Int))
      (by rw [Int.natAbs_natCast]; exact Nat.le_of_lt hlt)
    obtain ⟨ho1, ho2⟩ := hoi
    have hc1 : roundedUp ((decode B).rat + (decode x87two64).rat)
        (decode (IEEEFloat.Spec.finite X87.fmt rm ((n.toNat : Int) : Rat)
          (Spec.sumZeroSign X87.fmt rm (decode B) (decode x87two64))).1) ({} ||| {}) = false :=
      roundedUp_of_precision rfl
    rw [hc1]
    apply Prod.ext
    · dsimp only
      apply eq_of_toRat (IEEEFloat.isCanonical_ofCanon _) (ofInt_isCanonical _ _)
        (q := ((n.toNat : Int) : Rat)) (by
          intro h0
          have : (n.toNat : Int) = 0 := by exact_mod_cast h0
          lia)
      · rw [XBits.toRat?_ofCanon]; exact e1
      · exact ho1
    · dsimp only
      rw [ho2]; rfl

/-! ## `long double → uint64` -/

private theorem e63 : (2 : Rat) ^ (63 : Int) = ((2 ^ 63 : Int) : Rat) := by
  rw [show (2 ^ 63 : Int) = ((2 ^ 63 : Nat) : Int) from rfl, Rat.intCast_natCast]
  exact two_zpow_natCast 63

private theorem e64 : (2 : Rat) ^ (63 + 1 : Int) = ((2 ^ 64 : Int) : Rat) := by
  rw [show (2 ^ 64 : Int) = ((2 ^ 64 : Nat) : Int) from rfl, Rat.intCast_natCast]
  exact two_zpow_natCast 64

private theorem toInt?_ofCanon (lo hi : Int) (b : Bits X87.fmt) :
    toInt? lo hi (ofCanon b) = IEEEFloat.Spec.toInt? X87.fmt lo hi b := by
  rw [toInt?_eq_toIntOp, show (ofCanon b).operand = some (b, false) from XBits.operand_ofCanon b]
  rfl

/-- The comparison of `fcomi` against `2^63` on an operand. -/
private theorem fcomi_of_operand {x : F80} {b : Bits X87.fmt} {d : Bool} (h : x.operand = some (b, d)) :
    (fcomi x (ofCanon x87two63)).codes = some (cmpCodes (IEEEFloat.Spec.cmp X87.fmt b x87two63)) ∧
      (fcomi x (ofCanon x87two63)).status.flags.invalid = (b.isNaN || x87two63.isNaN) := by
  unfold fcomi
  rw [show reg x = some (b, d) from h,
    show reg (ofCanon x87two63) = some (x87two63, false) from XBits.operand_ofCanon x87two63]
  constructor
  · rfl
  · show (markDE (d || false) [b, x87two63] _).invalid = _
    unfold markDE
    split <;> rfl

theorem arith2_some (op : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt × Flags) (ex : Rat → Rat → Rat)
    (a b : Bits X87.fmt) (da db : Bool) :
    arith2 op ex (some (a, da)) (some (b, db)) =
      (ofCanon (op a b).1, Status.mk (markDE (da || db) [a, b] (op a b).2)
        (roundedUp (ex (decode a).rat (decode b).rat) (decode (op a b).1)
          (markDE (da || db) [a, b] (op a b).2))) := rfl

theorem or_invalid (a b : Flags) : (a ||| b).invalid = (a.invalid || b.invalid) := rfl

theorem markDE_invalid (m : Bool) (ops : List (Bits X87.fmt)) (fl : Flags) :
    (markDE m ops fl).invalid = fl.invalid := by
  unfold markDE; split <;> rfl

/-- The `fsub` of `2^63` from an operand. -/
private theorem fsub_of_operand {rm : RoundingMode} {x K : F80} {b : Bits X87.fmt} {d : Bool}
    (h : x.operand = some (b, d)) (hK : K.operand = some (x87two63, false)) :
    arithReg .sub rm x K =
      arith2 (IEEEFloat.Spec.sub x87Policy X87.fmt rm) (· - ·) (some (b, d)) (some (x87two63, false)) := by
  unfold arithReg arith sub
  rw [show reg x = some (b, d) from h, show reg K = some (x87two63, false) from hK]

/-- `f80ToU64With_of_toUInt64?`, as an equation of the result pair. -/
theorem f80ToU64With_of_toUInt64?' (rm : RoundingMode) {x : F80} {u : UInt64}
    (h : X87.toUInt64? x = some u) :
    ∃ st : Status, f80ToU64With rm x = (u.toBitVec, st) ∧ st.flags.invalid = false := by
  unfold X87.toUInt64? at h
  cases ht : toInt? 0 (2 ^ 64 - 1) x with
  | none => rw [ht] at h; cases h
  | some t =>
  rw [ht] at h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  rcases Option.eq_none_or_eq_some x.operand with hop | ⟨⟨b, d⟩, hop⟩
  · rw [toInt?_eq_toIntOp, hop] at ht; cases ht
  rw [toInt?_eq_toIntOp, hop] at ht
  change IEEEFloat.Spec.toInt? X87.fmt 0 (2 ^ 64 - 1) b = some t at ht
  obtain ⟨hxfin, htr, h0, h64⟩ := (SSE.toInt?_eq_some_iff _ _ _ _).mp ht
  have xn := Bits.isNaN_eq_false_of_isFinite hxfin
  have hc := x87two63_toRat
  have cn := not_isNaN_of_toRat hc
  have cfin := isFinite_of_toRat hc
  have crat := rat_of_toRat hc
  have htr' := (Spec.truncate_eq_iff _ _).mp htr
  generalize hX : (decode b).rat = X at htr'
  have hXlt : X < (t : Rat) + 1 := by
    rcases htr' with ⟨-, -, -, h⟩ | ⟨-, -, h, -⟩
    · exact h
    · have : (t : Rat) < t + 1 := by grind
      exact Std.lt_of_le_of_lt h this
  have hXge : 0 ≤ X → (t : Rat) ≤ X := by
    intro hX0
    rcases htr' with ⟨-, -, h, -⟩ | ⟨h1, h2, -, -⟩
    · exact h
    · have hX0' : X = 0 := Rat.le_antisymm h1 hX0
      have ht0 : t = 0 := by lia
      rw [ht0, hX0']; exact Rat.le_refl
  obtain ⟨hcodes, hinv0⟩ := fcomi_of_operand (d := d) hop
  rw [xn, cn] at hinv0
  rw [f80ToU64With_eq_seq]
  generalize hC : ofCanon x87two63 = K at hcodes hinv0 ⊢
  unfold f80ToU64Seq
  generalize hR : fcomi x K = R at hcodes hinv0 ⊢
  dsimp only
  rw [hcodes]
  by_cases hlt : X < 2 ^ (63 : Int)
  · have hcmp : IEEEFloat.Spec.cmp X87.fmt b x87two63 = .lt := by
      rw [Spec.cmp_lt_iff_of_finite hxfin cfin, crat, hX]; exact hlt
    rw [hcmp]
    simp only [cmpCodes, ↓reduceIte]
    have ht63 : t < 2 ^ 63 := by
      rcases Grid.rat_lt_or_le X 0 with hn | hn
      · rcases htr' with ⟨h, -, -, -⟩ | ⟨-, h, -, -⟩
        · exact absurd h (Rat.not_le.mpr hn)
        · lia
      · have := Std.lt_of_le_of_lt (hXge hn) hlt
        rw [e63] at this
        exact Rat.intCast_lt_intCast.mp this
    have hs : toInt? (SSE.cvttLo 64) (SSE.cvttHi 64) x = some t := by
      rw [toInt?_eq_toIntOp, hop]
      exact (SSE.toInt?_eq_some_iff _ _ _ _).mpr ⟨hxfin, htr, by unfold SSE.cvttLo; lia,
        by unfold SSE.cvttHi; lia⟩
    obtain ⟨q, -, hf⟩ := fisttp_of_toInt? hs
    rw [hf]
    refine ⟨_, Prod.ext ?_ rfl, ?_⟩
    · show BitVec.ofInt 64 t = _
      rw [← Int.toNat_of_nonneg h0, BitVec.ofInt_natCast, Int.toNat_natCast]
      rfl
    · dsimp only
      rw [or_invalid, or_invalid, hinv0]
      rfl
  · have hge : (2 : Rat) ^ (63 : Int) ≤ X := Rat.not_lt.mp hlt
    have hcmp : IEEEFloat.Spec.cmp X87.fmt b x87two63 ≠ .lt := by
      rw [ne_eq, Spec.cmp_lt_iff_of_finite hxfin cfin, crat, hX]; exact hlt
    have hcmp' : IEEEFloat.Spec.cmp X87.fmt b x87two63 ≠ .unordered := by
      rw [ne_eq, Spec.cmp_unordered_iff]; simp [xn, cn]
    have hgeq : IEEEFloat.Spec.cmp X87.fmt b x87two63 = .gt ∨
        IEEEFloat.Spec.cmp X87.fmt b x87two63 = .eq := by
      revert hcmp hcmp'
      cases IEEEFloat.Spec.cmp X87.fmt b x87two63 <;> simp
    have hcf' : (match some (cmpCodes (IEEEFloat.Spec.cmp X87.fmt b x87two63)) with
        | some (_, _, cf) => cf
        | none => false) = false := by
      rcases hgeq with hc | hc <;> rw [hc] <;> rfl
    rw [hcf']
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hX0 : 0 ≤ X := Rat.le_trans (Rat.le_of_lt (RatPow.two_zpow_pos _)) hge
    have ht63 : 2 ^ 63 ≤ t := by
      have : ((2 ^ 63 : Int) : Rat) < ((t + 1 : Int) : Rat) := by
        rw [← e63, Rat.intCast_add]; exact Std.lt_of_le_of_lt hge hXlt
      have := Rat.intCast_lt_intCast.mp this; lia
    have hXlt64 : X < 2 ^ (63 + 1 : Int) := by
      rw [e64]
      have : ((t + 1 : Int) : Rat) ≤ ((2 ^ 64 : Int) : Rat) := by
        exact_mod_cast (show t + 1 ≤ 2 ^ 64 by lia)
      rw [Rat.intCast_add] at this
      exact Std.lt_of_lt_of_le hXlt this
    -- the subtraction is exact
    have hxrep : Representable X87.fmt X := by
      rw [← hX]
      refine ⟨decode b, decode_valid b, ?_⟩
      unfold Bits.isFinite at hxfin
      cases hd : decode b <;> simp_all [Value.isFinite, Value.rat, Value.toRat?]
    have hyrep := representable_sub_two_pow Format.x87_wf hxrep (by decide) hge hXlt64
    have hS : IEEEFloat.Spec.sub x87Policy X87.fmt rm b x87two63 = Spec.sub x86Policy X87.fmt rm b x87two63 := by
      rw [C.LongDouble.sub_x87, C.LongDouble.propagate_none_of (by simp [xn, cn])]
    rw [SSE.sub_finite hxfin cfin, crat, hX] at hS
    obtain ⟨y1, y2, y3⟩ := finite_of_representable Format.x87_wf rm
      (Spec.sumZeroSign X87.fmt rm (decode b) (decode (Spec.neg X87.fmt x87two63))) hyrep
    generalize hY : IEEEFloat.Spec.finite X87.fmt rm (X - 2 ^ (63 : Int))
      (Spec.sumZeroSign X87.fmt rm (decode b) (decode (Spec.neg X87.fmt x87two63))) = Y at y1 y2 y3 hS
    have hyrat : (decode Y.1).rat = X - 2 ^ (63 : Int) := by unfold Value.rat; rw [y1]; rfl
    have hs : toInt? (SSE.cvttLo 64) (SSE.cvttHi 64) (ofCanon Y.1) = some (t - 2 ^ 63) := by
      rw [toInt?_ofCanon]
      refine (SSE.toInt?_eq_some_iff _ _ _ _).mpr ⟨y3, ?_, by unfold SSE.cvttLo; lia,
        by unfold SSE.cvttHi; lia⟩
      rw [Spec.truncate_eq_iff, hyrat]
      left
      have htX := hXge hX0
      refine ⟨by grind, by lia, ?_, ?_⟩
      · rw [Rat.intCast_sub, ← e63]; grind
      · rw [Rat.intCast_sub, ← e63]; grind
    obtain ⟨q, -, hf⟩ := fisttp_of_toInt? hs
    rw [fsub_of_operand hop (hC ▸ XBits.operand_ofCanon x87two63), arith2_some, hS]
    simp only
    rw [hf]
    refine ⟨_, Prod.ext ?_ rfl, ?_⟩
    · show BitVec.ofInt 64 (t - 2 ^ 63) ^^^ signBit64 = _
      rw [ofInt_xor_signBit (by lia) (by lia)]
      show _ = BitVec.ofNat 64 t.toNat
      congr 2; lia
    · show (_ ||| _ ||| (markDE (d || false) [b, x87two63] (Y.2 ||| _)) ||| _ : Flags).invalid = false
      rw [y2, or_invalid, or_invalid, or_invalid, markDE_invalid, or_invalid, hinv0]
      rfl

/-- **`long double → uint64`**: whenever `toUInt64?` is `some u`, the
sequence returns `u` without raising invalid, in every rounding control. -/
theorem f80ToU64With_of_toUInt64? (rm : RoundingMode) {x : F80} {u : UInt64}
    (h : X87.toUInt64? x = some u) :
    (f80ToU64With rm x).1 = u.toBitVec ∧ (f80ToU64With rm x).2.flags.invalid = false := by
  obtain ⟨st, h1, h2⟩ := f80ToU64With_of_toUInt64?' rm h
  rw [h1]; exact ⟨rfl, h2⟩

/-- A NaN gives the integer indefinite with invalid. -/
theorem f80ToU64_nan : f80ToU64With .nearestEven 0x7FFFC000000000000000#80 =
    (0x8000000000000000#64, { flags := { invalid := true } }) := by decide +kernel

/-- `-1.0 ↦ 0xFFFFFFFFFFFFFFFF` with no flags: the sequence is not an Annex F
conversion. -/
theorem f80ToU64_neg_one : f80ToU64With .nearestEven 0xBFFF8000000000000000#80 =
    (0xFFFFFFFFFFFFFFFF#64, {}) := by decide +kernel

/-- `2^63 ↦ 0x8000000000000000` with no flags. -/
theorem f80ToU64_two_pow_63 : f80ToU64With .nearestEven 0x403E8000000000000000#80 =
    (0x8000000000000000#64, {}) := by decide +kernel

/-- `2^64 - 1 ↦ 0xFFFFFFFFFFFFFFFF` with no flags (exact at the x87 format). -/
theorem f80ToU64_max : f80ToU64With .nearestEven 0x403EFFFFFFFFFFFFFFFF#80 =
    (0xFFFFFFFFFFFFFFFF#64, {}) := by decide +kernel

/-- `2^64 ↦ 0` with invalid. -/
theorem f80ToU64_two_pow_64 : f80ToU64With .nearestEven 0x403F8000000000000000#80 =
    (0#64, { flags := { invalid := true } }) := by decide +kernel

/-! ## Truncation without `fisttp` -/

/-- `fist` toward zero never rounds up in magnitude, so its `C1` is 0. -/
theorem fist_towardZero_c1 (w : Nat) (x : F80) : (fist .towardZero w x).2.c1 = false := by
  rw [fist_eq_fistOp]
  rcases Option.eq_none_or_eq_some x.operand with hop | ⟨⟨b, d⟩, hop⟩
  · rw [hop]; rfl
  rw [hop]
  show roundedUpInt (decode b).rat (IEEEFloat.Spec.toInt x87Policy X87.fmt .towardZero true w b).1.toInt
    (IEEEFloat.Spec.toInt x87Policy X87.fmt .towardZero true w b).2 = false
  cases ht : IEEEFloat.Spec.toIntRound? X87.fmt .towardZero (SSE.cvttLo w) (SSE.cvttHi w) b with
  | none => rw [toInt_x87_none ht]; rfl
  | some t =>
    rw [toInt_x87_some ht]
    unfold roundedUpInt
    obtain ⟨-, htr, hlo, hhi⟩ := (IEEEFloat.Spec.toIntRound?_eq_some_iff _ _ _ _ _).1 ht
    have htr' := (Spec.truncate_eq_iff _ _).1 htr
    have hti : (BitVec.ofInt w t).toInt.natAbs ≤ t.natAbs := by
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · simp [BitVec.toInt_zero_length]
      · rw [BitVec.toInt_ofInt_eq_self hw (by unfold SSE.cvttLo at hlo; lia)
          (by unfold SSE.cvttHi at hhi; lia)]
        exact Nat.le_refl _
    have hti' : (((BitVec.ofInt w t).toInt.natAbs : Nat) : Rat) ≤ ((t.natAbs : Nat) : Rat) :=
      Rat.natCast_le_natCast.2 hti
    have hta : ((t.natAbs : Nat) : Rat) = if (t : Rat) < 0 then -(t : Rat) else (t : Rat) := by
      rw [abs_ite, ← Grid.abs_intCast]
    generalize (decode b).rat = q at htr' ⊢
    have key : ¬ ((if q < 0 then -q else q) < (((BitVec.ofInt w t).toInt.natAbs : Nat) : Rat)) := by
      rw [hta] at hti'
      intro hlt
      generalize (((BitVec.ofInt w t).toInt.natAbs : Nat) : Rat) = N at hti' hlt
      have h0 : ((0 : Int) : Rat) = 0 := rfl
      rcases htr' with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
      · have h2' : (0 : Rat) ≤ (t : Rat) := by rw [← h0]; exact Rat.intCast_le_intCast.2 h2
        generalize (t : Rat) = T at hti' h2' h3
        split at hlt <;> split at hti' <;> grind
      · have h2' : (t : Rat) ≤ 0 := by rw [← h0]; exact Rat.intCast_le_intCast.2 h2
        generalize (t : Rat) = T at hti' h2' h3
        split at hlt <;> split at hti' <;> grind
    rw [decide_eq_false key, Bool.and_false]

/-- **Truncation without `fisttp` is `fisttp`**: in every environment, the
sequence gives the result, the flags and `C1` of `fisttp`, and restores the
control word (both are `none` outside the scope, `Env.inScope`). -/
theorem fistTruncEnv_eq (w : Nat) (env : X87.Env) (x : F80) :
    fistTruncEnv w env x = Masked.fisttpEnv env w x := by
  unfold fistTruncEnv truncSeq Masked.fistEnv Masked.fisttpEnv
  dsimp only
  by_cases hs : env.inScope = true
  · have h0 : X87.inScope (env.fnstcw ||| 0x0C00#16) = true := by
      show X87.inScope (env.cw ||| 0x0C00#16) = true
      rw [inScope_or_0C00]; exact hs
    rw [Env.fldcw_of_inScope h0]
    have hs1 : ({ env with cw := env.fnstcw ||| 0x0C00#16 } : X87.Env).inScope = true := h0
    have hm : ({ env with cw := env.fnstcw ||| 0x0C00#16 } : X87.Env).mode = .towardZero :=
      rcMode_or_0C00 _
    rw [Masked.run_of_inScope hs1, Masked.run_of_inScope hs, hm]
    have hc1 := fist_towardZero_c1 w x
    unfold fisttp Env.ok
    generalize fist .towardZero w x = r at hc1 ⊢
    obtain ⟨r1, st⟩ := r
    obtain ⟨fl, c1⟩ := st
    simp only at hc1
    subst hc1
    simp only [Env.fldcw_of_inScope (show X87.inScope env.fnstcw = true from hs)]
    rfl
  · have hs' : env.inScope = false := by simpa using hs
    have hs1 : (env.fldcw (env.fnstcw ||| 0x0C00#16)).inScope = false := by
      show X87.inScope (env.cw ||| 0x0C00#16) = false
      rw [inScope_or_0C00]; exact hs'
    rw [Masked.run_of_not_inScope hs1, Masked.run_of_not_inScope hs']

/-! ## The sequences on `X87.Ext`

The same instructions as the public operations on `X87.Ext`, which compile
to the fast kernels. -/

/-- `uint64 → long double` on `Ext`: `fild m64int`, then `fadd m32fp` of
`2^64` when the top bit is set. -/
def u64ToExtWith (rm : RoundingMode) (n : UInt64) : Ext × Status :=
  let r0 : Ext × Status := (Ext.ofInt64 n.toInt64, {})      -- fild m64int (exact)
  if n.toBitVec.msb then                                     -- test; jns
    let r1 := Ext.arithF32With .add rm r0.1 (IEEEFloat.F32.ofBits F32two64)  -- fadd m32fp [2^64]
    (r1.1, { flags := r0.2.flags ||| r1.2.flags, c1 := r1.2.c1 })
  else r0

private theorem arithF32With_ofBits (op : ArithOp) (rm : RoundingMode) (x : F80) (m : IEEEFloat.F32) :
    Ext.arithF32With op rm (Ext.ofBits x) m = Ext.lift (arithM32 op rm x m.toBits) := by
  rw [Ext.arithF32With, Ext.toBits_ofBits]

theorem u64ToExtWith_eq (rm : RoundingMode) (n : UInt64) :
    u64ToExtWith rm n = Ext.lift (u64ToF80With rm n.toBitVec) := by
  have h0 : ((Ext.ofInt64 n.toInt64, {}) : Ext × Status) = Ext.lift (fild 64 n.toBitVec) := by
    rw [Ext.lift, ← (fild_exact (Nat.le_refl 64) n.toBitVec).2, Ext.ofInt64, X87.ofInt64, fild,
      show n.toInt64.toInt = n.toBitVec.toInt from rfl]
  rw [u64ToExtWith.eq_1, u64ToF80With.eq_1, h0]
  cases n.toBitVec.msb
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    rw [Ext.lift_fst, arithF32With_ofBits, IEEEFloat.F32.toBits_ofBits]
    generalize arithM32 .add rm (fild 64 n.toBitVec).1 F32two64 = r1
    generalize fild 64 n.toBitVec = r0
    obtain ⟨a0, s0⟩ := r0
    obtain ⟨a1, s1⟩ := r1
    rfl

/-- `long double → uint64` on `Ext` after the load of `2^63` (`K`, with
status `s`). -/
def extToU64Seq (K : Ext) (s : Status) (rm : RoundingMode) (x : Ext) : UInt64 × Status :=
  let r0 := Ext.fcomi x K                                    -- fcomi st, st(1)
  let cf := match r0.codes with
    | some (_, _, cf) => cf
    | none => false
  if cf then                                                 -- jb
    let r1 := Ext.cvtt64With x                               -- fisttp m64int
    (r1.1.toUInt64, { flags := s.flags ||| r0.status.flags ||| r1.2.flags, c1 := r1.2.c1 })
  else
    let r1 := Ext.subWith rm x K                             -- fsub st, st(1)
    let r2 := Ext.cvtt64With r1.1                            -- fisttp m64int
    (r2.1.toUInt64 ^^^ 0x8000000000000000,                   -- btc rax, 63
      { flags := s.flags ||| r0.status.flags ||| r1.2.flags ||| r2.2.flags, c1 := r2.2.c1 })

/-- `long double → uint64` on `Ext`. -/
def extToU64With (rm : RoundingMode) (x : Ext) : UInt64 × Status :=
  let k := Ext.ofF32With (IEEEFloat.F32.ofBits F32two63)    -- fld m32fp [2^63]
  extToU64Seq k.1 k.2 rm x

private theorem cvtt64With_ofBits (x : F80) :
    Ext.cvtt64With (Ext.ofBits x) = (Int64.ofBitVec (fisttp 64 x).1, (fisttp 64 x).2) := by
  rw [Ext.cvtt64With, Ext.toBits_ofBits]

private theorem subWith_ofBits (rm : RoundingMode) (x : Ext) (k : F80) :
    Ext.subWith rm x (Ext.ofBits k) = Ext.lift (arithReg .sub rm x.toBits k) := by
  rw [Ext.subWith, Ext.arithWith, Ext.toBits_ofBits]

theorem extToU64Seq_eq (K : F80) (s : Status) (rm : RoundingMode) (x : Ext) :
    extToU64Seq (Ext.ofBits K) s rm x =
      (UInt64.ofBitVec (f80ToU64Seq K s rm x.toBits).1, (f80ToU64Seq K s rm x.toBits).2) := by
  rw [extToU64Seq.eq_1, f80ToU64Seq.eq_1,
    show Ext.fcomi x (Ext.ofBits K) = fcomi x.toBits K by rw [Ext.fcomi, Ext.toBits_ofBits],
    subWith_ofBits,
    show Ext.cvtt64With x = (Int64.ofBitVec (fisttp 64 x.toBits).1, (fisttp 64 x.toBits).2) from rfl]
  generalize fcomi x.toBits K = c
  generalize arithReg .sub rm x.toBits K = r1
  generalize fisttp 64 x.toBits = r3
  obtain ⟨a1, s1⟩ := r1
  obtain ⟨a3, s3⟩ := r3
  dsimp only [Ext.lift_mk]
  rw [cvtt64With_ofBits]
  generalize fisttp 64 a1 = r2
  obtain ⟨a2, s2⟩ := r2
  obtain ⟨codes, st, w⟩ := c
  rcases codes with _ | ⟨_, _, cf⟩
  · rfl
  · cases cf <;> rfl

theorem extToU64With_eq (rm : RoundingMode) (x : Ext) :
    extToU64With rm x =
      (UInt64.ofBitVec (f80ToU64With rm x.toBits).1, (f80ToU64With rm x.toBits).2) := by
  rw [extToU64With.eq_1, f80ToU64With.eq_1, Ext.ofF32With, IEEEFloat.F32.toBits_ofBits]
  generalize fld32 F32two63 = k
  obtain ⟨K, s⟩ := k
  rw [Ext.lift_mk]
  exact extToU64Seq_eq K s rm x

/-- Truncation without `fisttp` to `int16_t` on `Ext`: the same sequence around
`fistp m16int`. -/
@[no_expose] def fistTrunc16Env (env : X87.Env) (x : Ext) : Option (Int16 × X87.Env) :=
  truncSeq (fun e => Masked.run e fun rm => Ext.cvt16With rm x) env
/-- Truncation without `fisttp` to `int32_t` on `Ext`. -/
@[no_expose] def fistTrunc32Env (env : X87.Env) (x : Ext) : Option (Int32 × X87.Env) :=
  truncSeq (fun e => Masked.run e fun rm => Ext.cvt32With rm x) env
/-- Truncation without `fisttp` to `int64_t` on `Ext`. -/
@[no_expose] def fistTrunc64Env (env : X87.Env) (x : Ext) : Option (Int64 × X87.Env) :=
  truncSeq (fun e => Masked.run e fun rm => Ext.cvt64With rm x) env

private theorem truncSeq_map {α β : Type} (g : α → β) (op : X87.Env → Option (α × X87.Env))
    (env : X87.Env) :
    truncSeq (fun e => (op e).map (fun p => (g p.1, p.2))) env =
      (truncSeq op env).map (fun p => (g p.1, p.2)) := by
  unfold truncSeq
  dsimp only
  cases op _ <;> rfl

private theorem cvt16Env_eq (e : X87.Env) (x : Ext) :
    Masked.run e (fun rm => Ext.cvt16With rm x) =
      (Masked.fistEnv e 16 x.toBits).map (fun p => (Int16.ofBitVec p.1, p.2)) := by
  rw [Masked.fistEnv.eq_1]
  by_cases h : e.inScope = true
  · rw [Masked.run_of_inScope h, Masked.run_of_inScope h, Ext.cvt16With.eq_1]
    generalize fist e.mode 16 x.toBits = r
    obtain ⟨a, s⟩ := r
    rfl
  · have h' : e.inScope = false := by simpa using h
    rw [Masked.run_of_not_inScope h', Masked.run_of_not_inScope h']
    try rfl

theorem fistTrunc16Env_eq (env : X87.Env) (x : Ext) :
    fistTrunc16Env env x = (fistTruncEnv 16 env x.toBits).map (fun p => (Int16.ofBitVec p.1, p.2)) := by
  rw [fistTrunc16Env.eq_1, fistTruncEnv.eq_1]
  simp only [cvt16Env_eq]
  exact truncSeq_map _ _ _

private theorem cvt32Env_eq (e : X87.Env) (x : Ext) :
    Masked.run e (fun rm => Ext.cvt32With rm x) =
      (Masked.fistEnv e 32 x.toBits).map (fun p => (Int32.ofBitVec p.1, p.2)) := by
  rw [Masked.fistEnv.eq_1]
  by_cases h : e.inScope = true
  · rw [Masked.run_of_inScope h, Masked.run_of_inScope h, Ext.cvt32With.eq_1]
    generalize fist e.mode 32 x.toBits = r
    obtain ⟨a, s⟩ := r
    rfl
  · have h' : e.inScope = false := by simpa using h
    rw [Masked.run_of_not_inScope h', Masked.run_of_not_inScope h']
    try rfl

theorem fistTrunc32Env_eq (env : X87.Env) (x : Ext) :
    fistTrunc32Env env x = (fistTruncEnv 32 env x.toBits).map (fun p => (Int32.ofBitVec p.1, p.2)) := by
  rw [fistTrunc32Env.eq_1, fistTruncEnv.eq_1]
  simp only [cvt32Env_eq]
  exact truncSeq_map _ _ _

private theorem cvt64Env_eq (e : X87.Env) (x : Ext) :
    Masked.run e (fun rm => Ext.cvt64With rm x) =
      (Masked.fistEnv e 64 x.toBits).map (fun p => (Int64.ofBitVec p.1, p.2)) := by
  rw [Masked.fistEnv.eq_1]
  by_cases h : e.inScope = true
  · rw [Masked.run_of_inScope h, Masked.run_of_inScope h, Ext.cvt64With.eq_1]
    generalize fist e.mode 64 x.toBits = r
    obtain ⟨a, s⟩ := r
    rfl
  · have h' : e.inScope = false := by simpa using h
    rw [Masked.run_of_not_inScope h', Masked.run_of_not_inScope h']
    try rfl

theorem fistTrunc64Env_eq (env : X87.Env) (x : Ext) :
    fistTrunc64Env env x = (fistTruncEnv 64 env x.toBits).map (fun p => (Int64.ofBitVec p.1, p.2)) := by
  rw [fistTrunc64Env.eq_1, fistTruncEnv.eq_1]
  simp only [cvt64Env_eq]
  exact truncSeq_map _ _ _

end Consumer
end X86Float
