/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Ref.Arith
public import X86Float.X87.Theory.Basic
public import X86Float.Theory.Policy
public import X86Float.Theory.Compare
public import IEEEFloat.Theory.Compare

open IEEEFloat

@[expose] public section

/-!
# x87 extended: theory of the arithmetic and comparisons

The theory of the operations of `X86Float/X87/Spec/Arith.lean`.

* **Operands.** Every instruction is first reduced to its operands
  (`arithReg_of_operand`, `fsqrt_of_operand`, `fma_of_operand`,
  `fcom_of_operand` and the others).  On two operands with values the result
  is `arithOut` of the generic operation at `x87Policy` (`arith_some`), with
  the denormal-operand flag of a marked operand added by `markDE`.
* **Canonical results** of every computing operation (`arith_isCanonical`,
  `arithReg_isCanonical`, `fsqrt_isCanonical`, `fma_isCanonical`, …).
* **`C1`** is set exactly when the result is inexact and larger in magnitude
  than the exact result, an overflow to infinity included (`arith_c1`,
  `arithReg_c1`, `fma_c1`); for `fsqrt` when it is inexact and its square
  exceeds the operand (`fsqrt_c1`).  The `fcom` family and `ftst` clear it;
  `fcomi`, `fcomip`, `fucomi` and `fucomip` leave it unchanged (`fcomi_c1`).
* **Comparisons.** `C3 C2 C0` and `ZF PF CF` are the codes of the comparison
  classification `Spec.cmp` (`cmpCodes_eq`, `fcom_of_operand`, …), invalid
  for any NaN (`fcom`, `fcomi`, `ftst`) or only a signalling one (`fucom`,
  `fucomi`), and for an unsupported operand (`fcom_unsupported_left`, …).
* **Class tables** with the non-canonical operand classes: an unsupported
  operand gives the indefinite with invalid alone, whatever the other
  operands are (`arithReg_unsupported_left`, …); a pseudo-denormal is read
  as its normal with the denormal-operand flag (`arithReg_pseudoDenormal_left`,
  …); canonical operands give the generic operation (`arithReg_ofCanon`),
  whose table is the x86 one where no NaN rule is involved.
* **Masked precedence** (SDM Vol. 1 §4.9.2): a NaN operand suppresses the
  denormal flag of the other operand, and the NaN result does not depend on
  the operand positions (`arith_nan`, `nanResult_comm`); a quiet NaN beats a
  signalling one in both positions (`arith_qnan_snan`, `arith_snan_qnan`);
  divide-by-zero suppresses the denormal flag of a denormal dividend
  (`arith_div_by_zero`); an unsupported operand beats a signalling NaN
  (`arithReg_unsupported_snan`).
* **Policy independence**: `x87Policy` is lawful and differs from
  `x86Policy` only in its NaN rules, so on non-NaN operands with a non-NaN
  result every x87 operation is the SSE one (`add_x87_x86` and the rest).
* **Memory operands**: a signalling NaN in memory stays signalling
  (`widenMem_isSNaN`, `arithM32_snan`), and a subnormal one is a normal x87
  value marked for the denormal flag (`widenMem_subnormal`,
  `arith_denormal_of_marked`, `fcomM32_subnormal`).
-/

namespace X86Float
namespace X87


/-! ## `markDE` -/

theorem markDE_precision (m : Bool) (ops : List (Bits fmt)) (fl : Flags) :
    (markDE m ops fl).precision = fl.precision := by
  unfold markDE; split <;> rfl

theorem markDE_invalid (m : Bool) (ops : List (Bits fmt)) (fl : Flags) :
    (markDE m ops fl).invalid = fl.invalid := by
  unfold markDE; split <;> rfl

theorem markDE_divByZero (m : Bool) (ops : List (Bits fmt)) (fl : Flags) :
    (markDE m ops fl).divByZero = fl.divByZero := by
  unfold markDE; split <;> rfl

theorem markDE_denormal (m : Bool) (ops : List (Bits fmt)) (fl : Flags) :
    (markDE m ops fl).denormal =
      (fl.denormal || (m && !(ops.any Bits.isNaN) && !fl.invalid && !fl.divByZero)) := by
  unfold markDE; split
  · rename_i h; simp only [h, Bool.or_true]
  · rename_i h; simp only [Bool.not_eq_true] at h; simp only [h, Bool.or_false]

theorem markDE_false (ops : List (Bits fmt)) (fl : Flags) : markDE false ops fl = fl := rfl

theorem markDE_of_nan {m : Bool} {ops : List (Bits fmt)} (fl : Flags)
    (h : ops.any Bits.isNaN = true) : markDE m ops fl = fl := by
  unfold markDE; simp [h]

theorem markDE_swap (m : Bool) (a b : Bits fmt) (fl : Flags) :
    markDE m [a, b] fl = markDE m [b, a] fl := by
  unfold markDE; simp [Bool.or_comm]

theorem markDE_markDE (m : Bool) (ops : List (Bits fmt)) (fl : Flags) :
    markDE true ops (markDE m ops fl) = markDE true ops fl := by
  unfold markDE
  generalize ops.any Bits.isNaN = n
  rcases fl with ⟨i, d, z, o, u, p⟩
  cases m <;> cases n <;> cases i <;> cases z <;> cases d <;> rfl

theorem roundedUp_markDE {g : Format} (q : Rat) (v : Value g) (m : Bool) (ops : List (Bits fmt))
    (fl : Flags) : roundedUp q v (markDE m ops fl) = roundedUp q v fl := by
  unfold roundedUp; rw [markDE_precision]

/-! ## Two-operand arithmetic on its operands -/

/-- The generic operation of each encoded form on its destination `a` and
source `b`, at `x87Policy`. -/
def ArithOp.spec : ArithOp → RoundingMode → Bits fmt → Bits fmt → Bits fmt × Flags
  | .add, rm, a, b => IEEEFloat.Spec.add x87Policy fmt rm a b
  | .sub, rm, a, b => IEEEFloat.Spec.sub x87Policy fmt rm a b
  | .subr, rm, a, b => IEEEFloat.Spec.sub x87Policy fmt rm b a
  | .mul, rm, a, b => IEEEFloat.Spec.mul x87Policy fmt rm a b
  | .div, rm, a, b => IEEEFloat.Spec.div x87Policy fmt rm a b
  | .divr, rm, a, b => IEEEFloat.Spec.div x87Policy fmt rm b a

/-- The exact result of each encoded form on the destination's value `p`
and the source's `q`. -/
def ArithOp.exact : ArithOp → Rat → Rat → Rat
  | .add, p, q => p + q
  | .sub, p, q => p - q
  | .subr, p, q => q - p
  | .mul, p, q => p * q
  | .div, p, q => p / q
  | .divr, p, q => q / p

/-- The result of an instruction from the generic operation's result `r`:
its canonical encoding, the flags with the denormal flag of a marked
operand (`m`) among `ops`, and `C1` for the exact result `q`. -/
def arithOut (r : Bits fmt × Flags) (q : Rat) (m : Bool) (ops : List (Bits fmt)) : F80 × Status :=
  (ofCanon r.1, { flags := markDE m ops r.2, c1 := roundedUp q (decode r.1) (markDE m ops r.2) })

theorem arithOut_swap (r : Bits fmt × Flags) (q : Rat) (m : Bool) (a b : Bits fmt) :
    arithOut r q m [a, b] = arithOut r q m [b, a] := by
  unfold arithOut; rw [markDE_swap]

theorem arithOut_isCanonical (r : Bits fmt × Flags) (q : Rat) (m : Bool) (ops : List (Bits fmt)) :
    (arithOut r q m ops).1.isCanonical = true := isCanonical_ofCanon _

theorem arithOut_dropJ (r : Bits fmt × Flags) (q : Rat) (m : Bool) (ops : List (Bits fmt)) :
    (arithOut r q m ops).1.dropJ = r.1 := XBits.ofCanon_dropJ _

/-- **Two operands with values.**  Every encoded form on operands `a`
(destination) and `b` (source) is the generic operation at `x87Policy`,
with the denormal flag of a marked operand added by `markDE`. -/
theorem arith_some (op : ArithOp) (rm : RoundingMode) (a b : Bits fmt) (da db : Bool) :
    arith op rm (some (a, da)) (some (b, db)) =
      arithOut (op.spec rm a b) (op.exact (decode a).rat (decode b).rat) (da || db) [a, b] := by
  cases op
  · rfl
  · rfl
  · show arithOut _ _ (db || da) [b, a] = _
    rw [Bool.or_comm, arithOut_swap]; rfl
  · rfl
  · rfl
  · show arithOut _ _ (db || da) [b, a] = _
    rw [Bool.or_comm, arithOut_swap]; rfl

theorem arith_none_left (op : ArithOp) (rm : RoundingMode) (y : Operand) :
    arith op rm none y = unsupportedResult := by
  rcases y with _ | ⟨b, db⟩ <;> cases op <;> rfl

theorem arith_none_right (op : ArithOp) (rm : RoundingMode) (x : Operand) :
    arith op rm x none = unsupportedResult := by
  rcases x with _ | ⟨a, da⟩ <;> cases op <;> rfl

/-- **Canonical results** of every two-operand form. -/
theorem arith_isCanonical (op : ArithOp) (rm : RoundingMode) (x y : Operand) :
    (arith op rm x y).1.isCanonical = true := by
  rcases x with _ | ⟨a, da⟩
  · rw [arith_none_left]; exact isCanonical_ofCanon _
  rcases y with _ | ⟨b, db⟩
  · rw [arith_none_right]; exact isCanonical_ofCanon _
  rw [arith_some]; exact arithOut_isCanonical ..

theorem add_isCanonical (rm : RoundingMode) (x y : Operand) : (add rm x y).1.isCanonical = true :=
  arith_isCanonical .add rm x y
theorem sub_isCanonical (rm : RoundingMode) (x y : Operand) : (sub rm x y).1.isCanonical = true :=
  arith_isCanonical .sub rm x y
theorem mul_isCanonical (rm : RoundingMode) (x y : Operand) : (mul rm x y).1.isCanonical = true :=
  arith_isCanonical .mul rm x y
theorem div_isCanonical (rm : RoundingMode) (x y : Operand) : (div rm x y).1.isCanonical = true :=
  arith_isCanonical .div rm x y

theorem arithReg_eq_arith (op : ArithOp) (rm : RoundingMode) (x y : F80) :
    arithReg op rm x y = arith op rm x.operand y.operand := rfl

theorem arithReg_isCanonical (op : ArithOp) (rm : RoundingMode) (x y : F80) :
    (arithReg op rm x y).1.isCanonical = true := arith_isCanonical ..
theorem arithM32_isCanonical (op : ArithOp) (rm : RoundingMode) (x : F80) (m : BitVec 32) :
    (arithM32 op rm x m).1.isCanonical = true := arith_isCanonical ..
theorem arithM64_isCanonical (op : ArithOp) (rm : RoundingMode) (x : F80) (m : BitVec 64) :
    (arithM64 op rm x m).1.isCanonical = true := arith_isCanonical ..
theorem arithInt_isCanonical (op : ArithOp) (rm : RoundingMode) (w : Nat) (x : F80) (n : BitVec w) :
    (arithInt op rm w x n).1.isCanonical = true := arith_isCanonical ..

theorem arithReg_of_operand {op : ArithOp} {rm : RoundingMode} {x y : F80} {a b : Bits fmt}
    {da db : Bool} (hx : x.operand = some (a, da)) (hy : y.operand = some (b, db)) :
    arithReg op rm x y =
      arithOut (op.spec rm a b) (op.exact (decode a).rat (decode b).rat) (da || db) [a, b] := by
  rw [arithReg_eq_arith, hx, hy, arith_some]

/-! ## `C1` of the arithmetic -/

theorem roundedUp_iff {g : Format} (q : Rat) (b : Bits g) (fl : Flags) :
    roundedUp q (decode b) fl = true ↔
      fl.precision = true ∧ (b.isInf = true ∨ q.abs < (decode b).rat.abs) := by
  unfold roundedUp Bits.isInf
  cases hd : decode b with
  | inf s => simp [Value.isInf]
  | finite s be m => simp [Value.isInf, abs_ite]
  | nan s m =>
    simp only [Value.isInf, Bool.and_false, Bool.false_eq_true, false_or, false_iff, not_and]
    intro _ h
    have : (Value.nan s m : Value g).rat = 0 := rfl
    rw [this] at h
    exact absurd h (Rat.not_lt.2 Rat.abs_nonneg)

/-- **`C1` of a two-operand form**: set exactly when the result is inexact
and larger in magnitude than the exact result `op.exact p q` (an infinity
counts as larger). -/
theorem arith_c1 (op : ArithOp) (rm : RoundingMode) (a b : Bits fmt) (da db : Bool) :
    (arith op rm (some (a, da)) (some (b, db))).2.c1 = true ↔
      (arith op rm (some (a, da)) (some (b, db))).2.flags.precision = true ∧
        ((arith op rm (some (a, da)) (some (b, db))).1.dropJ.isInf = true ∨
          (op.exact (decode a).rat (decode b).rat).abs <
            (decode (arith op rm (some (a, da)) (some (b, db))).1.dropJ).rat.abs) := by
  rw [arith_some, arithOut_dropJ]
  exact roundedUp_iff _ _ _

/-- `C1` of a register form, for operands with values `p` and `q`
(canonical or pseudo-denormal, finite). -/
theorem arithReg_c1 {op : ArithOp} {rm : RoundingMode} {x y : F80} {p q : Rat}
    (hx : x.toRat? = some p) (hy : y.toRat? = some q) :
    (arithReg op rm x y).2.c1 = true ↔
      (arithReg op rm x y).2.flags.precision = true ∧
        ((arithReg op rm x y).1.dropJ.isInf = true ∨
          (op.exact p q).abs < (decode (arithReg op rm x y).1.dropJ).rat.abs) := by
  obtain ⟨a, da, hxa, ha⟩ := XBits.toRat?_eq_some hx
  obtain ⟨b, db, hyb, hb⟩ := XBits.toRat?_eq_some hy
  have hp : (decode a).rat = p := by unfold Value.rat; unfold Bits.toRat? at ha; rw [ha]; rfl
  have hq : (decode b).rat = q := by unfold Value.rat; unfold Bits.toRat? at hb; rw [hb]; rfl
  rw [arithReg_eq_arith, hxa, hyb, ← hp, ← hq]
  exact arith_c1 op rm a b da db

/-- Without precision, `C1` is clear. -/
theorem arith_c1_of_precision (op : ArithOp) (rm : RoundingMode) (x y : Operand)
    (h : (arith op rm x y).2.flags.precision = false) : (arith op rm x y).2.c1 = false := by
  rcases x with _ | ⟨a, da⟩
  · rw [arith_none_left]; rfl
  rcases y with _ | ⟨b, db⟩
  · rw [arith_none_right]; rfl
  rw [arith_some] at h ⊢
  unfold arithOut at h ⊢
  unfold roundedUp; rw [h]; rfl

/-! ## Class tables: unsupported operands -/

theorem unsupportedResult_eq : unsupportedResult = (indefinite, { flags := { invalid := true } }) := rfl

/-- **An unsupported destination** (unnormal, pseudo-infinity, pseudo-NaN):
the QNaN floating-point indefinite with invalid alone, whatever the source. -/
theorem arithReg_unsupported_left (op : ArithOp) (rm : RoundingMode) {x : F80}
    (h : (cls x).isUnsupported = true) (y : F80) : arithReg op rm x y = unsupportedResult := by
  rw [arithReg_eq_arith, (XBits.operand_eq_none_iff x).2 h, arith_none_left]

/-- An unsupported source: the indefinite with invalid alone. -/
theorem arithReg_unsupported_right (op : ArithOp) (rm : RoundingMode) (x : F80) {y : F80}
    (h : (cls y).isUnsupported = true) : arithReg op rm x y = unsupportedResult := by
  rw [arithReg_eq_arith, (XBits.operand_eq_none_iff y).2 h, arith_none_right]

/-- **An unsupported operand beats a signalling NaN**: with a signalling
NaN as the other operand, the result is still the indefinite with invalid
alone (the signalling NaN is not propagated). -/
theorem arithReg_unsupported_snan (op : ArithOp) (rm : RoundingMode) {x : F80}
    (h : (cls x).isUnsupported = true) (b : Bits fmt) (_hb : b.isSNaN = true) :
    arithReg op rm x (ofCanon b) = (indefinite, { flags := { invalid := true } }) ∧
      arithReg op rm (ofCanon b) x = (indefinite, { flags := { invalid := true } }) :=
  ⟨arithReg_unsupported_left op rm h _, arithReg_unsupported_right op rm _ h⟩

theorem arithM32_unsupported (op : ArithOp) (rm : RoundingMode) {x : F80}
    (h : (cls x).isUnsupported = true) (m : BitVec 32) : arithM32 op rm x m = unsupportedResult := by
  show arith op rm x.operand _ = _
  rw [(XBits.operand_eq_none_iff x).2 h, arith_none_left]

theorem arithM64_unsupported (op : ArithOp) (rm : RoundingMode) {x : F80}
    (h : (cls x).isUnsupported = true) (m : BitVec 64) : arithM64 op rm x m = unsupportedResult := by
  show arith op rm x.operand _ = _
  rw [(XBits.operand_eq_none_iff x).2 h, arith_none_left]

theorem arithInt_unsupported (op : ArithOp) (rm : RoundingMode) (w : Nat) {x : F80}
    (h : (cls x).isUnsupported = true) (n : BitVec w) : arithInt op rm w x n = unsupportedResult := by
  show arith op rm x.operand _ = _
  rw [(XBits.operand_eq_none_iff x).2 h, arith_none_left]

/-! ## Class tables: pseudo-denormal operands -/

theorem operand_pseudoNormal (x : F80) :
    x.pseudoNormal.operand = some (Bits.ofFields x.sign 1 x.frac, false) := by
  unfold XBits.pseudoNormal; exact XBits.operand_ofCanon _

theorem operand_pseudoDenormal {x : F80} (h : cls x = .pseudoDenormal) :
    x.operand = some (Bits.ofFields x.sign 1 x.frac, true) :=
  (XBits.operand_eq_some_true_iff x _).2 ⟨h, rfl⟩

/-- Marking an operand adds the denormal flag by `markDE` and changes
nothing else. -/
theorem arithOut_mark (r : Bits fmt × Flags) (q : Rat) (m : Bool) (ops : List (Bits fmt)) :
    arithOut r q true ops =
      ((arithOut r q m ops).1,
        { (arithOut r q m ops).2 with flags := markDE true ops (arithOut r q m ops).2.flags }) := by
  unfold arithOut; simp only [markDE_markDE, roundedUp_markDE]

/-- **A pseudo-denormal destination** is read as its normal
(`pseudoNormal`: the same sign and fraction, biased exponent 1, so the same
value): the result and `C1` are those of the normal, and the flags gain the
denormal flag unless an operand is a NaN or the operation raised invalid or
divide-by-zero (`markDE`). -/
theorem arithReg_pseudoDenormal_left (op : ArithOp) (rm : RoundingMode) {x y : F80}
    (h : cls x = .pseudoDenormal) {b : Bits fmt} {db : Bool} (hy : y.operand = some (b, db)) :
    arithReg op rm x y =
      ((arithReg op rm x.pseudoNormal y).1,
        { (arithReg op rm x.pseudoNormal y).2 with
          flags := markDE true [Bits.ofFields x.sign 1 x.frac, b]
            (arithReg op rm x.pseudoNormal y).2.flags }) := by
  rw [arithReg_of_operand (operand_pseudoDenormal h) hy,
    arithReg_of_operand (operand_pseudoNormal x) hy, Bool.true_or, Bool.false_or, arithOut_mark _ _ db]

/-- A pseudo-denormal source, likewise. -/
theorem arithReg_pseudoDenormal_right (op : ArithOp) (rm : RoundingMode) {x y : F80}
    (h : cls y = .pseudoDenormal) {a : Bits fmt} {da : Bool} (hx : x.operand = some (a, da)) :
    arithReg op rm x y =
      ((arithReg op rm x y.pseudoNormal).1,
        { (arithReg op rm x y.pseudoNormal).2 with
          flags := markDE true [a, Bits.ofFields y.sign 1 y.frac]
            (arithReg op rm x y.pseudoNormal).2.flags }) := by
  rw [arithReg_of_operand hx (operand_pseudoDenormal h),
    arithReg_of_operand hx (operand_pseudoNormal y), Bool.or_true, Bool.or_false, arithOut_mark _ _ da]

/-! ## Class tables: canonical operands -/

/-- **Canonical operands**: the generic operation at `x87Policy`, with its
own flags (no extra denormal flag), and `C1`. -/
theorem arithReg_ofCanon (op : ArithOp) (rm : RoundingMode) (a b : Bits fmt) :
    arithReg op rm (ofCanon a) (ofCanon b) =
      (ofCanon (op.spec rm a b).1,
        { flags := (op.spec rm a b).2,
          c1 := roundedUp (op.exact (decode a).rat (decode b).rat) (decode (op.spec rm a b).1)
            (op.spec rm a b).2 }) := by
  have ha : (ofCanon a).operand = some (a, false) := XBits.operand_ofCanon a
  have hb : (ofCanon b).operand = some (b, false) := XBits.operand_ofCanon b
  rw [arithReg_of_operand ha hb]; rfl

/-! ## NaN operands -/

section NaNs

variable {f : Format}

theorem nanWins_total (a b : Bits f) : nanWins a b = true ∨ nanWins b a = true := by
  unfold nanWins nanRank
  simp only
  by_cases hq : a.isQNaN = b.isQNaN
  · rw [hq]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    by_cases hm : a.frac = b.frac
    · rw [hm]
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      cases a.sign <;> cases b.sign <;> simp
    · have h1 : (a.frac != b.frac) = true := by simpa using hm
      have h2 : (b.frac != a.frac) = true := by simpa using Ne.symm hm
      rw [ite_eq_left h1, ite_eq_left h2]
      have : b.frac < a.frac ∨ a.frac < b.frac := by lia
      rcases this with h | h <;> simp [h]
  · have h1 : (a.isQNaN != b.isQNaN) = true := by simpa using hq
    have h2 : (b.isQNaN != a.isQNaN) = true := by simpa using Ne.symm hq
    rw [ite_eq_left h1, ite_eq_left h2]
    cases ha : a.isQNaN <;> cases hb : b.isQNaN <;> simp_all

theorem nanWins_antisymm {a b : Bits f} (ha : a.isNaN = true) (hb : b.isNaN = true)
    (h1 : nanWins a b = true) (h2 : nanWins b a = true) : a = b := by
  unfold nanWins nanRank at h1 h2
  simp only at h1 h2
  have hq : a.isQNaN = b.isQNaN := by
    cases hq : a.isQNaN <;> cases hq' : b.isQNaN <;> simp_all
  have hm : a.frac = b.frac := by
    rw [hq] at h1 h2
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h1 h2
    by_cases hm : a.frac = b.frac
    · exact hm
    · simp [hm, Ne.symm hm] at h1 h2; lia
  have hs : a.sign = b.sign := by
    rw [hq, hm] at h1 h2
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h1 h2
    cases hsa : a.sign <;> cases hsb : b.sign <;> simp_all
  exact Bits.ext_fields hs (by rw [Bits.bexp_of_isNaN ha, Bits.bexp_of_isNaN hb]) hm

/-- The NaN the x87 rule selects between two NaNs does not depend on their
order. -/
theorem nanWins_select_comm {a b : Bits f} (ha : a.isNaN = true) (hb : b.isNaN = true) :
    (if nanWins b a then b else a) = (if nanWins a b then a else b) := by
  cases h1 : nanWins a b <;> cases h2 : nanWins b a
  · rcases nanWins_total a b with h | h <;> simp_all
  · rfl
  · rfl
  · exact (nanWins_antisymm ha hb h1 h2).symm

/-- The NaN result of a two-operand operation with a NaN operand: the
operand NaN quieted, or for two NaNs the winner (`nanWins`) quieted. -/
def nanResult (a b : Bits f) : Bits f :=
  if a.isNaN then (if b.isNaN then NaN.quiet (if nanWins a b then a else b) else NaN.quiet a)
  else NaN.quiet b

theorem nanResult_comm {a b : Bits f} (h : (a.isNaN || b.isNaN) = true) :
    nanResult a b = nanResult b a := by
  unfold nanResult
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · rw [ha, hb] at h; cases h
  · rw [nanWins_select_comm ha hb]

theorem propagate_two (a b : Bits f) (h : (a.isNaN || b.isNaN) = true) :
    X87.propagate [a, b] = some (nanResult a b, { invalid := a.isSNaN || b.isSNaN }) := by
  unfold X87.propagate nanResult
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp_all [List.filter, Bits.isSNaN_of_not_isNaN]
  rw [nanWins_select_comm ha hb]

end NaNs

theorem add_of_nan2 {f : Format} {rm : RoundingMode} {a b : Bits f} {r : Bits f × Flags}
    (h : X87.propagate [a, b] = some r) : IEEEFloat.Spec.add x87Policy f rm a b = r := by
  simp only [IEEEFloat.Spec.add, Policy.unpack2, show x87Policy.flushInput f = none from rfl]
  rw [show x87Policy.nan.nan2 a b = some r from h]

theorem sub_of_nan2 {f : Format} {rm : RoundingMode} {a b : Bits f} {r : Bits f × Flags}
    (h : X87.propagate [a, b] = some r) : IEEEFloat.Spec.sub x87Policy f rm a b = r := by
  simp only [IEEEFloat.Spec.sub, Policy.unpack2, show x87Policy.flushInput f = none from rfl]
  rw [show x87Policy.nan.nan2 a b = some r from h]

theorem mul_of_nan2 {f : Format} {rm : RoundingMode} {a b : Bits f} {r : Bits f × Flags}
    (h : X87.propagate [a, b] = some r) : IEEEFloat.Spec.mul x87Policy f rm a b = r := by
  simp only [IEEEFloat.Spec.mul, Policy.unpack2, show x87Policy.flushInput f = none from rfl]
  rw [show x87Policy.nan.nan2 a b = some r from h]

theorem div_of_nan2 {f : Format} {rm : RoundingMode} {a b : Bits f} {r : Bits f × Flags}
    (h : X87.propagate [a, b] = some r) : IEEEFloat.Spec.div x87Policy f rm a b = r := by
  simp only [IEEEFloat.Spec.div, Policy.unpack2, show x87Policy.flushInput f = none from rfl]
  rw [show x87Policy.nan.nan2 a b = some r from h]

theorem sqrt_of_nan1 {f : Format} {rm : RoundingMode} {a : Bits f} {r : Bits f × Flags}
    (h : X87.propagate [a] = some r) : IEEEFloat.Spec.sqrt x87Policy f rm a = r := by
  simp only [IEEEFloat.Spec.sqrt, Policy.unpack1, show x87Policy.flushInput f = none from rfl]
  rw [show x87Policy.nan.nan1 a = some r from h]

/-- `fma` with a NaN operand is the x87 NaN selection among the three
operands: `x87Policy` does not replace `0 · ∞ + qNaN` by the default NaN. -/
theorem fma_of_nan3 {f : Format} {rm : RoundingMode} {a b c : Bits f} {r : Bits f × Flags}
    (h : X87.propagate [a, b, c] = some r) : IEEEFloat.Spec.fma x87Policy f rm a b c = r := by
  simp only [IEEEFloat.Spec.fma, Policy.unpack3, show x87Policy.flushInput f = none from rfl]
  rw [show x87Policy.nan.nan3 a b c = some r from h]
  rfl

theorem spec_of_nan (op : ArithOp) (rm : RoundingMode) {a b : Bits fmt}
    (h : (a.isNaN || b.isNaN) = true) :
    op.spec rm a b = (nanResult a b, { invalid := a.isSNaN || b.isSNaN }) := by
  have h' : (b.isNaN || a.isNaN) = true := by rw [Bool.or_comm]; exact h
  have e : (nanResult b a, ({ invalid := b.isSNaN || a.isSNaN } : Flags)) =
      (nanResult a b, { invalid := a.isSNaN || b.isSNaN }) := by
    rw [nanResult_comm h', Bool.or_comm]
  cases op
  · exact add_of_nan2 (propagate_two a b h)
  · exact sub_of_nan2 (propagate_two a b h)
  · exact (sub_of_nan2 (propagate_two b a h')).trans e
  · exact mul_of_nan2 (propagate_two a b h)
  · exact div_of_nan2 (propagate_two a b h)
  · exact (div_of_nan2 (propagate_two b a h')).trans e

/-- **A NaN operand.**  With a NaN destination or source, every two-operand
form gives `nanResult` (the NaN operand quieted, or the winner of two NaNs
quieted, the same in either position) with invalid exactly for a signalling
NaN, and nothing else: in particular no denormal flag from the other operand,
subnormal, pseudo-denormal or marked memory operand (SDM Vol. 1 §4.9.2), and
`C1` clear. -/
theorem arith_nan (op : ArithOp) (rm : RoundingMode) {a b : Bits fmt} (da db : Bool)
    (h : (a.isNaN || b.isNaN) = true) :
    arith op rm (some (a, da)) (some (b, db)) =
      (ofCanon (nanResult a b), { flags := { invalid := a.isSNaN || b.isSNaN } }) := by
  rw [arith_some]
  unfold arithOut
  rw [spec_of_nan op rm h, markDE_of_nan _ (by simpa using h)]
  rfl

theorem isNaN_of_isQNaN {f : Format} {a : Bits f} (h : a.isQNaN = true) : a.isNaN = true := by
  rw [Bits.isQNaN_eq] at h; simp only [Bool.and_eq_true] at h; exact h.1

private theorem isQNaN_of_isSNaN' {f : Format} {a : Bits f} (h : a.isSNaN = true) : a.isQNaN = false := by
  rw [Bits.isQNaN_eq, h]; simp

/-- **A quiet NaN beats a signalling one**, as destination or source: the
result is the quiet NaN, with invalid. -/
theorem arith_qnan_snan (op : ArithOp) (rm : RoundingMode) {a b : Bits fmt} (da db : Bool)
    (ha : a.isQNaN = true) (hb : b.isSNaN = true) :
    arith op rm (some (a, da)) (some (b, db)) = (ofCanon a, { flags := { invalid := true } }) ∧
      arith op rm (some (b, db)) (some (a, da)) = (ofCanon a, { flags := { invalid := true } }) := by
  have han := isNaN_of_isQNaN ha
  have hbn := Bits.isNaN_of_isSNaN hb
  have hw : nanResult a b = a := by
    unfold nanResult nanWins nanRank
    simp only [han, hbn, ite_true, ha, isQNaN_of_isSNaN' hb]
    exact Bits.quiet_of_isQNaN Format.x87_wf ha
  have h1 : (a.isNaN || b.isNaN) = true := by rw [han]; rfl
  have h2 : (b.isNaN || a.isNaN) = true := by rw [hbn]; rfl
  constructor
  · rw [arith_nan op rm da db h1, hw, hb, Bool.or_true]
  · rw [arith_nan op rm db da h2, nanResult_comm h2, hw, hb, Bool.true_or]

/-- **Two NaNs of the same kind: the larger significand wins**, in either
position. -/
theorem arith_nan_larger (op : ArithOp) (rm : RoundingMode) {a b : Bits fmt} (da db : Bool)
    (ha : a.isNaN = true) (hb : b.isNaN = true) (hq : a.isQNaN = b.isQNaN) (hm : b.frac < a.frac) :
    (arith op rm (some (a, da)) (some (b, db))).1 = ofCanon (NaN.quiet a) ∧
      (arith op rm (some (b, db)) (some (a, da))).1 = ofCanon (NaN.quiet a) := by
  have hw : nanResult a b = NaN.quiet a := by
    unfold nanResult nanWins nanRank
    have hne : (a.frac != b.frac) = true := by simpa using Nat.ne_of_gt hm
    simp only [ha, hb, ite_true, hq, bne_self_eq_false, Bool.false_eq_true, ite_false, hne,
      decide_eq_true hm]
  have h1 : (a.isNaN || b.isNaN) = true := by rw [ha]; rfl
  have h2 : (b.isNaN || a.isNaN) = true := by rw [hb]; rfl
  constructor
  · rw [arith_nan op rm da db h1, hw]
  · rw [arith_nan op rm db da h2, nanResult_comm h2, hw]

/-- **Equal significands, opposite signs: the positive NaN wins**, in either
position (observed on the AMD EPYC 9R14, and on the Intel Xeon 8488C for
`fadd` and `fmul` of a quiet pair and `fadd` of a signalling pair; the SDM
is silent; docs/SPEC.md, *Sources, and what was observed*, row 1). -/
theorem arith_nan_positive (op : ArithOp) (rm : RoundingMode) {a b : Bits fmt} (da db : Bool)
    (ha : a.isNaN = true) (hb : b.isNaN = true) (hq : a.isQNaN = b.isQNaN) (hm : a.frac = b.frac)
    (hsa : a.sign = false) :
    (arith op rm (some (a, da)) (some (b, db))).1 = ofCanon (NaN.quiet a) ∧
      (arith op rm (some (b, db)) (some (a, da))).1 = ofCanon (NaN.quiet a) := by
  have hw : nanResult a b = NaN.quiet a := by
    unfold nanResult nanWins nanRank
    simp only [ha, hb, ite_true, hq, hm, bne_self_eq_false, Bool.false_eq_true, ite_false, hsa,
      Bool.not_false, Bool.true_or]
  have h1 : (a.isNaN || b.isNaN) = true := by rw [ha]; rfl
  have h2 : (b.isNaN || a.isNaN) = true := by rw [hb]; rfl
  constructor
  · rw [arith_nan op rm da db h1, hw]
  · rw [arith_nan op rm db da h2, nanResult_comm h2, hw]

/-! ## Policy independence -/

theorem x87Policy_nan_lawful : x87Policy.nan.Lawful where
  nan1_none a ha := by
    show X87.propagate [a] = none
    unfold X87.propagate; simp [List.filter, ha]
  nan2_none a b ha hb := by
    show X87.propagate [a, b] = none
    unfold X87.propagate; simp [List.filter, ha, hb]
  nan3_none x y z hx hy hz := by
    show X87.propagate [x, y, z] = none
    unfold X87.propagate; simp [List.filter, hx, hy, hz]
  defaultNaN_isNaN _ hf := NaN.default_isNaN hf

theorem x86Policy_eqExceptNaN_x87 : x86Policy.EqExceptNaN x87Policy := rfl

section Indep

variable {f : Format} (hf : f.WF) (rm : RoundingMode)
include hf

/-- **Policy independence of `add`**: on non-NaN operands, when the SSE
result is not a NaN, the x87 result and flags are the SSE ones (an instance
of `IEEEFloat.Spec.add_indep`). -/
theorem add_x87_x86 {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (IEEEFloat.Spec.add x86Policy f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.add x87Policy f rm a b = IEEEFloat.Spec.add x86Policy f rm a b :=
  IEEEFloat.Spec.add_indep x86Policy_eqExceptNaN_x87 x86Policy_nan_lawful x87Policy_nan_lawful hf
    a b ha hb hr

theorem sub_x87_x86 {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (IEEEFloat.Spec.sub x86Policy f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.sub x87Policy f rm a b = IEEEFloat.Spec.sub x86Policy f rm a b :=
  IEEEFloat.Spec.sub_indep x86Policy_eqExceptNaN_x87 x86Policy_nan_lawful x87Policy_nan_lawful hf
    a b ha hb hr

theorem mul_x87_x86 {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (IEEEFloat.Spec.mul x86Policy f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.mul x87Policy f rm a b = IEEEFloat.Spec.mul x86Policy f rm a b :=
  IEEEFloat.Spec.mul_indep x86Policy_eqExceptNaN_x87 x86Policy_nan_lawful x87Policy_nan_lawful hf
    a b ha hb hr

theorem div_x87_x86 {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hr : (IEEEFloat.Spec.div x86Policy f rm a b).1.isNaN = false) :
    IEEEFloat.Spec.div x87Policy f rm a b = IEEEFloat.Spec.div x86Policy f rm a b :=
  IEEEFloat.Spec.div_indep x86Policy_eqExceptNaN_x87 x86Policy_nan_lawful x87Policy_nan_lawful hf
    a b ha hb hr

theorem sqrt_x87_x86 {a : Bits f} (ha : a.isNaN = false)
    (hr : (IEEEFloat.Spec.sqrt x86Policy f rm a).1.isNaN = false) :
    IEEEFloat.Spec.sqrt x87Policy f rm a = IEEEFloat.Spec.sqrt x86Policy f rm a :=
  IEEEFloat.Spec.sqrt_indep x86Policy_eqExceptNaN_x87 x86Policy_nan_lawful x87Policy_nan_lawful hf
    a ha hr

theorem fma_x87_x86 {a b c : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hc : c.isNaN = false) (hr : (IEEEFloat.Spec.fma x86Policy f rm a b c).1.isNaN = false) :
    IEEEFloat.Spec.fma x87Policy f rm a b c = IEEEFloat.Spec.fma x86Policy f rm a b c :=
  IEEEFloat.Spec.fma_indep x86Policy_eqExceptNaN_x87 x86Policy_nan_lawful x87Policy_nan_lawful hf
    a b c ha hb hc hr

/-- An invalid x87 operation without NaN operands gives the default NaN,
whose 80-bit encoding is the indefinite (`indefinite`). -/
theorem add_x87_default {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : (IEEEFloat.Spec.add x87Policy f rm a b).1.isNaN = true) :
    (IEEEFloat.Spec.add x87Policy f rm a b).1 = NaN.default f :=
  IEEEFloat.Spec.add_eq_defaultNaN x87Policy_nan_lawful hf ha hb h

end Indep

/-- The comparisons use no NaN rule: the x87 comparison is the SSE one
(`ucomis*` for the quiet form, `comis*` for the signalling form). -/
theorem compare_x87_ucomi {f : Format} (a b : Bits f) :
    IEEEFloat.Spec.compare x87Policy f false a b = IEEEFloat.Spec.compare x86Policy f false a b := rfl

theorem compare_x87_comi {f : Format} (a b : Bits f) :
    IEEEFloat.Spec.compare x87Policy f true a b = IEEEFloat.Spec.compare x86Policy f true a b := rfl

/-! ## Divide-by-zero beats the denormal flag -/

/-- **Divide-by-zero suppresses the denormal flag** of a denormal dividend:
a finite nonzero dividend (subnormal, pseudo-denormal or marked memory
operand included) over a zero gives the infinity of the xor sign with
divide-by-zero alone, and `C1` clear. -/
theorem div_by_zero (rm : RoundingMode) {a b : Bits fmt} (da db : Bool) (ha : a.isFinite = true)
    (ha0 : a.isZero = false) (hb : b.isZero = true) :
    div rm (some (a, da)) (some (b, db)) =
      (ofCanon (IEEEFloat.Spec.inf fmt (a.sign != b.sign)), { flags := { divByZero := true } }) := by
  have hx := X86Float.SSE.div_by_zero (rm := rm) ha ha0 hb
  have hs : IEEEFloat.Spec.div x87Policy fmt rm a b = IEEEFloat.Spec.div x86Policy fmt rm a b := by
    refine div_x87_x86 Format.x87_wf rm (Bits.isNaN_eq_false_of_isFinite ha)
      (Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero hb)) ?_
    rw [hx]; exact Bits.isNaN_eq_false_of_isInf (IEEEFloat.Spec.inf_isInf _)
  show arith .div rm _ _ = _
  rw [arith_some]
  unfold arithOut
  simp only [ArithOp.spec]
  rw [hs, hx]
  unfold markDE
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  rfl

/-- The same through `fdiv` and `fdivr`, in either position. -/
theorem arith_div_by_zero (rm : RoundingMode) {a b : Bits fmt} (da db : Bool)
    (ha : a.isFinite = true) (ha0 : a.isZero = false) (hb : b.isZero = true) :
    arith .div rm (some (a, da)) (some (b, db)) =
        (ofCanon (IEEEFloat.Spec.inf fmt (a.sign != b.sign)), { flags := { divByZero := true } }) ∧
      arith .divr rm (some (b, db)) (some (a, da)) =
        (ofCanon (IEEEFloat.Spec.inf fmt (a.sign != b.sign)), { flags := { divByZero := true } }) :=
  ⟨div_by_zero rm da db ha ha0 hb, div_by_zero rm da db ha ha0 hb⟩

/-! ## `fsqrt` -/

theorem sqrt_some (rm : RoundingMode) (a : Bits fmt) (d : Bool) :
    sqrt rm (some (a, d)) =
      (ofCanon (IEEEFloat.Spec.sqrt x87Policy fmt rm a).1,
        { flags := markDE d [a] (IEEEFloat.Spec.sqrt x87Policy fmt rm a).2,
          c1 := (IEEEFloat.Spec.sqrt x87Policy fmt rm a).2.precision &&
            decide ((decode a).rat < (decode (IEEEFloat.Spec.sqrt x87Policy fmt rm a).1).rat *
              (decode (IEEEFloat.Spec.sqrt x87Policy fmt rm a).1).rat) }) := by
  unfold sqrt; simp only [markDE_precision]

private theorem ofCanon_dropJ' (b : Bits fmt) : (ofCanon b).dropJ = b := XBits.ofCanon_dropJ b

theorem sqrt_mark (rm : RoundingMode) (a : Bits fmt) :
    sqrt rm (some (a, true)) =
      ((sqrt rm (some (a, false))).1,
        { (sqrt rm (some (a, false))).2 with
          flags := markDE true [a] (sqrt rm (some (a, false))).2.flags }) := by
  rw [sqrt_some, sqrt_some]; rfl

theorem fsqrt_eq_sqrt (rm : RoundingMode) (x : F80) : fsqrt rm x = sqrt rm x.operand := rfl

theorem sqrt_isCanonical (rm : RoundingMode) (x : Operand) : (sqrt rm x).1.isCanonical = true := by
  rcases x with _ | ⟨a, d⟩
  · exact isCanonical_ofCanon _
  · exact isCanonical_ofCanon _

theorem fsqrt_isCanonical (rm : RoundingMode) (x : F80) : (fsqrt rm x).1.isCanonical = true :=
  sqrt_isCanonical rm _

/-- An unsupported operand of `fsqrt`: the indefinite with invalid alone. -/
theorem fsqrt_unsupported (rm : RoundingMode) {x : F80} (h : (cls x).isUnsupported = true) :
    fsqrt rm x = unsupportedResult := by
  rw [fsqrt_eq_sqrt, (XBits.operand_eq_none_iff x).2 h]; rfl

/-- A pseudo-denormal operand of `fsqrt` is read as its normal, with the
denormal flag unless the operation is invalid. -/
theorem fsqrt_pseudoDenormal (rm : RoundingMode) {x : F80} (h : cls x = .pseudoDenormal) :
    fsqrt rm x =
      ((fsqrt rm x.pseudoNormal).1,
        { (fsqrt rm x.pseudoNormal).2 with
          flags := markDE true [Bits.ofFields x.sign 1 x.frac] (fsqrt rm x.pseudoNormal).2.flags }) := by
  rw [fsqrt_eq_sqrt, fsqrt_eq_sqrt, operand_pseudoDenormal h, operand_pseudoNormal, sqrt_mark]

/-- **`C1` of `fsqrt`**, in the squared form: for an operand with value `q`,
set exactly when the result is inexact and its square exceeds `q`. -/
theorem fsqrt_c1 {rm : RoundingMode} {x : F80} {q : Rat} (hq : x.toRat? = some q) :
    (fsqrt rm x).2.c1 = true ↔
      (fsqrt rm x).2.flags.precision = true ∧
        q < (decode (fsqrt rm x).1.dropJ).rat * (decode (fsqrt rm x).1.dropJ).rat := by
  obtain ⟨a, d, hop, ha⟩ := XBits.toRat?_eq_some hq
  have hp : (decode a).rat = q := by unfold Value.rat; unfold Bits.toRat? at ha; rw [ha]; rfl
  rw [fsqrt_eq_sqrt, hop, sqrt_some]
  simp only [ofCanon_dropJ', Bool.and_eq_true, decide_eq_true_eq, markDE_precision]
  rw [hp]

theorem sqrt_nan (rm : RoundingMode) {a : Bits fmt} (d : Bool) (ha : a.isNaN = true) :
    sqrt rm (some (a, d)) = (ofCanon (NaN.quiet a), { flags := { invalid := a.isSNaN } }) := by
  have hp : X87.propagate [a] = some (NaN.quiet a, { invalid := a.isSNaN }) := by
    unfold X87.propagate; simp [List.filter, ha]
  rw [sqrt_some, sqrt_of_nan1 hp, markDE_of_nan _ (by simp [ha])]
  rfl

/-! ## `fma` -/

theorem fma_of_operand {rm : RoundingMode} {x y z : F80} {a b c : Bits fmt} {da db dc : Bool}
    (hx : x.operand = some (a, da)) (hy : y.operand = some (b, db)) (hz : z.operand = some (c, dc)) :
    fma rm x y z =
      (ofCanon (IEEEFloat.Spec.fma x87Policy fmt rm a b c).1,
        { flags := markDE (da || db || dc) [a, b, c] (IEEEFloat.Spec.fma x87Policy fmt rm a b c).2,
          c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat)
            (decode (IEEEFloat.Spec.fma x87Policy fmt rm a b c).1)
            (IEEEFloat.Spec.fma x87Policy fmt rm a b c).2 }) := by
  rw [Ref.fma_eq_fmaOp, show reg x = some (a, da) from hx, show reg y = some (b, db) from hy,
    show reg z = some (c, dc) from hz]
  unfold Ref.fmaOp
  simp only [roundedUp_markDE]

theorem fma_isCanonical (rm : RoundingMode) (x y z : F80) : (fma rm x y z).1.isCanonical = true := by
  rw [Ref.fma_eq_fmaOp]
  generalize reg x = o1
  generalize reg y = o2
  generalize reg z = o3
  rcases o1 with _ | ⟨a, da⟩ <;> rcases o2 with _ | ⟨b, db⟩ <;> rcases o3 with _ | ⟨c, dc⟩ <;>
    exact isCanonical_ofCanon _

/-- **An unsupported operand of `fma`**, in any position: the indefinite with
invalid alone. -/
theorem fma_unsupported (rm : RoundingMode) {x y z : F80}
    (h : (cls x).isUnsupported = true ∨ (cls y).isUnsupported = true ∨ (cls z).isUnsupported = true) :
    fma rm x y z = unsupportedResult := by
  rw [Ref.fma_eq_fmaOp]
  rcases h with h | h | h
  · rw [show reg x = none from (XBits.operand_eq_none_iff x).2 h]
    generalize reg y = o2; generalize reg z = o3
    rcases o2 with _ | ⟨b, db⟩ <;> rcases o3 with _ | ⟨c, dc⟩ <;> rfl
  · rw [show reg y = none from (XBits.operand_eq_none_iff y).2 h]
    generalize reg x = o1; generalize reg z = o3
    rcases o1 with _ | ⟨b, db⟩ <;> rcases o3 with _ | ⟨c, dc⟩ <;> rfl
  · rw [show reg z = none from (XBits.operand_eq_none_iff z).2 h]
    generalize reg x = o1; generalize reg y = o2
    rcases o1 with _ | ⟨b, db⟩ <;> rcases o2 with _ | ⟨c, dc⟩ <;> rfl

/-- **`C1` of `fma`**: for operands with values `p`, `q`, `r`, set exactly
when the result is inexact and larger in magnitude than `p · q + r`. -/
theorem fma_c1 {rm : RoundingMode} {x y z : F80} {p q r : Rat} (hx : x.toRat? = some p)
    (hy : y.toRat? = some q) (hz : z.toRat? = some r) :
    (fma rm x y z).2.c1 = true ↔
      (fma rm x y z).2.flags.precision = true ∧
        ((fma rm x y z).1.dropJ.isInf = true ∨
          (p * q + r).abs < (decode (fma rm x y z).1.dropJ).rat.abs) := by
  obtain ⟨a, da, hxa, ha⟩ := XBits.toRat?_eq_some hx
  obtain ⟨b, db, hyb, hb⟩ := XBits.toRat?_eq_some hy
  obtain ⟨c, dc, hzc, hc⟩ := XBits.toRat?_eq_some hz
  have hp : (decode a).rat = p := by unfold Value.rat; unfold Bits.toRat? at ha; rw [ha]; rfl
  have hq : (decode b).rat = q := by unfold Value.rat; unfold Bits.toRat? at hb; rw [hb]; rfl
  have hr : (decode c).rat = r := by unfold Value.rat; unfold Bits.toRat? at hc; rw [hc]; rfl
  rw [fma_of_operand hxa hyb hzc]
  simp only [ofCanon_dropJ', markDE_precision]
  rw [← hp, ← hq, ← hr]
  exact roundedUp_iff _ _ _

/-- **`0 · ∞ + qNaN`** (canonical operands, either order of the factors):
the quiet NaN, with no flag at all (the library's choice; SSE does the
same). -/
theorem fma_zero_inf_qnan (rm : RoundingMode) {a b c : Bits fmt}
    (hab : (a.isZero = true ∧ b.isInf = true) ∨ (a.isInf = true ∧ b.isZero = true))
    (hc : c.isQNaN = true) :
    fma rm (ofCanon a) (ofCanon b) (ofCanon c) = (ofCanon c, {}) := by
  have hna : a.isNaN = false := by
    rcases hab with ⟨h, -⟩ | ⟨h, -⟩
    · exact Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero h)
    · exact Bits.isNaN_eq_false_of_isInf h
  have hnb : b.isNaN = false := by
    rcases hab with ⟨-, h⟩ | ⟨-, h⟩
    · exact Bits.isNaN_eq_false_of_isInf h
    · exact Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero h)
  have hnc := isNaN_of_isQNaN hc
  have hp : X87.propagate [a, b, c] = some (c, {}) := by
    unfold X87.propagate
    simp [List.filter, hna, hnb, hnc, Bits.isSNaN_of_not_isNaN hna, Bits.isSNaN_of_not_isNaN hnb,
      Bits.isSNaN_of_isQNaN hc]
    exact Bits.quiet_of_isQNaN Format.x87_wf hc
  have h1 : (ofCanon a).operand = some (a, false) := XBits.operand_ofCanon a
  have h2 : (ofCanon b).operand = some (b, false) := XBits.operand_ofCanon b
  have h3 : (ofCanon c).operand = some (c, false) := XBits.operand_ofCanon c
  rw [fma_of_operand h1 h2 h3, fma_of_nan3 hp]
  rfl

/-! ## Comparisons -/

/-- The condition codes `C3 C2 C0` (and `ZF PF CF`) of a comparison
outcome: `C3` for equal or unordered, `C2` for unordered, `C0` for less or
unordered. -/
theorem cmpCodes_eq (c : Spec.Cmp) :
    cmpCodes c = ((c == .eq || c == .unordered), c == .unordered, (c == .lt || c == .unordered)) := by
  cases c <;> rfl

theorem cmpCodes_injective {c d : Spec.Cmp} (h : cmpCodes c = cmpCodes d) : c = d := by
  cases c <;> cases d <;> first | rfl | (simp [cmpCodes] at h)

/-- **Comparing two operands with values**: the comparison classification
`Spec.cmp`, invalid for any NaN (`signaling`) or only a signalling NaN, and
the denormal flag when no operand is a NaN and one is subnormal or marked
(pseudo-denormal, subnormal memory operand). -/
theorem compare_some (s : Bool) (a b : Bits fmt) (da db : Bool) :
    compare s (some (a, da)) (some (b, db)) =
      (IEEEFloat.Spec.cmp fmt a b,
        { invalid := if s then a.isNaN || b.isNaN else a.isSNaN || b.isSNaN
          denormal := !(a.isNaN || b.isNaN) && (da || db || a.isSubnormal || b.isSubnormal) }) := by
  show (IEEEFloat.Spec.cmp fmt a b, markDE (da || db) [a, b]
    (IEEEFloat.Spec.cmpFlags x87Policy fmt s a b)) = _
  have hd : x87Policy.denormalOperand = true := rfl
  unfold markDE IEEEFloat.Spec.cmpFlags
  cases s <;> cases ha : a.isNaN <;> cases hb : b.isNaN <;>
    simp [hd, ha, hb, Bits.isSNaN_of_not_isNaN] <;>
    cases da <;> cases db <;> cases a.isSubnormal <;> cases b.isSubnormal <;> rfl

theorem compare_none_left (s : Bool) (y : Operand) :
    compare s none y = (.unordered, { invalid := true }) := by
  rcases y with _ | ⟨b, db⟩ <;> rfl

theorem compare_none_right (s : Bool) (x : Operand) :
    compare s x none = (.unordered, { invalid := true }) := by
  rcases x with _ | ⟨b, db⟩ <;> rfl

theorem fcom_eq_compare (x y : F80) :
    fcom x y = cmpOutcome cmpCodes (compare true x.operand y.operand) := rfl
theorem fucom_eq_compare (x y : F80) :
    fucom x y = cmpOutcome cmpCodes (compare false x.operand y.operand) := rfl
theorem fcomi_eq_compare (x y : F80) :
    fcomi x y = cmpOutcomeI cmpCodes (compare true x.operand y.operand) := rfl
theorem fucomi_eq_compare (x y : F80) :
    fucomi x y = cmpOutcomeI cmpCodes (compare false x.operand y.operand) := rfl

section Cmp
variable {x y : F80} {a b : Bits fmt} {da db : Bool}

/-- **`fcom`**: `C3 C2 C0` are the codes of `Spec.cmp`; invalid for any NaN;
`C1` cleared. -/
theorem fcom_of_operand (hx : x.operand = some (a, da)) (hy : y.operand = some (b, db)) :
    fcom x y =
      ⟨some (cmpCodes (IEEEFloat.Spec.cmp fmt a b)),
        { flags := { invalid := (a.isNaN || b.isNaN)
                     denormal := !(a.isNaN || b.isNaN) && (da || db || a.isSubnormal || b.isSubnormal) } }, true⟩ := by
  rw [fcom_eq_compare, hx, hy, compare_some]; rfl

/-- **`fucom`**: the same codes; invalid only for a signalling NaN. -/
theorem fucom_of_operand (hx : x.operand = some (a, da)) (hy : y.operand = some (b, db)) :
    fucom x y =
      ⟨some (cmpCodes (IEEEFloat.Spec.cmp fmt a b)),
        { flags := { invalid := (a.isSNaN || b.isSNaN)
                     denormal := !(a.isNaN || b.isNaN) && (da || db || a.isSubnormal || b.isSubnormal) } }, true⟩ := by
  rw [fucom_eq_compare, hx, hy, compare_some]; rfl

/-- **`fcomi`**: `ZF PF CF` as `comis*` sets them; invalid for any NaN. -/
theorem fcomi_of_operand (hx : x.operand = some (a, da)) (hy : y.operand = some (b, db)) :
    fcomi x y =
      ⟨some (cmpCodes (IEEEFloat.Spec.cmp fmt a b)),
        { flags := { invalid := (a.isNaN || b.isNaN)
                     denormal := !(a.isNaN || b.isNaN) && (da || db || a.isSubnormal || b.isSubnormal) } }, false⟩ := by
  rw [fcomi_eq_compare, hx, hy, compare_some]; rfl

/-- **`fucomi`**: `ZF PF CF` as `ucomis*` sets them; invalid only for a
signalling NaN. -/
theorem fucomi_of_operand (hx : x.operand = some (a, da)) (hy : y.operand = some (b, db)) :
    fucomi x y =
      ⟨some (cmpCodes (IEEEFloat.Spec.cmp fmt a b)),
        { flags := { invalid := (a.isSNaN || b.isSNaN)
                     denormal := !(a.isNaN || b.isNaN) && (da || db || a.isSubnormal || b.isSubnormal) } }, false⟩ := by
  rw [fucomi_eq_compare, hx, hy, compare_some]; rfl

/-- On canonical operands `fucomi` is SSE's `ucomis*` at the x87 format,
codes and flags. -/
theorem fucomi_ofCanon (a b : Bits fmt) :
    fucomi (ofCanon a) (ofCanon b) =
      ⟨some (cmpCodes (IEEEFloat.Spec.compare x86Policy fmt false a b).1), { flags := (IEEEFloat.Spec.compare x86Policy fmt false a b).2 }, false⟩ := by
  rw [fucomi_eq_compare, show (ofCanon a).operand = some (a, false) from XBits.operand_ofCanon a,
    show (ofCanon b).operand = some (b, false) from XBits.operand_ofCanon b]
  rfl

theorem fcomi_ofCanon (a b : Bits fmt) :
    fcomi (ofCanon a) (ofCanon b) =
      ⟨some (cmpCodes (IEEEFloat.Spec.compare x86Policy fmt true a b).1), { flags := (IEEEFloat.Spec.compare x86Policy fmt true a b).2 }, false⟩ := by
  rw [fcomi_eq_compare, show (ofCanon a).operand = some (a, false) from XBits.operand_ofCanon a,
    show (ofCanon b).operand = some (b, false) from XBits.operand_ofCanon b]
  rfl

/-- The IEEE predicates on two registers: `p` holds of the comparison
classification. -/
theorem cmpPredWith_of_operand (s : Bool) (p : CmpPred) (hx : x.operand = some (a, da))
    (hy : y.operand = some (b, db)) :
    (cmpPredWith s p x y).1 = p.holds (IEEEFloat.Spec.cmp fmt a b) := by
  show p.holds (compare _ x.operand y.operand).1 = _
  rw [hx, hy, compare_some]

theorem cmpPred_of_operand (p : CmpPred) (hx : x.operand = some (a, da))
    (hy : y.operand = some (b, db)) : cmpPred p x y = p.holds (IEEEFloat.Spec.cmp fmt a b) :=
  cmpPredWith_of_operand false p hx hy

end Cmp

/-- `ftst` compares with `+0`: the codes of `Spec.cmp a (+0)`, invalid for
any NaN, the denormal flag for a non-NaN subnormal or pseudo-denormal. -/
theorem ftst_of_operand {x : F80} {a : Bits fmt} {da : Bool} (hx : x.operand = some (a, da)) :
    ftst x =
      ⟨some (cmpCodes (IEEEFloat.Spec.cmp fmt a (IEEEFloat.Spec.zero fmt false))),
        { flags := { invalid := a.isNaN, denormal := !a.isNaN && (da || a.isSubnormal) } }, true⟩ := by
  have hz : (IEEEFloat.Spec.zero fmt false).isNaN = false ∧
      (IEEEFloat.Spec.zero fmt false).isSubnormal = false := by
    constructor <;> decide +kernel
  show cmpOutcome cmpCodes (compare true x.operand _) = _
  rw [hx, compare_some, hz.1, hz.2]
  simp only [ite_true, Bool.or_false]
  rfl

/-- An unsupported operand of a comparison, in either position: unordered
(`111`) with invalid alone. -/
theorem fcom_unsupported_left {x : F80} (h : (cls x).isUnsupported = true) (y : F80) :
    fcom x y = ⟨some (true, true, true), { flags := { invalid := true } }, true⟩ := by
  rw [fcom_eq_compare, (XBits.operand_eq_none_iff x).2 h, compare_none_left]; rfl
theorem fcom_unsupported_right (x : F80) {y : F80} (h : (cls y).isUnsupported = true) :
    fcom x y = ⟨some (true, true, true), { flags := { invalid := true } }, true⟩ := by
  rw [fcom_eq_compare, (XBits.operand_eq_none_iff y).2 h, compare_none_right]; rfl
theorem fucom_unsupported_left {x : F80} (h : (cls x).isUnsupported = true) (y : F80) :
    fucom x y = ⟨some (true, true, true), { flags := { invalid := true } }, true⟩ := by
  rw [fucom_eq_compare, (XBits.operand_eq_none_iff x).2 h, compare_none_left]; rfl
theorem fucom_unsupported_right (x : F80) {y : F80} (h : (cls y).isUnsupported = true) :
    fucom x y = ⟨some (true, true, true), { flags := { invalid := true } }, true⟩ := by
  rw [fucom_eq_compare, (XBits.operand_eq_none_iff y).2 h, compare_none_right]; rfl
theorem fcomi_unsupported_left {x : F80} (h : (cls x).isUnsupported = true) (y : F80) :
    fcomi x y = ⟨some (true, true, true), { flags := { invalid := true } }, false⟩ := by
  rw [fcomi_eq_compare, (XBits.operand_eq_none_iff x).2 h, compare_none_left]; rfl
theorem fcomi_unsupported_right (x : F80) {y : F80} (h : (cls y).isUnsupported = true) :
    fcomi x y = ⟨some (true, true, true), { flags := { invalid := true } }, false⟩ := by
  rw [fcomi_eq_compare, (XBits.operand_eq_none_iff y).2 h, compare_none_right]; rfl
theorem fucomi_unsupported_left {x : F80} (h : (cls x).isUnsupported = true) (y : F80) :
    fucomi x y = ⟨some (true, true, true), { flags := { invalid := true } }, false⟩ := by
  rw [fucomi_eq_compare, (XBits.operand_eq_none_iff x).2 h, compare_none_left]; rfl
theorem fucomi_unsupported_right (x : F80) {y : F80} (h : (cls y).isUnsupported = true) :
    fucomi x y = ⟨some (true, true, true), { flags := { invalid := true } }, false⟩ := by
  rw [fucomi_eq_compare, (XBits.operand_eq_none_iff y).2 h, compare_none_right]; rfl
theorem ftst_unsupported {x : F80} (h : (cls x).isUnsupported = true) :
    ftst x = ⟨some (true, true, true), { flags := { invalid := true } }, true⟩ := by
  show cmpOutcome cmpCodes (compare true x.operand _) = _
  rw [(XBits.operand_eq_none_iff x).2 h, compare_none_left]; rfl

/-! ## Memory operands -/

/-- **A signalling NaN memory operand stays signalling**: widening keeps its
sign, puts its fraction at the top of the 63-bit fraction and leaves the
quiet bit clear, so the operation's NaN rule sees a signalling NaN (unlike
`fld`, which quiets it). -/
theorem widenMem_isSNaN {src : Format} (hp1 : 2 ≤ src.p) (hp : src.p ≤ 64) {a : Bits src}
    (ha : a.isSNaN = true) :
    (widenMem src a).1.isSNaN = true ∧ (widenMem src a).1.sign = a.sign ∧ (widenMem src a).2 = false := by
  have hn := Bits.isNaN_of_isSNaN ha
  obtain ⟨hbe, hfr⟩ := (Bits.isNaN_iff a).1 hn
  have hF : fmt.fracBits = 63 := rfl
  have hsf : src.fracBits = src.p - 1 := rfl
  have hk : src.fracBits + (fmt.fracBits - src.fracBits) = 63 := by rw [hF, hsf]; lia
  have hlt := a.frac_lt
  have hpow : (2 : Nat) ^ fmt.fracBits = 2 ^ src.fracBits * 2 ^ (fmt.fracBits - src.fracBits) := by
    rw [← Nat.pow_add, hk, hF]
  have hm : a.frac * 2 ^ (fmt.fracBits - src.fracBits) < 2 ^ fmt.fracBits := by
    rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
  have hb : fmt.maxBExp < 2 ^ fmt.e := by decide
  have hq : ¬ (a.frac / Value.quietBit src % 2 = 1) := by
    unfold Bits.isSNaN at ha
    rw [IEEEFloat.decode_eq_decodeFields] at ha
    unfold IEEEFloat.decodeFields at ha
    simp only [hbe, ite_true, hfr, ite_false, Value.isSNaN, Value.cls] at ha
    intro h; rw [ite_eq_left h] at ha; cases ha
  unfold widenMem
  rw [ite_eq_left hn]
  refine ⟨?_, Bits.sign_ofFields hb hm, rfl⟩
  unfold Bits.isSNaN
  rw [IEEEFloat.decode_eq_decodeFields]
  unfold IEEEFloat.decodeFields
  rw [Bits.bexp_ofFields hb hm, Bits.frac_ofFields hb hm]
  have hne : a.frac * 2 ^ (fmt.fracBits - src.fracBits) ≠ 0 :=
    Nat.mul_ne_zero hfr (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos _))
  have hdiv : a.frac * 2 ^ (fmt.fracBits - src.fracBits) / Value.quietBit fmt =
      a.frac / Value.quietBit src := by
    unfold Value.quietBit
    have : (2 : Nat) ^ (fmt.fracBits - 1) = 2 ^ (src.fracBits - 1) * 2 ^ (fmt.fracBits - src.fracBits) := by
      rw [← Nat.pow_add]; congr 1; rw [hF, hsf] at *; lia
    rw [this, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  simp only [ite_true, hne, ite_false, Value.isSNaN, Value.cls, hdiv, hq]
  rfl

theorem mem32_isSNaN {m : BitVec 32} (h : Bits.isSNaN (f := Format.binary32) m = true) :
    ∃ b, mem32 m = some (b, false) ∧ b.isSNaN = true := by
  obtain ⟨h1, -, h3⟩ := widenMem_isSNaN (src := Format.binary32) (by decide) (by decide) h
  exact ⟨_, by unfold mem32; rw [← h3], h1⟩

theorem mem64_isSNaN {m : BitVec 64} (h : Bits.isSNaN (f := Format.binary64) m = true) :
    ∃ b, mem64 m = some (b, false) ∧ b.isSNaN = true := by
  obtain ⟨h1, -, h3⟩ := widenMem_isSNaN (src := Format.binary64) (by decide) (by decide) h
  exact ⟨_, by unfold mem64; rw [← h3], h1⟩

/-- **A memory form with a signalling NaN operand** and a non-NaN register:
the widened NaN quieted, with invalid. -/
theorem arithM32_snan (op : ArithOp) (rm : RoundingMode) {x : F80} {c : Bits fmt} {dc : Bool}
    (hx : x.operand = some (c, dc)) (hc : c.isNaN = false) {m : BitVec 32}
    (hm : Bits.isSNaN (f := Format.binary32) m = true) :
    arithM32 op rm x m =
      (ofCanon (NaN.quiet (widenMem Format.binary32 m).1), { flags := { invalid := true } }) := by
  obtain ⟨b, hb, hbs⟩ := mem32_isSNaN hm
  have hbe : (widenMem Format.binary32 m).1 = b := by
    have := hb; unfold mem32 at this; injection this with h; rw [h]
  have hbn := Bits.isNaN_of_isSNaN hbs
  show arith op rm x.operand (mem32 m) = _
  rw [hx, hb, arith_nan op rm dc false (by rw [hbn, Bool.or_true]), hbe, hbs, Bool.or_true]
  unfold nanResult; rw [hc, hbn]; rfl

theorem arithM64_snan (op : ArithOp) (rm : RoundingMode) {x : F80} {c : Bits fmt} {dc : Bool}
    (hx : x.operand = some (c, dc)) (hc : c.isNaN = false) {m : BitVec 64}
    (hm : Bits.isSNaN (f := Format.binary64) m = true) :
    arithM64 op rm x m =
      (ofCanon (NaN.quiet (widenMem Format.binary64 m).1), { flags := { invalid := true } }) := by
  obtain ⟨b, hb, hbs⟩ := mem64_isSNaN hm
  have hbe : (widenMem Format.binary64 m).1 = b := by
    have := hb; unfold mem64 at this; injection this with h; rw [h]
  have hbn := Bits.isNaN_of_isSNaN hbs
  show arith op rm x.operand (mem64 m) = _
  rw [hx, hb, arith_nan op rm dc false (by rw [hbn, Bool.or_true]), hbe, hbs, Bool.or_true]
  unfold nanResult; rw [hc, hbn]; rfl

theorem isFinite_of_isSubnormal {f : Format} {a : Bits f} (h : a.isSubnormal = true) :
    a.isFinite = true := by
  unfold Bits.isSubnormal at h; unfold Bits.isFinite
  cases hd : decode a <;> simp_all [Value.isSubnormal, Value.cls, Value.isFinite]
  split at h <;> simp_all

theorem isZero_of_isSubnormal {f : Format} {a : Bits f} (h : a.isSubnormal = true) :
    a.isZero = false := by
  unfold Bits.isSubnormal at h; unfold Bits.isZero
  cases hd : decode a <;> simp_all [Value.isSubnormal, Value.cls, Value.isZero]

/-- **A subnormal memory operand** (binary16, bfloat16, binary32,
binary64) is widened to a canonical normal x87 value with its value, and
marked: reading it raises the denormal flag under the priority rule. -/
theorem widenMem_subnormal {src : Format} (hs : src.WF) (hp : src.p ≤ 64) (he : src.e ≤ 15)
    (hq : fmt.emin ≤ src.emin - src.fracBits) {a : Bits src} (h : a.isSubnormal = true) :
    (widenMem src a).2 = true ∧ (widenMem src a).1.cls = .normal ∧
      (widenMem src a).1.toRat? = a.toRat? := by
  have hfin := isFinite_of_isSubnormal h
  have hz := isZero_of_isSubnormal h
  have hn := Bits.isNaN_eq_false_of_isFinite hfin
  have e : (widenMem src a).1 = (fldFrom src a).1.dropJ := by
    unfold widenMem; rw [ite_eq_right (by rw [hn]; decide)]; exact (ofCanon_dropJ' _).symm
  have e2 : (widenMem src a).2 = a.isSubnormal := by
    unfold widenMem; rw [ite_eq_right (by rw [hn]; decide)]
  refine ⟨by rw [e2, h], ?_, ?_⟩
  · have hc := cls_fldFrom_normal hs hp he hq hfin hz
    have hcan : (fldFrom src a).1 = ofCanon (fldFrom src a).1.dropJ :=
      (XBits.ofCanon_dropJ_of_isCanonical (fldFrom_isCanonical src a)).symm
    rw [hcan] at hc
    unfold cls ofCanon at hc; rw [XBits.cls_ofCanon] at hc
    rw [e]; injection hc
  · rw [e, ← (fldFrom_exact hs hp he hn).2.1]
    conv => rhs; rw [← XBits.ofCanon_dropJ_of_isCanonical (fldFrom_isCanonical src a)]
    exact (XBits.toRat?_ofCanon _).symm

/-- **The denormal flag of a marked operand** (a pseudo-denormal or a
subnormal memory operand): raised when no operand is a NaN and the
operation raises neither invalid nor divide-by-zero. -/
theorem arith_denormal_of_marked (op : ArithOp) (rm : RoundingMode) {a b : Bits fmt} (da : Bool)
    (ha : a.isNaN = false) (hb : b.isNaN = false) (hi : (op.spec rm a b).2.invalid = false)
    (hz : (op.spec rm a b).2.divByZero = false) :
    (arith op rm (some (a, da)) (some (b, true))).2.flags.denormal = true ∧
      (arith op rm (some (b, true)) (some (a, da))).2.flags.denormal =
        (!(op.spec rm b a).2.invalid && !(op.spec rm b a).2.divByZero ||
          (op.spec rm b a).2.denormal) := by
  constructor
  · rw [arith_some]; unfold arithOut
    simp [markDE_denormal, ha, hb, hi, hz]
  · rw [arith_some]; unfold arithOut
    simp [markDE_denormal, ha, hb, Bool.or_comm]

/-- `fcom m32fp` with a subnormal memory operand and a non-NaN register
raises the denormal flag. -/
theorem fcomM32_subnormal {x : F80} {c : Bits fmt} {dc : Bool} (hx : x.operand = some (c, dc))
    (hc : c.isNaN = false) {m : BitVec 32} (hm : Bits.isSubnormal (f := Format.binary32) m = true) :
    (fcomM32 x m).status.flags.denormal = true := by
  obtain ⟨h1, -, h3⟩ := widenMem_subnormal (src := Format.binary32) Format.binary32_wf (by decide)
    (by decide) (by decide) hm
  have hfin := isFinite_of_isSubnormal hm
  have hbn : (widenMem Format.binary32 m).1.isNaN = false := by
    obtain ⟨q, hq⟩ : ∃ q, Bits.toRat? (f := Format.binary32) m = some q :=
      ⟨_, Bits.toRat?_of_isFinite hfin⟩
    rw [hq] at h3
    obtain ⟨s, be, mm, hd⟩ := Bits.exists_finite_of_toRat? h3
    unfold Bits.isNaN; rw [hd]; rfl
  show (cmpOutcome cmpCodes (compare true x.operand (some (widenMem Format.binary32 m)))).status.flags.denormal = true
  rw [hx, show widenMem Format.binary32 m = ((widenMem Format.binary32 m).1, true) from
    Prod.ext rfl h1, compare_some]
  simp [hc, hbn]
  rfl

/-- The comparisons clear `C1`. -/
theorem fcom_c1 (x y : F80) : (fcom x y).status.c1 = false := rfl
theorem fucom_c1 (x y : F80) : (fucom x y).status.c1 = false := rfl
/-- `fcomi` and `fucomi` do not write `C1` (it is left unchanged,
`Env.recordCmp_c1_keep`). -/
theorem fcomi_c1 (x y : F80) : (fcomi x y).writesC1 = false := rfl
theorem fucomi_c1 (x y : F80) : (fucomi x y).writesC1 = false := rfl
theorem fcom_writesC1 (x y : F80) : (fcom x y).writesC1 = true := rfl
theorem fucom_writesC1 (x y : F80) : (fucom x y).writesC1 = true := rfl
theorem ftst_writesC1 (x : F80) : (ftst x).writesC1 = true := rfl
theorem ftst_c1 (x : F80) : (ftst x).status.c1 = false := rfl
theorem fcomM32_c1 (x : F80) (m : BitVec 32) : (fcomM32 x m).status.c1 = false := rfl
theorem fcomM64_c1 (x : F80) (m : BitVec 64) : (fcomM64 x m).status.c1 = false := rfl

/-- Masked, every comparison writes its codes. -/
theorem fcom_codes_isSome (x y : F80) : (fcom x y).codes.isSome = true := rfl
theorem fucom_codes_isSome (x y : F80) : (fucom x y).codes.isSome = true := rfl
theorem fcomi_codes_isSome (x y : F80) : (fcomi x y).codes.isSome = true := rfl
theorem fucomi_codes_isSome (x y : F80) : (fucomi x y).codes.isSome = true := rfl

/-! ## Integer memory operands -/

/-- The exact encoding of an integer read from memory. -/
abbrev intBits (n : Int) : Bits fmt := (IEEEFloat.Spec.ofInt x87Policy fmt .nearestEven n).1

theorem memInt_eq (w : Nat) (n : BitVec w) : memInt w n = some (intBits n.toInt, false) := rfl

/-- **An integer memory operand is exact**: for `w ≤ 64` the operand is
unmarked, finite and has the integer's value. -/
theorem memInt_exact {w : Nat} (hw : w ≤ 64) (n : BitVec w) :
    memInt w n = some (intBits n.toInt, false) ∧ (intBits n.toInt).toRat? = some (n.toInt : Rat) ∧
      (intBits n.toInt).isFinite = true := by
  have h := (fild_exact hw n).1
  have e : (fild w n).1 = ofCanon (intBits n.toInt) := rfl
  rw [e, toRat?_ofCanon] at h
  refine ⟨rfl, h, ?_⟩
  obtain ⟨s, be, m, hd⟩ := Bits.exists_finite_of_toRat? h
  unfold Bits.isFinite; rw [hd]; rfl

/-- `fiadd`, `fisub`, … : the register operation with the integer's exact
encoding as an unmarked source. -/
theorem arithInt_eq_arith (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : F80)
    (n : BitVec w) :
    arithInt op rm w st0 n = arith op rm (reg st0) (some (intBits n.toInt, false)) := rfl

/-! ## The denormal flag of a subnormal `m32fp` addend -/

theorem roundWith_invalid_divByZero (t : Tininess) (f : Format) (rm : RoundingMode) (q : Rat) :
    (roundWith t f rm q).2.invalid = false ∧ (roundWith t f rm q).2.divByZero = false := by
  unfold roundWith
  split
  · exact ⟨rfl, rfl⟩
  · dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl⟩

/-- Addition of two finite values at `x87Policy` raises neither invalid
nor divide-by-zero. -/
theorem add_finite_invalid_divByZero {f : Format} (rm : RoundingMode) {a b : Bits f}
    (ha : a.isFinite = true) (hb : b.isFinite = true) :
    (IEEEFloat.Spec.add x87Policy f rm a b).2.invalid = false ∧
      (IEEEFloat.Spec.add x87Policy f rm a b).2.divByZero = false := by
  have hn : x87Policy.nan.nan2 a b = none := by
    show X87.propagate [a, b] = none
    unfold X87.propagate
    rw [List.filter_eq_nil_iff.mpr (by
      simp [Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hb])]
  obtain ⟨s, be, m, hda⟩ : ∃ s be m, decode a = .finite s be m := by
    unfold Bits.isFinite at ha
    cases hd : decode a <;> rw [hd] at ha <;> first | exact ⟨_, _, _, rfl⟩ | cases ha
  obtain ⟨t, be', m', hdb⟩ : ∃ s be m, decode b = .finite s be m := by
    unfold Bits.isFinite at hb
    cases hd : decode b <;> rw [hd] at hb <;> first | exact ⟨_, _, _, rfl⟩ | cases hb
  simp only [IEEEFloat.Spec.add, Policy.unpack2, show x87Policy.flushInput f = none from rfl, hn,
    hda, hdb]
  generalize hq : (Value.finite s be m : Value f).rat + (Value.finite t be' m' : Value f).rat = q
  unfold Policy.finite
  split
  · exact ⟨rfl, rfl⟩
  · unfold Policy.roundBits
    rw [show x87Policy.round f rm q = roundWith .afterRounding f rm q from rfl]
    have h := roundWith_invalid_divByZero .afterRounding f rm q
    generalize roundWith .afterRounding f rm q = R at h
    obtain ⟨R1, R2⟩ := R
    obtain ⟨h1, h2⟩ := h
    exact ⟨by show (R2.invalid || _) = false; rw [h1]; rfl,
      by show (R2.divByZero || _) = false; rw [h2]; rfl⟩

/-- **`fadd m32fp` with a subnormal memory operand** and a finite
register (a pseudo-denormal included) raises the denormal flag. -/
theorem arithM32_add_subnormal (rm : RoundingMode) {x : F80} {c : Bits fmt} {dc : Bool}
    (hx : x.operand = some (c, dc)) (hc : c.isFinite = true) {m : BitVec 32}
    (hm : Bits.isSubnormal (f := Format.binary32) m = true) :
    (arithM32 .add rm x m).2.flags.denormal = true := by
  obtain ⟨h1, -, h3⟩ := widenMem_subnormal (src := Format.binary32) Format.binary32_wf (by decide)
    (by decide) (by decide) hm
  have hbf : (widenMem Format.binary32 m).1.isFinite = true := by
    obtain ⟨q, hq⟩ : ∃ q, Bits.toRat? (f := Format.binary32) m = some q :=
      ⟨_, Bits.toRat?_of_isFinite (isFinite_of_isSubnormal hm)⟩
    rw [hq] at h3
    obtain ⟨s, be, mm, hd⟩ := Bits.exists_finite_of_toRat? h3
    unfold Bits.isFinite; rw [hd]; rfl
  obtain ⟨hi, hz⟩ := add_finite_invalid_divByZero rm hc hbf
  show (arith .add rm x.operand (some (widenMem Format.binary32 m))).2.flags.denormal = true
  rw [hx, show widenMem Format.binary32 m = ((widenMem Format.binary32 m).1, true) from
    Prod.ext rfl h1]
  exact (arith_denormal_of_marked .add rm dc (Bits.isNaN_eq_false_of_isFinite hc)
    (Bits.isNaN_eq_false_of_isFinite hbf) hi hz).1

end X87
end X86Float
