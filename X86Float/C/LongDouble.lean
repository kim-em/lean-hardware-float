/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C.Basic
public import X86Float.C.Fast
public import X86Float.Consumer.X87
public import X86Float.X87.APIEnv
public import IEEEFloat.Fast.Cmp

open IEEEFloat

@[expose] public section

/-!
# The C view of `long double` on x86-64

C's `long double` on x86-64 is the x87 80-bit format, the value type
`X87.Ext` (in memory it takes 16 bytes, of which bytes 10 to 15 are
padding).  The operations are those of `C.Double`, in the default
environment (control word `0x037F`: round to nearest, precision control
extended, every exception masked).

* **Each operation is the x87 instruction where one exists**: `+ - * /` are
  `fadd`, `fsub`, `fmul`, `fdiv` on registers (`Ext.addWith` …), `sqrtl` is
  `fsqrt`, `-x` is `fchs`, `fabsl` is `fabs`, the comparisons are
  `fucomi`/`fcomi` (`Ext.cmpPred`), `(float)` and `(double)` are
  `fstp m32fp`/`m64fp`, and back `fld m32fp`/`m64fp`, `(int32_t)` and
  `(int64_t)` from integers are `fild`, and the Annex F truncating
  conversions to `int32_t` and `int64_t` are `fisttp`.  The operations that
  read their operands' values are written as functions of
  `XBits.operand` of `toBits` (`liftBin`, `liftUn`, `liftTri`, `storeOp`,
  `toIntAnnexFOp`), the form proofs can use, and proved equal to the
  instructions (`add_eq_fadd`, `sub_eq_fsub`, `mul_eq_fmul`, `div_eq_fdiv`,
  `sqrt_eq_fsqrt`, `fma_eq_x87`, `toFloat_eq_fst32`, `toDouble_eq_fst64`,
  `toInt32AnnexF_eq_fisttp`, `toInt64AnnexF_eq_fisttp`).
* **The proved sequence where compilers use one**: `(long double)` of a
  `uint32_t` zero-extends and uses `fild m64int`, and of a `uint64_t` is
  `Consumer.u64ToExtWith` (equal to `Ext.ofIntWith`, `Consumer.u64ToExtWith_eq`).
* **The specification otherwise**: `fmal` is `Ext.fma` (C11 7.12.13.1
  requires one rounding; there is no instruction), `fminl`/`fmaxl` are the
  architecture-neutral `C.fmin`/`C.fmax` on the operands' values, the
  ordinary-C conversions to integers are `Ext.toInt32?` and the others, the
  Annex F unsigned conversions are `C.toUIntAnnexF`, and the 128-bit
  conversions are `Ext.ofInt128`, `Ext.ofUInt128` and `Ext.toInt128?`,
  `Ext.toUInt128?`.

**Pseudo-denormals** are finite values: every operation reads one as its
value, the value of the canonical normal with biased exponent 1, as the
hardware does.  So `fpclassify` of a pseudo-denormal is `normal`.  The
sign-bit operations `-x`, `fabsl` and `copysignl` change only the sign bit,
of every encoding (IEEE 754-2019 §5.5.1), so they keep a pseudo-denormal.

**Unsupported encodings** (unnormals, pseudo-infinities, pseudo-NaNs) are
outside the C contract.  No operation on canonical values or
pseudo-denormals produces one (the computing operations return canonical
encodings, and `-x`, `fabsl` and `copysignl` keep the class).  On them the
functions return the hardware result: the instruction's result where the
operation is an instruction (the QNaN floating-point indefinite with
invalid for arithmetic, the destination's default NaN for `(float)` and
`(double)`, the integer indefinite for `fisttp`, unordered for the
comparisons), and on the same reading otherwise.  The classification
macros follow the comparisons: an unsupported encoding compares unordered
with itself, so `isnan` is true and `fpclassify` is `FP_NAN`, and it is
neither infinite nor finite.  `fminl`/`fmaxl` of an unsupported operand
give the indefinite, as the arithmetic instructions do.  Whether a C
implementation treats these encodings as trap representations (C11
6.2.6.1) is not decided here.

**Precision.** The default control word sets precision control to
extended, so the arithmetic rounds to the 64-bit significand of the
format.  Other control words are modelled by the `Ext.…Env` functions
(`X86Float/X87/APIEnv.lean`).
-/

namespace X86Float
namespace C
namespace LongDouble

open X87

abbrev T := X87.Ext

/-- The value an operation reads from an operand: `XBits.operand` without
its denormal-operand mark; `none` for an unsupported encoding. -/
def value? (x : T) : Option (Bits X87.fmt) := x.toBits.operand.map Prod.fst

/-- Is the encoding one the C contract covers (not unsupported)? -/
def supported (x : T) : Bool := x.toBits.operand.isSome

/-! ## Arithmetic

Each operation is written as a function of the operands' values
(`XBits.operand` of `toBits`), and proved equal to the x87 instruction below
(`add_eq_fadd` and the others).  The kernel cannot evaluate an x87
instruction on a variable operand, so this form is the one proofs use. -/

/-- The x87 result of a binary operation on operand values, in the default
environment: `fadd`, `fsub`, `fmul`, `fdiv` under `x87Policy`, and the
architecture-neutral `fmin`/`fmax`. -/
def BinOp.eval87 : IEEEFloat.C.BinOp → Bits X87.fmt → Bits X87.fmt → Bits X87.fmt
  | .add, a, b => (IEEEFloat.Spec.add x87Policy X87.fmt .nearestEven a b).1
  | .sub, a, b => (IEEEFloat.Spec.sub x87Policy X87.fmt .nearestEven a b).1
  | .mul, a, b => (IEEEFloat.Spec.mul x87Policy X87.fmt .nearestEven a b).1
  | .div, a, b => (IEEEFloat.Spec.div x87Policy X87.fmt .nearestEven a b).1
  | .fmin, a, b => IEEEFloat.C.fmin a b
  | .fmax, a, b => IEEEFloat.C.fmax a b

/-- A binary operation on two operand values; the QNaN floating-point
indefinite if an operand is unsupported (as the arithmetic instructions
give). -/
def liftBin (g : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt) :
    Option (Bits X87.fmt × Bool) → Option (Bits X87.fmt × Bool) → F80
  | some (a, _), some (b, _) => ofCanon (g a b)
  | none, _ => indefinite
  | some _, none => indefinite

/-- `a + b` (`fadd`, `add_eq_fadd`). -/
def add (a b : T) : T := .ofBits (liftBin (BinOp.eval87 .add) a.toBits.operand b.toBits.operand)
/-- `a - b` (`fsub`). -/
def sub (a b : T) : T := .ofBits (liftBin (BinOp.eval87 .sub) a.toBits.operand b.toBits.operand)
/-- `a * b` (`fmul`). -/
def mul (a b : T) : T := .ofBits (liftBin (BinOp.eval87 .mul) a.toBits.operand b.toBits.operand)
/-- `a / b` (`fdiv`). -/
def div (a b : T) : T := .ofBits (liftBin (BinOp.eval87 .div) a.toBits.operand b.toBits.operand)
/-- `fminl`: `C.fmin` on the operands' values. -/
def fmin (a b : T) : T := .ofBits (liftBin (BinOp.eval87 .fmin) a.toBits.operand b.toBits.operand)
/-- `fmaxl`: `C.fmax` on the operands' values. -/
def fmax (a b : T) : T := .ofBits (liftBin (BinOp.eval87 .fmax) a.toBits.operand b.toBits.operand)

/-- A unary operation on an operand value; the indefinite if it is
unsupported. -/
def liftUn (g : Bits X87.fmt → Bits X87.fmt) : Option (Bits X87.fmt × Bool) → F80
  | some (a, _) => ofCanon (g a)
  | none => indefinite

/-- A ternary operation on three operand values. -/
def liftTri (g : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt → Bits X87.fmt) :
    Option (Bits X87.fmt × Bool) → Option (Bits X87.fmt × Bool) → Option (Bits X87.fmt × Bool) → F80
  | some (a, _), some (b, _), some (c, _) => ofCanon (g a b c)
  | none, _, _ => indefinite
  | some _, none, _ => indefinite
  | some _, some _, none => indefinite

/-- `sqrtl` (`fsqrt`, `sqrt_eq_fsqrt`). -/
def sqrt (a : T) : T :=
  .ofBits (liftUn (fun b => (IEEEFloat.Spec.sqrt x87Policy X87.fmt .nearestEven b).1) a.toBits.operand)

/-- `fmal`: the library's correctly rounded `Ext.fma` (`fma_eq_x87`). -/
def fma (x y z : T) : T :=
  .ofBits (liftTri (fun a b c => (IEEEFloat.Spec.fma x87Policy X87.fmt .nearestEven a b c).1)
    x.toBits.operand y.toBits.operand z.toBits.operand)

/-- `-a` (`fchs`). -/
def neg (a : T) : T := a.neg
/-- `fabsl` (`fabs`). -/
def fabs (a : T) : T := a.abs

/-- `copysignl(x, y)`: `x` with the sign bit of `y`, on every encoding
(`C.copysign` on the `J`-dropped encodings, keeping `x`'s `J` bit). -/
def copysign (x y : T) : T :=
  .ofBits (XBits.insertJ x.toBits.jbit (IEEEFloat.C.copysign x.toBits.dropJ y.toBits.dropJ))

/-! ## Classification -/

/-- `signbit`: the sign bit, of every encoding. -/
def signbit (a : T) : Bool := a.sign

/-- The classification of an operand value; an unsupported encoding is
classified as the comparisons see it, a NaN. -/
def fpclassifyOp : Option (Bits X87.fmt × Bool) → C.FpCategory
  | some (a, _) => C.fpclassify a
  | none => .nan

def fpclassify (a : T) : C.FpCategory := fpclassifyOp a.toBits.operand
def isnan (a : T) : Bool := fpclassify a == .nan
def isinf (a : T) : Bool := fpclassify a == .infinite
def isfinite (a : T) : Bool := fpclassify a == .zero || fpclassify a == .subnormal ||
  fpclassify a == .normal

/-! ## Comparisons -/

/-- `==`, `!=`, `<`, `<=`, `>`, `>=` (IEEE predicates; `!=` is true for NaNs). -/
def eq (a b : T) : Bool := Ext.cmpPred .eq a b
def ne (a b : T) : Bool := !Ext.cmpPred .eq a b
def lt (a b : T) : Bool := Ext.cmpPred .lt a b
def le (a b : T) : Bool := Ext.cmpPred .le a b
def gt (a b : T) : Bool := Ext.cmpPred .lt b a
def ge (a b : T) : Bool := Ext.cmpPred .le b a

/-! ## Conversions between floating types -/

/-- A store to `dst` of an operand value, rounding to nearest; the
destination's default NaN for an unsupported encoding. -/
def storeOp (dst : Format) : Option (Bits X87.fmt × Bool) → Bits dst
  | some (b, _) => (IEEEFloat.Spec.convert x86Policy .nearestEven X87.fmt dst b).1
  | none => NaN.default dst

/-- `(float) x` (`fstp m32fp`, `toFloat_eq_fst32`). -/
def toFloat (a : T) : IEEEFloat.F32 := .ofBits (storeOp Format.binary32 a.toBits.operand)
/-- `(double) x` (`fstp m64fp`, `toDouble_eq_fst64`). -/
def toDouble (a : T) : IEEEFloat.F64 := .ofBits (storeOp Format.binary64 a.toBits.operand)
/-- `(long double) f` (`fld m32fp`): exact. -/
def ofFloat (a : IEEEFloat.F32) : T := Ext.ofF32 a
/-- `(long double) d` (`fld m64fp`): exact. -/
def ofDouble (a : IEEEFloat.F64) : T := Ext.ofF64 a

/-! ## Integer to `long double` -/

/-- `(long double) n` for `int32_t` (`fild m32int`): exact. -/
def ofInt32 (n : Int32) : T := Ext.ofInt32 n
/-- `(long double) n` for `int64_t` (`fild m64int`): exact. -/
def ofInt64 (n : Int64) : T := Ext.ofInt64 n
/-- `(long double) n` for `uint32_t`: zero-extended, then `fild m64int`. -/
def ofUInt32 (n : UInt32) : T := Ext.ofInt64 n.toUInt64.toInt64
/-- `(long double) n` for `uint64_t`: the sequence `Consumer.u64ToExtWith`. -/
def ofUInt64 (n : UInt64) : T := (Consumer.u64ToExtWith .nearestEven n).1
/-- `(long double) n` for `__int128`: rounded to nearest even
(`Ext.ofInt128`); every 128-bit integer is far below `LDBL_MAX`. -/
def ofInt128 (n : BitVec 128) : T := Ext.ofInt128 n
/-- `(long double) n` for `unsigned __int128`. -/
def ofUInt128 (n : BitVec 128) : T := Ext.ofUInt128 n

/-! ## `long double` to integer -/

/-- Ordinary C (6.3.1.4): truncation; `none` (undefined behaviour) for a
NaN, an infinity, an unsupported encoding or an out-of-range value. -/
def toInt32? (a : T) : Option Int32 := a.toInt32?
def toInt64? (a : T) : Option Int64 := a.toInt64?
def toUInt32? (a : T) : Option UInt32 := a.toUInt32?
def toUInt64? (a : T) : Option UInt64 := a.toUInt64?
/-- To `__int128` and `unsigned __int128`, as `BitVec 128`. -/
def toInt128? (a : T) : Option (BitVec 128) := a.toInt128?
def toUInt128? (a : T) : Option (BitVec 128) := a.toUInt128?

/-- Annex F (F.4) conversion to a `w`-bit signed integer, truncating
(`fisttp`, `toInt32AnnexF_eq_fisttp`): the integer indefinite with invalid
for a NaN, an infinity, an out-of-range value or an unsupported encoding. -/
def toIntAnnexFOp (w : Nat) : Option (Bits X87.fmt × Bool) → BitVec w × Flags
  | some (a, _) => IEEEFloat.Spec.toInt x87Policy X87.fmt .towardZero true w a
  | none => (X86Float.intIndefinite w, { invalid := true })

/-- Annex F (F.4) `(int32_t) x` (`fisttp m32int`). -/
def toInt32AnnexF (a : T) : Int32 × Flags :=
  let r := toIntAnnexFOp 32 a.toBits.operand; (Int32.ofBitVec r.1, r.2)
/-- Annex F (F.4) `(int64_t) x` (`fisttp m64int`). -/
def toInt64AnnexF (a : T) : Int64 × Flags :=
  let r := toIntAnnexFOp 64 a.toBits.operand; (Int64.ofBitVec r.1, r.2)

/-- Annex F (F.4) conversion to a `w`-bit unsigned integer
(`C.toUIntAnnexF` on the operand's value); an unsupported encoding raises
invalid with the unspecified value all ones. -/
def toUIntAnnexFOp (w : Nat) : Option (Bits X87.fmt × Bool) → BitVec w × Flags
  | some (a, _) => C.toUIntAnnexF w a
  | none => (BitVec.allOnes w, { invalid := true })

def toUInt32AnnexF (a : T) : UInt32 × Flags :=
  let r := toUIntAnnexFOp 32 a.toBits.operand; (UInt32.ofBitVec r.1, r.2)
def toUInt64AnnexF (a : T) : UInt64 × Flags :=
  let r := toUIntAnnexFOp 64 a.toBits.operand; (UInt64.ofBitVec r.1, r.2)

/-! ## The NaN relation -/

/-- Is the encoding a (canonical) NaN of the format? -/
def isNaNEnc (x : T) : Bool := x.toBits.isCanonical && Bits.isNaN x.toBits.dropJ

/-- Is the encoding unsupported? -/
def isUnsupported (x : T) : Bool := x.toBits.operand.isNone

/-- The payload-agnostic NaN relation on `long double`: bit-equal, or both
NaNs (whatever their signs, payloads and kinds), or both unsupported.  An
unsupported encoding is related to no other encoding. -/
def NaNRel (x y : T) : Prop :=
  x = y ∨ (isNaNEnc x = true ∧ isNaNEnc y = true) ∨
    (isUnsupported x = true ∧ isUnsupported y = true)

instance (x y : T) : Decidable (NaNRel x y) := inferInstanceAs (Decidable (_ ∨ _))

/-! ## The operations are the x87 instructions -/

private theorem liftBin_eq_arith2 (g : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt)
    (op : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt × Flags) (ex : Rat → Rat → Rat)
    (hg : ∀ a b, g a b = (op a b).1) (o1 o2 : Option (Bits X87.fmt × Bool)) :
    liftBin g o1 o2 = (arith2 op ex o1 o2).1 := by
  rcases o1 with _ | ⟨a, da⟩
  · rfl
  rcases o2 with _ | ⟨b, db⟩
  · rfl
  rw [Consumer.arith2_some]
  show ofCanon (g a b) = ofCanon (op a b).1
  rw [hg]

theorem add_eq_fadd (x y : T) : add x y = Ext.add x y := by
  rw [show Ext.add x y = Ext.ofBits (arithReg .add .nearestEven x.toBits y.toBits).1 from rfl,
    show arithReg .add .nearestEven x.toBits y.toBits =
      arith2 (IEEEFloat.Spec.add x87Policy X87.fmt .nearestEven) (· + ·) x.toBits.operand
        y.toBits.operand from rfl]
  exact congrArg Ext.ofBits (liftBin_eq_arith2 _ _ _ (fun _ _ => rfl) _ _)
theorem sub_eq_fsub (x y : T) : sub x y = Ext.sub x y := by
  rw [show Ext.sub x y = Ext.ofBits (arithReg .sub .nearestEven x.toBits y.toBits).1 from rfl,
    show arithReg .sub .nearestEven x.toBits y.toBits =
      arith2 (IEEEFloat.Spec.sub x87Policy X87.fmt .nearestEven) (· - ·) x.toBits.operand
        y.toBits.operand from rfl]
  exact congrArg Ext.ofBits (liftBin_eq_arith2 _ _ _ (fun _ _ => rfl) _ _)
theorem mul_eq_fmul (x y : T) : mul x y = Ext.mul x y := by
  rw [show Ext.mul x y = Ext.ofBits (arithReg .mul .nearestEven x.toBits y.toBits).1 from rfl,
    show arithReg .mul .nearestEven x.toBits y.toBits =
      arith2 (IEEEFloat.Spec.mul x87Policy X87.fmt .nearestEven) (· * ·) x.toBits.operand
        y.toBits.operand from rfl]
  exact congrArg Ext.ofBits (liftBin_eq_arith2 _ _ _ (fun _ _ => rfl) _ _)
theorem div_eq_fdiv (x y : T) : div x y = Ext.div x y := by
  rw [show Ext.div x y = Ext.ofBits (arithReg .div .nearestEven x.toBits y.toBits).1 from rfl,
    show arithReg .div .nearestEven x.toBits y.toBits =
      arith2 (IEEEFloat.Spec.div x87Policy X87.fmt .nearestEven) (· / ·) x.toBits.operand
        y.toBits.operand from rfl]
  exact congrArg Ext.ofBits (liftBin_eq_arith2 _ _ _ (fun _ _ => rfl) _ _)

theorem sqrt_eq_fsqrt (x : T) : sqrt x = Ext.sqrt x := by
  rw [show Ext.sqrt x = Ext.ofBits (X87.sqrt .nearestEven x.toBits.operand).1 from rfl,
    show sqrt x = Ext.ofBits (liftUn (fun b => (IEEEFloat.Spec.sqrt x87Policy X87.fmt .nearestEven b).1)
      x.toBits.operand) from rfl]
  congr 1
  rcases x.toBits.operand with _ | ⟨a, da⟩ <;> rfl

/-- `X87.fma` as a function of the operands (its own match, so that the
kernel compares it with `X87.fma` structurally). -/
def fmaOp (rm : RoundingMode) (o1 o2 o3 : Operand) : F80 × Status :=
  X87.fma.match_1 (fun _ _ _ => F80 × Status) o1 o2 o3
    (fun a da b db c dc =>
      let r := IEEEFloat.Spec.fma x87Policy fmt rm a b c
      let fl := markDE (da || db || dc) [a, b, c] r.2
      let c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat) (decode r.1) fl
      (ofCanon r.1, { flags := fl, c1 := c1 }))
    (fun _ _ _ => unsupportedResult)

theorem fma_eq_fmaOp (rm : RoundingMode) (x y z : F80) :
    X87.fma rm x y z = fmaOp rm (reg x) (reg y) (reg z) := rfl

theorem fma_eq_x87 (x y z : T) : fma x y z = Ext.fma x y z := by
  rw [show Ext.fma x y z = Ext.ofBits (X87.fma .nearestEven x.toBits y.toBits z.toBits).1 from rfl,
    show fma x y z = Ext.ofBits (liftTri (fun a b c => (IEEEFloat.Spec.fma x87Policy X87.fmt .nearestEven a b c).1)
      x.toBits.operand y.toBits.operand z.toBits.operand) from rfl, fma_eq_fmaOp,
    show reg x.toBits = x.toBits.operand from rfl, show reg y.toBits = y.toBits.operand from rfl,
    show reg z.toBits = z.toBits.operand from rfl]
  congr 1
  rcases x.toBits.operand with _ | ⟨a, da⟩
  · rfl
  rcases y.toBits.operand with _ | ⟨b, db⟩
  · rfl
  rcases z.toBits.operand with _ | ⟨c, dc⟩ <;> rfl

theorem toFloat_eq_fst32 (x : T) : toFloat x = Ext.toF32 x := by
  rw [Ext.toF32.eq_1, Ext.toF32With.eq_1, toFloat.eq_1,
    show fst32 .nearestEven x.toBits = fstOp Format.binary32 .nearestEven x.toBits.operand from rfl]
  congr 1
  rcases x.toBits.operand with _ | ⟨a, da⟩
  · rfl
  · exact (convert_store_fst _ _ _ _).symm

theorem toDouble_eq_fst64 (x : T) : toDouble x = Ext.toF64 x := by
  rw [Ext.toF64.eq_1, Ext.toF64With.eq_1, toDouble.eq_1,
    show fst64 .nearestEven x.toBits = fstOp Format.binary64 .nearestEven x.toBits.operand from rfl]
  congr 1
  rcases x.toBits.operand with _ | ⟨a, da⟩
  · rfl
  · exact (convert_store_fst _ _ _ _).symm

private theorem toIntAnnexFOp_eq (w : Nat) (x : T) :
    toIntAnnexFOp w x.toBits.operand = ((fisttp w x.toBits).1, (fisttp w x.toBits).2.flags) := by
  rw [fisttp_eq, fist_eq_fistOp]
  rcases x.toBits.operand with _ | ⟨a, da⟩
  · rfl
  · exact Prod.ext rfl rfl

theorem toInt32AnnexF_eq_fisttp (x : T) :
    toInt32AnnexF x = ((Ext.cvtt32With x).1, (Ext.cvtt32With x).2.flags) := by
  rw [toInt32AnnexF.eq_1, Ext.cvtt32With.eq_1]
  have h := toIntAnnexFOp_eq 32 x
  generalize toIntAnnexFOp 32 x.toBits.operand = o at h ⊢
  subst h
  generalize fisttp 32 x.toBits = q
  obtain ⟨a, st⟩ := q
  rfl
theorem toInt64AnnexF_eq_fisttp (x : T) :
    toInt64AnnexF x = ((Ext.cvtt64With x).1, (Ext.cvtt64With x).2.flags) := by
  rw [toInt64AnnexF.eq_1, Ext.cvtt64With.eq_1]
  have h := toIntAnnexFOp_eq 64 x
  generalize toIntAnnexFOp 64 x.toBits.operand = o at h ⊢
  subst h
  generalize fisttp 64 x.toBits = q
  obtain ⟨a, st⟩ := q
  rfl

/-! ## The compiled operations

The arithmetic and the stores above are written over the specification;
these `@[csimp]` hooks compile them as the x87 instructions they equal, the
fast functions of `X86Float/X87/Fast/Csimp.lean`. -/

/-- `toInt32AnnexF` compiled: `fisttp m32int`. -/
def toInt32AnnexFFast (x : T) : Int32 × Flags :=
  let r := X87.Fast.Ext.cvtt32With x; (r.1, r.2.flags)
/-- `toInt64AnnexF` compiled: `fisttp m64int`. -/
def toInt64AnnexFFast (x : T) : Int64 × Flags :=
  let r := X87.Fast.Ext.cvtt64With x; (r.1, r.2.flags)

@[csimp] theorem add_eq_fast : @add = @X87.Fast.Ext.add := by
  funext x y; rw [add_eq_fadd, Ext.add_eq_fast]
@[csimp] theorem sub_eq_fast : @sub = @X87.Fast.Ext.sub := by
  funext x y; rw [sub_eq_fsub, Ext.sub_eq_fast]
@[csimp] theorem mul_eq_fast : @mul = @X87.Fast.Ext.mul := by
  funext x y; rw [mul_eq_fmul, Ext.mul_eq_fast]
@[csimp] theorem div_eq_fast : @div = @X87.Fast.Ext.div := by
  funext x y; rw [div_eq_fdiv, Ext.div_eq_fast]
@[csimp] theorem sqrt_eq_fast : @sqrt = @X87.Fast.Ext.sqrt := by
  funext x; rw [sqrt_eq_fsqrt, Ext.sqrt_eq_fast]
@[csimp] theorem fma_eq_fast : @fma = @X87.Fast.Ext.fma := by
  funext x y z; rw [fma_eq_x87, Ext.fma_eq_fast]
@[csimp] theorem toFloat_eq_fast : @toFloat = @X87.Fast.Ext.toF32 := by
  funext x; rw [toFloat_eq_fst32, Ext.toF32_eq_fast]
@[csimp] theorem toDouble_eq_fast : @toDouble = @X87.Fast.Ext.toF64 := by
  funext x; rw [toDouble_eq_fst64, Ext.toF64_eq_fast]
@[csimp] theorem toInt32AnnexF_eq_fast : @toInt32AnnexF = @toInt32AnnexFFast := by
  funext x; rw [toInt32AnnexF_eq_fisttp, toInt32AnnexFFast, ← Ext.cvtt32With_eq_fast]
@[csimp] theorem toInt64AnnexF_eq_fast : @toInt64AnnexF = @toInt64AnnexFFast := by
  funext x; rw [toInt64AnnexF_eq_fisttp, toInt64AnnexFFast, ← Ext.cvtt64With_eq_fast]

/-! ## The unsigned Annex F conversions and `fminl`/`fmaxl`, compiled

`C.toUIntAnnexF` and `C.fmin`/`C.fmax` have no instruction; these hooks
compile them as integer kernels on the words (the conversion) and on the
encodings' sign-magnitude keys (the comparison in `fminl`/`fmaxl`). -/

section
open X87.Fast IEEEFloat.Fast

/-- `C.toUIntAnnexF` of a supported finite operand `(-1)^neg · lo · 2^q`. -/
def toUIntAnnexFFin (w : Nat) (neg : Bool) (lo : UInt64) (q : Int) : BitVec w × Flags :=
  if lo == 0 then (BitVec.ofNat w 0, {})
  else match toIntMag .towardZero neg lo q with
    | none => (BitVec.allOnes w, { invalid := true })
    | some (t, inex, _) =>
      if t ≤ toIntLim false w neg then (BitVec.ofNat w t.toNat, { precision := inex })
      else (BitVec.allOnes w, { invalid := true })

/-- `toUIntAnnexFOp w x.operand` on the words, for `1 ≤ w ≤ 64`. -/
@[inline] def toUIntAnnexFWord (w : Nat) (x : T) : BitVec w × Flags :=
  let hi := x.se
  let lo := x.sig
  let be := beU hi
  if be != 0 && !jU lo then (BitVec.allOnes w, { invalid := true })
  else if be == 0x7FFF then (BitVec.allOnes w, { invalid := true })
  else toUIntAnnexFFin w (sgnU hi) lo (((max be.toNat 1 : Nat) : Int) - 16446)

theorem precision_isIntI (v : Value X87.fmt) :
    ((((IEEEFloat.Ref.roundIntI X87.fmt .towardZero v : Int) : Rat)) != v.rat) =
      !IEEEFloat.Ref.isIntI X87.fmt v := by
  have := IEEEFloat.Ref.isIntI_iff X87.fmt .towardZero v
  cases h : IEEEFloat.Ref.isIntI X87.fmt v <;> simp_all

theorem toUIntAnnexFFin_eq (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) (b : Bits X87.fmt)
    (s : Bool) (be fr : Nat) (lo : UInt64) (q : Int) (hd : decode b = .finite s be fr)
    (hsig : (Value.finite s be fr : Value X87.fmt).sig = lo.toNat)
    (hq : (Value.finite s be fr : Value X87.fmt).qexp = q) :
    toUIntAnnexFFin w s lo q = C.toUIntAnnexF w b := by
  unfold C.toUIntAnnexF
  rw [← Spec.toIntRound?_towardZero, ← IEEEFloat.Ref.toIntRoundI?_eq]
  unfold IEEEFloat.Ref.toIntRoundI?
  rw [hd]
  simp only
  have hP := precision_isIntI (Value.finite s be fr)
  rw [X87.Fast.roundIntI_fin, isIntI_fin, hsig, hq] at hP
  rw [X87.Fast.roundIntI_fin, hsig, hq]
  have hlim := toIntLim_toNat false w s h1 h2
  have hrg := toInt_range_iff false w s
  simp only [Bool.cond_false, Bool.false_eq_true, ite_false] at hrg hlim
  unfold toUIntAnnexFFin
  by_cases h0 : lo.toNat = 0
  · rw [ite_eq_left (by rw [beq_zero, h0]; rfl), h0, magRef_zero]
    have hin := (hrg 0 h1).2 (Nat.zero_le _)
    have e0 : (if s then -((0 : Nat) : Int) else ((0 : Nat) : Int)) = 0 := by cases s <;> rfl
    rw [h0, magRef_zero, e0] at hP
    rw [e0] at hin ⊢
    rw [ite_eq_left hin]
    simp only
    rw [hP]
    have hz : (IEEEFloat.Ref.scale 0 1 q).1 % (IEEEFloat.Ref.scale 0 1 q).2 = 0 := by unfold IEEEFloat.Ref.scale; split <;> simp
    simp only [hz, beq_self_eq_true, Bool.not_true]
    rfl
  rw [ite_eq_right (by rw [beq_zero]; simpa using h0)]
  have hspec := toIntMag_spec .towardZero s lo q (Nat.pos_of_ne_zero h0)
  revert hspec
  cases toIntMag .towardZero s lo q with
  | none =>
    intro hspec
    simp only at hspec
    simp only
    rw [ite_eq_right]
    rw [hrg _ h1]
    have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia)
    cases s <;> simp <;> lia
  | some r =>
    obtain ⟨t, inex, up⟩ := r
    intro hspec
    obtain ⟨ht, hinex, -⟩ := hspec
    simp only
    simp only [UInt64.le_iff_toNat_le]
    rw [hlim, ht]
    by_cases hin : magRef .towardZero s lo.toNat q ≤ (if s then 0 else 2 ^ w - 1)
    · rw [ite_eq_left hin, ite_eq_left ((hrg _ h1).2 hin)]
      have hinex' : (!((IEEEFloat.Ref.scale lo.toNat 1 q).1 % (IEEEFloat.Ref.scale lo.toNat 1 q).2 == 0)) = inex := by
        rw [hinex]; rfl
      simp only
      rw [hP, hinex']
      cases s <;> simp at hin ⊢ <;> simp [hin]
    · rw [ite_eq_right hin, ite_eq_right (fun h => hin ((hrg _ h1).1 h))]

theorem toUIntAnnexFOp_none (w : Nat) :
    toUIntAnnexFOp w none = (BitVec.allOnes w, { invalid := true }) := rfl
theorem toUIntAnnexFOp_some (w : Nat) (a : Bits X87.fmt) (d : Bool) :
    toUIntAnnexFOp w (some (a, d)) = C.toUIntAnnexF w a := rfl

/-- `C.toUIntAnnexF` of an infinity or a NaN (stated for every format, where
the kernel need not evaluate the decoding). -/
theorem toUIntAnnexF_of_decode {f : Format} (w : Nat) (b : Bits f) (v : Value f)
    (hv : decode b = v) (hnf : v.isFinite = false) :
    C.toUIntAnnexF w b = (BitVec.allOnes w, { invalid := true }) := by
  unfold C.toUIntAnnexF Spec.toInt?
  rw [hv]
  cases v with
  | finite => simp [Value.isFinite] at hnf
  | inf => rfl
  | nan => rfl

theorem toUIntAnnexFWord_eq (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) (x : T) :
    toUIntAnnexFWord w x = toUIntAnnexFOp w x.toBits.operand := by
  unfold toUIntAnnexFWord
  simp only
  by_cases hu : unsupported x.toBits
  · rw [ite_eq_left ((unsupported_iff x).2 hu), operand_none x.toBits hu, toUIntAnnexFOp_none]
  rw [ite_eq_right (fun h => hu ((unsupported_iff x).1 h)), operand_some x.toBits hu, toUIntAnnexFOp_some]
  by_cases hmx : x.toBits.dropJ.bexp = 32767
  · rw [ite_eq_left (by rw [beU_beq, hmx]; rfl), opBits_max x.toBits hmx]
    have hv := decode_dropJ x.toBits
    rw [ite_eq_left hmx] at hv
    rw [toUIntAnnexF_of_decode w _ _ hv (by split <;> rfl)]
  rw [ite_eq_right (by rw [beU_beq]; simpa using hmx)]
  have hdec := decode_opBits_finite x.toBits hu hmx
  have hsig := sig_opBits x hu hmx
  have hq := qexp_opBits x.toBits hu hmx
  rw [hdec] at hsig hq
  rw [beU_toNat, sgnU_eq]
  exact toUIntAnnexFFin_eq w h1 h2 (opBits x.toBits) _ _ _ _ _ hdec hsig hq

def toUInt32AnnexFFast (x : T) : UInt32 × Flags :=
  let r := toUIntAnnexFWord 32 x; (UInt32.ofBitVec r.1, r.2)
def toUInt64AnnexFFast (x : T) : UInt64 × Flags :=
  let r := toUIntAnnexFWord 64 x; (UInt64.ofBitVec r.1, r.2)

@[csimp] theorem toUInt32AnnexF_eq_fast : @toUInt32AnnexF = @toUInt32AnnexFFast := by
  funext x; unfold toUInt32AnnexF toUInt32AnnexFFast
  rw [toUIntAnnexFWord_eq 32 (by decide) (by decide) x]
@[csimp] theorem toUInt64AnnexF_eq_fast : @toUInt64AnnexF = @toUInt64AnnexFFast := by
  funext x; unfold toUInt64AnnexF toUInt64AnnexFFast
  rw [toUIntAnnexFWord_eq 64 (by decide) (by decide) x]

/-- `C.fmin` with the comparison on the encodings' keys. -/
@[inline] def fminKey (a b : Bits X87.fmt) : Bits X87.fmt :=
  if a.isNaN && b.isNaN then Bits.quiet a
  else if a.isNaN then b
  else if b.isNaN then a
  else if a.isZero && b.isZero then a ||| b
  else if IEEEFloat.Fast.cmpKeyB a b == .gt then b else a

/-- `C.fmax` with the comparison on the encodings' keys. -/
@[inline] def fmaxKey (a b : Bits X87.fmt) : Bits X87.fmt :=
  if a.isNaN && b.isNaN then Bits.quiet a
  else if a.isNaN then b
  else if b.isNaN then a
  else if a.isZero && b.isZero then a &&& b
  else if IEEEFloat.Fast.cmpKeyB a b == .lt then b else a

theorem fminKey_eq : fminKey = IEEEFloat.C.fmin := by
  funext a b
  unfold fminKey IEEEFloat.C.fmin
  rw [IEEEFloat.Fast.cmpKeyB_eq (by decide), IEEEFloat.Ref.cmp_eq_spec]

theorem fmaxKey_eq : fmaxKey = IEEEFloat.C.fmax := by
  funext a b
  unfold fmaxKey IEEEFloat.C.fmax
  rw [IEEEFloat.Fast.cmpKeyB_eq (by decide), IEEEFloat.Ref.cmp_eq_spec]

/-- `fmin` with the key comparison, for operands that are not two normals. -/
def fminKeyed (x y : T) : T := .ofBits (liftBin fminKey x.toBits.operand y.toBits.operand)
/-- `fmax` with the key comparison, for operands that are not two normals. -/
def fmaxKeyed (x y : T) : T := .ofBits (liftBin fmaxKey x.toBits.operand y.toBits.operand)

theorem fmin_eq_keyed (x y : T) : fmin x y = fminKeyed x y := by
  unfold fmin fminKeyed
  rw [fminKey_eq]; rfl

theorem fmax_eq_keyed (x y : T) : fmax x y = fmaxKeyed x y := by
  unfold fmax fmaxKeyed
  rw [fmaxKey_eq]; rfl

/-- A register `normW` reads as normal is canonical. -/
private theorem normW_isCanonical (x : T) {s : Bool} {e : Nat} {m : UInt64}
    (h : normW x = some (s, e, m)) : x.toBits.isCanonical = true := by
  unfold normW at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨h0, -⟩, hj⟩ := hc
    have hb := beU_toNat x
    have h0' : x.toBits.dropJ.bexp ≠ 0 := by
      intro h'; apply h0; apply UInt16.toNat_inj.1; rw [hb, h']; rfl
    rw [XBits.isCanonical_iff_jbit, ← jU_eq, hj]
    unfold XBits.bexp
    simp [h0']
  · simp at h

/-- `fminl` on two normal registers: the comparison of their fields, the
result one of the two words.  Any other pair takes `fminKeyed`. -/
def fminFast (x y : T) : T :=
  match normW x, normW y with
  | some (s1, e1, m1), some (s2, e2, m2) => if X87.Fast.cmpW s1 e1 m1 s2 e2 m2 == .gt then y else x
  | _, _ => fminKeyed x y

/-- `fmaxl` on two normal registers, as `fminFast`. -/
def fmaxFast (x y : T) : T :=
  match normW x, normW y with
  | some (s1, e1, m1), some (s2, e2, m2) => if X87.Fast.cmpW s1 e1 m1 s2 e2 m2 == .lt then y else x
  | _, _ => fmaxKeyed x y

@[csimp] theorem fmin_eq_fminFast : @fmin = @fminFast := by
  funext x y
  rw [fmin_eq_keyed]
  unfold fminFast
  split
  · rename_i s1 e1 m1 s2 e2 m2 hx hy
    obtain ⟨rx, nx⟩ := normW_spec x hx
    obtain ⟨ry, ny⟩ := normW_spec y hy
    show Ext.ofBits (liftBin fminKey (reg x.toBits) (reg y.toBits)) = _
    rw [rx, ry]
    simp only [liftBin]
    rw [fminKey_eq]
    unfold IEEEFloat.C.fmin
    simp only [nx.isNaN, ny.isNaN, Bits.isZero, nx.isZero, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ite_false]
    rw [X87.Fast.cmp_norm nx ny]
    split
    · exact (congrArg Ext.ofBits (XBits.ofCanon_dropJ_of_isCanonical (normW_isCanonical y hy))).trans
        (Ext.ofBits_toBits y)
    · exact (congrArg Ext.ofBits (XBits.ofCanon_dropJ_of_isCanonical (normW_isCanonical x hx))).trans
        (Ext.ofBits_toBits x)
  · rfl

@[csimp] theorem fmax_eq_fmaxFast : @fmax = @fmaxFast := by
  funext x y
  rw [fmax_eq_keyed]
  unfold fmaxFast
  split
  · rename_i s1 e1 m1 s2 e2 m2 hx hy
    obtain ⟨rx, nx⟩ := normW_spec x hx
    obtain ⟨ry, ny⟩ := normW_spec y hy
    show Ext.ofBits (liftBin fmaxKey (reg x.toBits) (reg y.toBits)) = _
    rw [rx, ry]
    simp only [liftBin]
    rw [fmaxKey_eq]
    unfold IEEEFloat.C.fmax
    simp only [nx.isNaN, ny.isNaN, Bits.isZero, nx.isZero, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ite_false]
    rw [X87.Fast.cmp_norm nx ny]
    split
    · exact (congrArg Ext.ofBits (XBits.ofCanon_dropJ_of_isCanonical (normW_isCanonical y hy))).trans
        (Ext.ofBits_toBits y)
    · exact (congrArg Ext.ofBits (XBits.ofCanon_dropJ_of_isCanonical (normW_isCanonical x hx))).trans
        (Ext.ofBits_toBits x)
  · rfl

end

end LongDouble
end C
end X86Float
