/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Policy

@[expose] public section

/-!
# The binary128 policy (`long double` on AArch64)

No A64 instruction operates on binary128: on AArch64 Linux, compiled
`long double` code calls the runtime's soft-float routines (`__addtf3`,
`__subtf3`, `__multf3`, `__divtf3`, the comparisons, the conversions) and
libm's `sqrtl` and `fmal`.  The Arm ARM fixes none of their NaN, tininess
or flag rules, so this policy is written from observation (PLAN.md,
*binary128*): the calibration runs of `tests/f128` (`f128-oracle`) on a
Graviton4 (Neoverse V2, Amazon Linux 2023, glibc 2.34, the soft-float
routines of GCC 11 and of GCC 14, which agree on every vector), with the
flags cleared before every call and read after it, in the four FPCR
rounding modes.  The runs are kept as tests (`lake -d tests test` block `f128-obs`,
and `f128diff` against the oracle).  Each rule, with what showed it:

* **NaN selection, one and two operands:** the A64 rule
  (`FPProcessNaNs`): the first signalling NaN in operand order, then the
  first quiet NaN, quieted with its sign and payload kept; invalid iff some
  operand is signalling (`nan2` vectors of `add sub mul div`, `nan1` of
  `sqrtl`).
* **NaN selection, `fmal(x, y, z)`:** a signalling NaN in the order `z`,
  `x`, `y` (as A64 `Va, Vn, Vm`), but a quiet NaN in the order `x`, `y`,
  `z`, unlike A64 (`fmal(qNaN₁, qNaN₂, qNaN₃)` is `qNaN₁`; all 342 `nan3`
  vectors) (`selectNaN3`).
* **The default NaN** of an invalid operation without NaN operands is
  `0x7FFF_FFFF_…_FFFF`, sign 0 with every fraction bit set
  (`softDefaultNaN`), for `+ - * /` and `fmal` (`∞ - ∞`, `0 × ∞`, `0/0`,
  `∞/∞`, `fmal(0, ∞, 1)`), but the A64 default NaN `0x7FFF_8000_…_0000`
  for `sqrtl` (`sqrtl(-1)`, `sqrtl(-∞)`): the square root has its own
  policy, `f128SqrtPolicy`.
* **`0 × ∞ + qNaN`** in `fmal` is the default NaN with invalid
  (`fmaZeroInfQNaN`), as on A64.
* **Tininess before rounding**: a product `2^-16382 · (1 - 2^-224)`, which
  rounds to `2^-16382` in nearest-even, raises underflow (`__multf3`,
  `fmal`), and so does the conversion to binary64 of
  `2^-1022 · (1 - 2^-113)` (`__trunctfdf2`, also to binary32 and
  binary16).  An exact tiny result raises nothing (`exactTinyUnderflow`
  false).  No denormal-operand flag (`FPSR.IDC` is never raised).
* **No flushing, no default-NaN mode:** with `FPCR.FZ` and `FPCR.DN` set,
  all 237 such vectors (NaN operands, subnormal operands and results,
  invalid operations, NaN conversions) give the same results and flags.
* **Conversions of NaNs** between binary128 and binary16/32/64: A64's
  `FPConvertNaN` (`convertNaN false`): the sign kept, the fraction shifted
  (widening appends zeros, narrowing drops the low bits), the quiet bit
  set, invalid iff signalling.
* **Float to integer** (C's truncating conversions `(int32_t) x` …
  `(unsigned __int128) x`, `__fixtfsi` and the rest): the truncated value
  when in range, with inexact when it differs from the operand; otherwise
  invalid alone, and the bound on the operand's side, *NaNs included*: a
  NaN with sign 0 gives the maximum, with sign 1 the minimum
  (`saturateSign`; A64 `FPToFixed` gives 0 for a NaN).
* **Comparisons:** `==`, `!=` and the C99 quiet macros raise invalid only
  for a signalling NaN; `<`, `<=`, `>`, `>=` for any NaN (IEEE 754-2019
  §5.11).

The x86-64 `__float128` routines differ: they choose a NaN by significand
and detect tininess after rounding (`tests/ORACLES.md`), which is why they
are an oracle for non-NaN result bits only.
-/

namespace AArch64Float

open IEEEFloat

namespace F128

variable {f : Format}

/-- The default NaN of the soft-float routines: sign 0, exponent all ones,
every fraction bit set (`0x7FFF_FFFF_…_FFFF` at binary128). -/
def softDefaultNaN (f : Format) : Bits f := encode (Value.nan false (2 ^ f.fracBits - 1))

/-- NaN selection of `fmal(x, y, z)` (`x * y + z`): the first signalling NaN
of `z, x, y`, quieted, with invalid; else the first quiet NaN of `x, y, z`. -/
def selectNaN3 (x y z : Bits f) : Option (Bits f × Flags) :=
  match [z, x, y].find? Bits.isSNaN with
  | some n => some (processNaN false n, { invalid := true })
  | none =>
    match [x, y, z].find? Bits.isNaN with
    | some n => some (processNaN false n, {})
    | none => none

/-- The NaN rules of the binary128 routines, with default NaN `dflt`. -/
def nanRulesWith (dflt : (f : Format) → Bits f) : NaNRules where
  nan1 a := selectNaN false [a]
  nan2 a b := selectNaN false [a, b]
  nan3 x y z := selectNaN3 x y z
  defaultNaN := dflt
  convert := convertNaN false

/-- The NaN rules of the arithmetic routines and `fmal`. -/
def nanRules : NaNRules := nanRulesWith softDefaultNaN

/-- Float to a `w`-bit integer of a NaN, an infinity or an out-of-range
input: the bound on the operand's side (a NaN by its sign bit), with
invalid. -/
def saturateSign (signed : Bool) (w : Nat) (a : Bits f) : BitVec w × Flags :=
  let r : BitVec w :=
    if a.sign then (bif signed then BitVec.ofInt w (-(2 ^ (w - 1) : Int)) else 0)
    else (bif signed then BitVec.ofNat w (2 ^ (w - 1) - 1) else BitVec.allOnes w)
  (r, { invalid := true })

/-- **The binary128 policy** of the soft-float routines and `fmal`. -/
def f128Policy : Policy where
  nan := nanRules
  fmaZeroInfQNaN := true
  tininess := .beforeRounding
  denormalOperand := false
  flushInput := fun _ => none
  flushOutput := fun _ => none
  exactTinyUnderflow := false
  convertHook := fun _ _ _ _ => none
  intInvalid := saturateSign

/-- The policy of `sqrtl`: `f128Policy` with the A64 default NaN. -/
def f128SqrtPolicy : Policy := { f128Policy with nan := nanRulesWith AArch64Float.defaultNaN }

end F128

end AArch64Float
