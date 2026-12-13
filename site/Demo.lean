/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import VersoManual
import X86Float
import AArch64Float

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0
set_option linter.verso.markup.emph false

#doc (Manual) "Floating point, bit for bit, on x86 and Arm" =>
%%%
authors := ["Kim Morrison"]
shortTitle := "lean-hardware-float"
%%%

Floating point has a reputation for being fuzzy. It isn't: given the inputs,
the control register and the flags it starts with, an x86 or Arm instruction
that completes produces exactly one bit pattern and one set of sticky flags. But IEEE 754 leaves
a few things to the implementation, and x86 and Arm make different choices,
so the same C program can produce different bits on the two.

[lean-hardware-float](https://github.com/kim-em/lean-hardware-float) is a bit-exact
Lean 4 specification of IEEE 754 binary floating point as two real
architectures implement it: x86-64 scalar SSE/SSE2/FMA3 (with MXCSR) and
AArch64 A64 scalar FP (with FPCR/FPSR). It covers result bits, NaN payloads,
zero signs and every sticky flag. It's Lean core and `Std` only, with no
`sorry`, axioms, `extern`, `implemented_by` or `native_decide`.

Everything in the Lean blocks below is elaborated when this page is built,
and the outputs shown under them are what Lean actually printed: the build
fails if they differ from the text here, and a `#guard` behind each block
pins the results again. So if the library's behaviour changes, this page
stops building.

# How it fits together
%%%
tag := "layers"
%%%

The arithmetic is defined once, over `Rat`, generically in an architecture
`Policy`, and each architecture is a policy instance (a few operations, such
as min and max, are written per architecture). Each architecture comes
with a reference implementation in integer arithmetic, proved equal to the
specification. The compiled API runs faster code through proved `@[csimp]`
lemmas, so `#eval` and compiled programs are quick while proofs see the
specification. On top sit a C11 Annex F view and the facts that consumers
(verified assembly, verified C) need.

```
                        IEEEFloat  (architecture-neutral core)
         formats, encodings, rounding over Rat (tininess before or after),
         generic operations over a Policy, literals and printing, theory,
         the target-independent C contract (IEEEFloat.C.*Permitted)
                 /                                     \
        X86Float  (x86Policy)                   AArch64Float  (aarch64Policy env)
   SSE/FMA3, MXCSR, Ref, Fast + @[csimp]    A64 FP, FPCR/FPSR, traps, Ref + @[csimp]
                 |                                      |
        X86Float.C  (Annex F view)              AArch64Float.C  (Annex F view)
     permitted-result theorems                 permitted-result theorems
                 |                                      |
        X86Float.Consumer                       AArch64Float.Consumer
   instruction sequences = C operations      scvtf/fcvtzs/fminnm = C operations
```

Values are raw bit patterns: `BitVec 64` for a double and `BitVec 32` for a
float. Flags are IEEE 754's five (invalid, divide-by-zero, overflow,
underflow, and inexact, which x86 calls `precision`) plus each
architecture's sixth, `denormal`: x86 `DE` or A64 `IDC`, which are raised by
different rules. On A64 the five are `IOC DZC OFC UFC IXC`; the A64 model
fixes `FPCR.AH = FIZ = NEP = 0`, and describes a trapping instruction by
the set of outcomes it may have.

# Same bits in, different bits out
%%%
tag := "differences"
%%%

Here are four places where x86 and A64 disagree, run through both
specifications.

*Zero divided by zero.* Both raise invalid and return the default NaN, but
the default NaN is negative on x86 and positive on A64.

```lean (name := out1)
#eval X86Float.F64.divWith .nearestEven 0#64 0#64
#eval AArch64Float.F64.divWith AArch64Float.Env.default 0#64 0#64
```
```leanOutput out1
(0xfff8000000000000#64,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out1
(0x7ff8000000000000#64,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard X86Float.F64.div 0#64 0#64 == 0xFFF8000000000000#64
#guard AArch64Float.F64.div 0#64 0#64 == 0x7FF8000000000000#64
#guard X86Float.F64.divWith .nearestEven 0#64 0#64 ==
  (0xFFF8000000000000#64, { invalid := true })
#guard AArch64Float.F64.divWith AArch64Float.Env.default 0#64 0#64 ==
  (0x7FF8000000000000#64, { invalid := true })
```

*Casting a NaN to `int`.* Under Annex F, x86 `cvttsd2si` gives the "integer
indefinite" `INT_MIN`, while A64 `fcvtzs` saturates a NaN to 0. Both raise
invalid.

```lean (name := out2)
#eval X86Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64
#eval AArch64Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64
```
```leanOutput out2
(0x80000000#32,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out2
(0x00000000#32,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard X86Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64 ==
  (0x80000000#32, { invalid := true })
#guard AArch64Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64 ==
  (0#32, { invalid := true })
```

*`fma(0, ∞, qNaN)`.* x86 follows the Intel SDM (Vol. 1 Table 14-17, and AMD
Zen 4 agrees): the result is the quiet NaN addend with its payload kept, and
no invalid. A64 raises invalid, so the result is its default NaN and the
payload is lost. That's why the addend here is `0x7FF8000000000001`: with
`0x7FF8000000000000`, which is the A64 default NaN, the result bits would
coincide and only the flags would differ. (Argument order: x86 `fma x y z`
is `x*y + z`; A64 `madd n m a` is `a + n*m`.)

```lean (name := out3)
#eval X86Float.F64.fmaWith .nearestEven
  0#64 0x7FF0000000000000#64 0x7FF8000000000001#64
#eval AArch64Float.F64.maddWith AArch64Float.Env.default
  0#64 0x7FF0000000000000#64 0x7FF8000000000001#64
```
```leanOutput out3
(0x7ff8000000000001#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out3
(0x7ff8000000000000#64,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard X86Float.F64.fmaWith .nearestEven
  0#64 0x7FF0000000000000#64 0x7FF8000000000001#64 ==
    (0x7FF8000000000001#64, {})
#guard AArch64Float.F64.maddWith AArch64Float.Env.default
  0#64 0x7FF0000000000000#64 0x7FF8000000000001#64 ==
    (0x7FF8000000000000#64, { invalid := true })
```

*Tininess, before or after rounding.* Convert the double 2⁻¹²⁶ − 2⁻¹⁵²
(`0x380FFFFFF8000000`) to single precision. It rounds up to the smallest
normal, 2⁻¹²⁶ (`0x00800000`). x86 detects tininess _after_ rounding, so the
result isn't tiny and only inexact is raised. A64 detects tininess _before_
rounding, so it raises underflow as well. (This is the hardware check quoted
in `docs/SPEC.md`
§2 and §18.)

```lean (name := out4)
#eval X86Float.F64.toF32With .nearestEven 0x380FFFFFF8000000#64
#eval AArch64Float.F64.toF32With AArch64Float.Env.default 0x380FFFFFF8000000#64
```
```leanOutput out4
(0x00800000#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
```
```leanOutput out4
(0x00800000#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := true, precision := true })
```
```lean -show
#guard X86Float.F64.toF32With .nearestEven 0x380FFFFFF8000000#64 ==
  (0x00800000#32, { precision := true })
#guard AArch64Float.F64.toF32With AArch64Float.Env.default 0x380FFFFFF8000000#64 ==
  (0x00800000#32, { underflow := true, precision := true })
```

*bfloat16 on Arm.* `bfcvt` converts a single to bfloat16. It uses the
FPCR's rounding mode, `FZ` and `DN`. It ignores `FZ16` and `AHP`, which
control half precision only. The single subnormal 2⁻¹³³ (`0x00010000`)
converts exactly to the bfloat16 subnormal `0x0001`. With `FZ16` and `AHP`
set the result is the same. With `FZ` set the input is flushed to zero and
input denormal is raised. `AArch64Float/Theory/BFCvt.lean` proves these
facts for all inputs (`docs/SPEC.md` §20).

```lean (name := out5)
#eval AArch64Float.F32.toBF16With { fz16 := true, ahp := true } 0x00010000#32
#eval AArch64Float.F32.toBF16With { fz := true } 0x00010000#32
```
```leanOutput out5
(0x0001#16,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out5
(0x0000#16,
 { invalid := false, denormal := true, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard AArch64Float.F32.toBF16With { fz16 := true, ahp := true } 0x00010000#32 == (0x0001#16, {})
#guard AArch64Float.F32.toBF16With { fz := true } 0x00010000#32 == (0x0000#16, { denormal := true })
```

# Theorems
%%%
tag := "theorems"
%%%

The API is _defined_ as the specification, so the kernel can just evaluate
it. Here's `0.1 + 0.2 = 0.30000000000000004`, proved on both architectures:

```lean
example : X86Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 =
    0x3FD3333333333334#64 := by
  decide +kernel

example : AArch64Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 =
    X86Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 := by
  decide +kernel
```

The headline theorems apply directly too. C's `a + b` on either architecture
is a result that C11 Annex F permits, for all inputs:

```lean
example (a b : BitVec 64) :
    X86Float.C.Double.BinPermitted .add a b (X86Float.F64.add a b) :=
  (X86Float.C.Double.x86_permitted a b a).1

example (a b : BitVec 64) :
    AArch64Float.C.Double.BinPermitted .add a b (AArch64Float.C.Double.add a b) :=
  (AArch64Float.C.Double.a64_permitted a b a).1
```

Here are the statements of a few more. The integer reference implementations
are the specifications, and the compiled API runs other code, by proved
`@[csimp]` lemmas (on A64, for now, the reference implementation itself):

```lean (name := out5)
#check @X86Float.Ref.add_eq_spec
#check @AArch64Float.Ref.fadd_fn
#check @X86Float.F64.add_eq_fast
#check @AArch64Float.F64.add_eq_ref
```
```leanOutput out5
X86Float.Ref.add_eq_spec : X86Float.Ref.add = X86Float.Spec.add
```
```leanOutput out5
AArch64Float.Ref.fadd_fn : AArch64Float.Ref.fadd = AArch64Float.Spec.fadd
```
```leanOutput out5
X86Float.F64.add_eq_fast : X86Float.F64.add = X86Float.Fast.F64.add
```
```leanOutput out5
AArch64Float.F64.add_eq_ref : AArch64Float.F64.add = AArch64Float.RefAPI.F64.add
```

Two policies that differ only in their NaN rules, both lawful, agree at
any well-formed format on non-NaN operands whose result isn't a NaN:

```lean (name := out6)
#check @IEEEFloat.Spec.add_indep
```
```leanOutput out6
@IEEEFloat.Spec.add_indep : ∀ {f : IEEEFloat.Format} {rm : IEEEFloat.RoundingMode} {P Q : IEEEFloat.Policy},
  P.EqExceptNaN Q →
    P.nan.Lawful →
      Q.nan.Lawful →
        f.WF →
          ∀ (a b : IEEEFloat.Bits f),
            a.isNaN = false →
              b.isNaN = false →
                (IEEEFloat.Spec.add P f rm a b).fst.isNaN = false →
                  IEEEFloat.Spec.add Q f rm a b = IEEEFloat.Spec.add P f rm a b
```

And the consumer facts: `cvttsd2si` and `fcvtzs` are C's `(int)` cast
wherever that cast is defined (`fcvtzs` without raising invalid):

```lean (name := out7)
#check @X86Float.F64.cvtt32_of_toInt32?
#check @AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32?
```
```leanOutput out7
@X86Float.F64.cvtt32_of_toInt32? : ∀ {a : BitVec 64} {n : Int32},
  X86Float.F64.toInt32? a = some n → X86Float.F64.cvtt32 a = n.toBitVec
```
```leanOutput out7
@AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32? : ∀ {a : AArch64Float.C.Double.T} {i : Int32},
  AArch64Float.C.Double.toInt32? a = some i →
    (AArch64Float.C.Double.toInt32AnnexF a).fst = i.toBitVec ∧
      (AArch64Float.C.Double.toInt32AnnexF a).snd.invalid = false
```

Some others, whose statements are too long to be worth printing here:

- `X86Float.add_x86_indep` and `AArch64Float.fadd_indep`, the x86 and A64
  instances of `IEEEFloat.Spec.add_indep`.
- `X86Float.C.Double.x86_permitted` and `annexF_permitted`: the core C
  contract permits the x86 results of `+ - * /`, `sqrt`, `fma`, `-x`,
  `fabs` and the double-to-float conversion (`x86_permitted`), and of
  `copysign` and the four Annex F conversions to integers
  (`annexF_permitted`).
- `AArch64Float.C.Double.a64_permitted` and `annexF_permitted`: the same
  groups for A64, plus `fmin`/`fmax`.
- `AArch64Float.Consumer.Double.zero_div_zero`: the A64 `0.0/0.0` from
  above, as a theorem.

```lean -show
example := @X86Float.add_x86_indep
example := @AArch64Float.fadd_indep
example := @X86Float.C.Double.annexF_permitted
example := @AArch64Float.C.Double.annexF_permitted
example := @AArch64Float.Consumer.Double.zero_div_zero
```

# Literals and printing
%%%
tag := "literals"
%%%

The library parses C floating constants (decimal and hex, with the `f`
suffix for `float`), rounding exactly and reporting the IEEE flags of the
conversion, and prints shortest round-tripping decimal and exact hex.

```lean (name := out8)
#eval X86Float.F64.ofCLiteral? "0.1"
#eval X86Float.F64.ofCLiteral? "0x1.999999999999ap-4"
#eval X86Float.F32.ofCLiteral? "0.1f"
#eval X86Float.F64.ofCLiteral? "1e400"
#eval X86Float.Literal.toShortestDecimal X86Float.Format.binary64 0x3FD3333333333334#64
#eval X86Float.Literal.toHexString X86Float.Format.binary64 0x3FD3333333333334#64
```
```leanOutput out8
Except.ok (0x3fb999999999999a#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
```
```leanOutput out8
Except.ok (0x3fb999999999999a#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out8
Except.ok (0x3dcccccd#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
```
```leanOutput out8
Except.ok (0x7ff0000000000000#64,
 { invalid := false, denormal := false, divByZero := false, overflow := true, underflow := false, precision := true })
```
```leanOutput out8
"3.0000000000000004e-1"
```
```leanOutput out8
"0x1.3333333333334p-2"
```
```lean -show
#guard (X86Float.F64.ofCLiteral? "0.1").toOption ==
  some (0x3FB999999999999A#64, { precision := true })
#guard (X86Float.F64.ofCLiteral? "0x1.999999999999ap-4").toOption ==
  some (0x3FB999999999999A#64, {})
#guard (X86Float.F32.ofCLiteral? "0.1f").toOption ==
  some (0x3DCCCCCD#32, { precision := true })
#guard (X86Float.F64.ofCLiteral? "1e400").toOption ==
  some (0x7FF0000000000000#64, { overflow := true, precision := true })
#guard X86Float.Literal.toShortestDecimal X86Float.Format.binary64
  0x3FD3333333333334#64 == "3.0000000000000004e-1"
#guard X86Float.Literal.toHexString X86Float.Format.binary64
  0x3FD3333333333334#64 == "0x1.3333333333334p-2"
```

`"0.1"` is inexact, but its exact hex spelling isn't, and `1e400` overflows
to +∞.

The parser is proved, and it's also fast. The per-call worst cases recorded
on an AMD EPYC 9R14 in
`tests/lit-bench-baseline.txt`
(end to end, from the string, against a limit of 1 ms) are about 110 µs for
a 1000-digit decimal next to a rounding midpoint and about 165 µs for
shortest printing.

# Fast, and still the specification
%%%
tag := "fast"
%%%

Because of the `@[csimp]` lemmas, compiled code almost never runs the `Rat`
specification (the exceptions are A64 `fcvt` with `AHP = 1` and the x86
unsigned Annex F conversions). `lake test` measures the compiled API from a downstream
`module` against the reference implementation: on an AMD EPYC 9R14, x86
`F64.add` runs at about 2.5 million calls per second, about 20 times the
integer reference, which is itself proved equal to the specification. The
AArch64 API currently compiles to the reference implementation; a fast A64
implementation is in progress.

# Testing against the real thing
%%%
tag := "testing"
%%%

A proof that the implementation matches the specification is only as good
as the specification, so the specification is tested against hardware and
against several independent oracles. `tests/ORACLES.md`
says exactly which parts of an outcome each oracle compares.

- *x86 hardware* (AMD EPYC, `tests/hw`): one real instruction per command,
  with MXCSR explicit, comparing result bits, NaN payloads, all six flags,
  and faults with unmasked exceptions. It covers the 34 instructions of the
  harness's table (`add sub mul div min max sqrt` at ss/sd,
  `ucomis*`/`comis*`, `cvtss2sd`/`cvtsd2ss`, `cvtsi2ss`/`cvtsi2sd`, the
  truncating `cvttss2si`/`cvttsd2si`, and the six `vfmadd` forms, skipped on a CPU without FMA3). CI runs
  the fast model on 2.5·10⁶ random inputs per supported op in each of the four
  rounding-control settings (10⁷ per op), `Ref` on 2·10⁵ and `Spec` on
  2·10⁴, plus a fixed corpus and constructed rounding-boundary cases.
  Nightly runs `Ref` on 10⁷, the fast model on 2.5·10⁷ and `Spec` on 10⁶,
  and sweeps all 2³² inputs of `sqrtss`, `cvtss2sd`, `cvttss2si` (32 and
  64 bit) and `cvtsi2ss`.
- *AArch64 hardware* (`tests/hw/a64`, an AWS Graviton4): every A64 scalar
  op in scope at H/S/D, with 10⁷ random inputs per op in FPCR = 0 and no
  mismatches. CI also runs 2·10⁵ per op in each directed rounding mode and
  2·10⁴ per op in each of the 13 non-trap FPCR settings; nightly runs
  6·10⁷ per op. On top of that come 89 known answers derived by hand from
  the Arm ARM.
- *Berkeley TestFloat*: `add sub mul div sqrt mulAdd`, conversions and
  comparisons at binary16/32/64. For x86: tininess after rounding, with
  conversions to integer toward zero, comparisons once, and the rest in
  all six rounding modes, including round-to-odd. For A64: tininess before
  rounding, arithmetic in the four FPCR rounding modes, and conversions to
  integer in each instruction's own rounding.
- *Reference libraries*: softfloat-lean-code and FloatLib, in x86 and A64
  forms.
- *A64 `bfcvt`* (Graviton4): all 2³² binary32 inputs in each of the four
  rounding modes, and the zeros, subnormals, infinities and NaNs under
  `FZ`, `DN`, `FZ16` and `AHP`, with no mismatches against an independent
  oracle transcribed from the Arm ARM. The same oracle checks every input
  in software each night.
- *binary16 and bfloat16*: sweeps of all 2³² operand pairs of
  `add sub mul div` and every binary32 source of the narrowing, in both
  formats and all six modes, against the `tests/half` oracle, one slice a
  night (full coverage every eight nights).
- *glibc*: `strtod`/`strtof` for literal parsing in four rounding modes,
  `printf` for shortest decimal printing, and reading hex output back with
  `strtod`/`strtof`.
- *`lake test`* (no external tools): exhaustive tiny formats against a
  brute-force oracle under both policies, the compiled API against `Ref` in
  all six modes, the bit examples of `docs/SPEC.md`, and the C view against
  the C contract, and `bfcvt` against its oracle: 22490099 checks in all.

And the harnesses aren't vacuous: fault injection breaks the models on
purpose (an ulp off, a wrong NaN payload, a flipped flag, a flipped zero sign,
swapped operands) and checks that the harnesses report failures, for the
combinations listed in `tests/fault-matrix*.txt`.

# Axioms
%%%
tag := "axioms"
%%%

Finally, what do these theorems rest on?

```lean (name := out9)
#print axioms X86Float.Ref.add_eq_spec
#print axioms AArch64Float.Ref.fadd_fn
#print axioms X86Float.F64.add_eq_fast
#print axioms AArch64Float.F64.add_eq_ref
#print axioms X86Float.C.Double.x86_permitted
#print axioms AArch64Float.C.Double.a64_permitted
#print axioms AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32?
```
```leanOutput out9
'X86Float.Ref.add_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'AArch64Float.Ref.fadd_fn' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'X86Float.F64.add_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'AArch64Float.F64.add_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'X86Float.C.Double.x86_permitted' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'AArch64Float.C.Double.a64_permitted' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32?' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only Lean's three standard axioms: no `sorryAx`, and nothing specific to
the project. (On this toolchain a `native_decide` proof would show up here
as a fresh axiom, which the audit rejects.) The audit script,
`scripts/audit.sh`, checks this for every declaration of the three
libraries, scans the sources for
`sorry`, `axiom`, `extern`, `implemented_by`, `native_decide` and host
floats, and checks the compiled call graphs.

The repository's `README.md` explains how to use the library, and
`STATUS.md` says what's done.
