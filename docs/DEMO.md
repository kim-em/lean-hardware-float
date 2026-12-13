# Demo walkthrough

A 10–15 minute tour: seven steps, each with commands to copy and paste and
the output to expect. The Lean steps (2, 3, 4 and 7) are all in one file,
[`tests/lean/X86FloatTest/Demo.lean`](../tests/lean/X86FloatTest/Demo.lean).
Open it in the editor, or run it from the shell:

```bash
lake build                                       # once; the libraries
lake env lean tests/lean/X86FloatTest/Demo.lean  # under a second once built
```

`lake test` also builds this file (it is imported by `X86FloatTest.Main`), so
every `#guard` in it is checked in CI.

Before the demo: run `lake test` (about 4 minutes). It builds everything
the demo uses, including this file, and runs the unit and exhaustive tests (not TestFloat, the reference
libraries or hardware, which have their own scripts), so nothing
has to compile live. Only for the live hardware run of step 6, and only on
x86-64 Linux (the driver is x86 assembly and reads the Linux signal context),
also run `make -C tests/hw` and `lake build hwdiff`. The outputs below are
from an AMD EPYC 9R14.

## 1. The pitch (1 minute)

lean-x86-float is a bit-exact Lean 4 specification of IEEE 754 binary
floating point as two real architectures implement it: x86-64 scalar
SSE/SSE2/FMA3 (with MXCSR) and AArch64 A64 scalar FP (with FPCR/FPSR). It
covers result bits, NaN payloads, zero signs and every sticky flag. The
operations are defined once, over `Rat`, generically in an architecture
`Policy`, and each architecture is a policy instance. Each comes with a
reference implementation in integer arithmetic, proved equal to the
specification, and the compiled API runs fast code through proved
`@[csimp]` lemmas, so `#eval` and compiled programs are quick while proofs
see the specification. On top sit a C11 Annex F view and the facts that
verified-assembly and verified-C consumers need. The whole thing is
differential-tested against real hardware (AMD EPYC 9R14 for x86, AWS
Graviton4 for AArch64), Berkeley TestFloat and two reference libraries.
Lean core and `Std` only; no `sorry`, axioms, `extern`, `implemented_by` or
`native_decide`.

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

## 2. One computation, two architectures (3 minutes)

`tests/lean/X86FloatTest/Demo.lean`, lines 24–59. Values are raw bit
patterns (`BitVec 64` for double, `BitVec 32` for float); flags are IEEE 754's
five (invalid, divide-by-zero, overflow, underflow, inexact = `precision`)
plus the architecture's sixth, `denormal`: x86 `DE` or A64 `IDC`, which
are raised by different rules (on A64 the five are `IOC DZC OFC UFC IXC`).

**0.0 / 0.0.** The default NaN is negative on x86 and positive on A64.

```lean
#eval X86Float.F64.div 0#64 0#64
#eval AArch64Float.F64.div 0#64 0#64
```
```
0xfff8000000000000#64
0x7ff8000000000000#64
```

**(int)NaN under Annex F.** x86 `cvttsd2si` gives the integer indefinite
`INT_MIN`; A64 `fcvtzs` saturates a NaN to 0. Both raise invalid.

```lean
#eval X86Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64
#eval AArch64Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64
```
```
(0x80000000#32,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
(0x00000000#32,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```

**fma(0, ∞, qNaN).** x86 follows the Intel SDM (Vol. 1 Table 14-17;
AMD Zen 4 agrees): the result is the quiet NaN addend, payload kept, and no
invalid. A64 raises invalid, so the result is its default NaN and the
payload is lost. (With the addend `0x7ff8000000000000`, which is the A64
default NaN, the result bits coincide and only the flags differ.) x86
`fma x y z` is `x*y + z`; A64 `madd n m a` is `a + n*m`.

```lean
#eval X86Float.F64.fmaWith .nearestEven 0#64 0x7FF0000000000000#64 0x7FF8000000000001#64
#eval AArch64Float.F64.maddWith AArch64Float.Env.default
  0#64 0x7FF0000000000000#64 0x7FF8000000000001#64
```
```
(0x7ff8000000000001#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
(0x7ff8000000000000#64,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```

**Tininess before or after rounding.** Convert the double 2⁻¹²⁶ − 2⁻¹⁵²
(`0x380FFFFFF8000000`) to single. It rounds up to the minimum normal 2⁻¹²⁶
(`0x00800000`). x86 detects tininess *after* rounding, so it is not tiny:
precision only. A64 detects it *before* rounding: underflow and inexact.
(This is the hardware check quoted in `docs/SPEC.md` §2 and §18.)

```lean
#eval X86Float.F64.toF32With .nearestEven 0x380FFFFFF8000000#64
#eval AArch64Float.F64.toF32With AArch64Float.Env.default 0x380FFFFFF8000000#64
```
```
(0x00800000#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
(0x00800000#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := true, precision := true })
```

Every displayed outcome is also pinned in full by a `#guard` in the file
(result bits and all six flags; for `0/0` also the flags of `divWith`), so
any change in behaviour fails the build.

## 3. Theorems (3 minutes)

Lines 61–98 of the demo file. The API is *defined* as the specification, so
the kernel can evaluate it; and the headline theorems apply directly.

```lean
-- the spec computes in the kernel: 0.1 + 0.2 = 0.30000000000000004, on both architectures
example : X86Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 = 0x3FD3333333333334#64 := by
  decide +kernel
example : AArch64Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 =
    X86Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 := by
  decide +kernel

-- C's `a + b` on either architecture is a result C11 Annex F permits, for all inputs
example (a b : BitVec 64) : X86Float.C.Double.BinPermitted .add a b (X86Float.F64.add a b) :=
  (X86Float.C.Double.x86_permitted a b a).1
example (a b : BitVec 64) :
    AArch64Float.C.Double.BinPermitted .add a b (AArch64Float.C.Double.add a b) :=
  (AArch64Float.C.Double.a64_permitted a b a).1
```

These produce no output: they check. The `#check`s that follow print:

```
X86Float.Ref.add_eq_spec : X86Float.Ref.add = X86Float.Spec.add
AArch64Float.Ref.fadd_fn : AArch64Float.Ref.fadd = AArch64Float.Spec.fadd
X86Float.F64.add_eq_fast : X86Float.F64.add = X86Float.Fast.F64.add
AArch64Float.F64.add_eq_ref : AArch64Float.F64.add = AArch64Float.RefAPI.F64.add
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
@X86Float.F64.cvtt32_of_toInt32? : ∀ {a : BitVec 64} {n : Int32},
  X86Float.F64.toInt32? a = some n → X86Float.F64.cvtt32 a = n.toBitVec
@AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32? : ∀ {a : AArch64Float.C.Double.T} {i : Int32},
  AArch64Float.C.Double.toInt32? a = some i →
    (AArch64Float.C.Double.toInt32AnnexF a).fst = i.toBitVec ∧
      (AArch64Float.C.Double.toInt32AnnexF a).snd.invalid = false
```

The headline theorems (each checked to exist by the demo file):

| Theorem | Where | Says |
|---|---|---|
| `X86Float.Ref.add_eq_spec` (and `sub_eq_spec` …) | `X86Float/Ref/Correct.lean:231` | the x86 integer reference implementation is the specification |
| `AArch64Float.Ref.fadd_fn` (and the rest) | `AArch64Float/Ref.lean:269` | the A64 reference implementation is the specification |
| `X86Float.F64.add_eq_fast` (`@[csimp]`) | `X86Float/Fast/Csimp.lean:101` | compiled x86 `F64.add` runs the fast implementation |
| `AArch64Float.F64.add_eq_ref` (`@[csimp]`, 411 hooks) | `AArch64Float/Csimp.lean:4002` | compiled A64 `F64.add` runs the reference implementation |
| `IEEEFloat.Spec.add_indep` | `IEEEFloat/Theory/PolicyIndependence.lean:231` | two policies differing only in lawful NaN rules agree, at a well-formed format, on non-NaN operands whose result is not a NaN |
| `X86Float.add_x86_indep`, `AArch64Float.fadd_indep` | `X86Float/Theory/Policy.lean:47`, `AArch64Float/Theory.lean:84` | its x86 and A64 instances |
| `X86Float.C.Double.x86_permitted`, `annexF_permitted` | `X86Float/C/Permitted.lean:638`, `:652` | the core C contract permits the x86 results of `+ - * /`, `sqrt`, `fma`, `-x`, `fabs` and the double-to-float conversion (`x86_permitted`), and of `copysign` and the four Annex F conversions to integers (`annexF_permitted`) |
| `AArch64Float.C.Double.a64_permitted`, `annexF_permitted` | `AArch64Float/C/Permitted.lean:561`, `:580` | the same groups for A64, plus `fmin`/`fmax` |
| `X86Float.F64.cvtt32_of_toInt32?` | `X86Float/Theory/ToIntBasic.lean:139` | `cvttsd2si` is C's `(int)` cast wherever that is defined |
| `AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32?` | `AArch64Float/Consumer.lean:300` | `fcvtzs` is C's `(int)` cast wherever that is defined, without invalid |
| `AArch64Float.Consumer.Double.zero_div_zero` | `AArch64Float/Consumer.lean:491` | the A64 `0.0/0.0` of step 2, as a theorem |

## 4. Literals and printing (1 minute)

Lines 100–116: C floating constants (decimal and hex, with the `f` suffix)
with exact rounding and the IEEE flags of the conversion, and shortest
round-tripping decimal and hex printing.

```lean
#eval X86Float.F64.ofCLiteral? "0.1"
#eval X86Float.F64.ofCLiteral? "0x1.999999999999ap-4"
#eval X86Float.F32.ofCLiteral? "0.1f"
#eval X86Float.F64.ofCLiteral? "1e400"
#eval X86Float.Literal.toShortestDecimal X86Float.Format.binary64 0x3FD3333333333334#64
#eval X86Float.Literal.toHexString X86Float.Format.binary64 0x3FD3333333333334#64
```
```
Except.ok (0x3fb999999999999a#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
Except.ok (0x3fb999999999999a#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
Except.ok (0x3dcccccd#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
Except.ok (0x7ff0000000000000#64,
 { invalid := false, denormal := false, divByZero := false, overflow := true, underflow := false, precision := true })
"3.0000000000000004e-1"
"0x1.3333333333334p-2"
```

`"0.1"` is inexact, its exact hex spelling is not; `1e400` overflows to +∞.

Timing: the parser is proved, and also fast. The per-call worst cases
recorded on AMD EPYC 9R14 in `tests/lit-bench-baseline.txt` (end to end,
from the string; PLAN.md's limit is 1 ms) are about 110 µs for a
1000-digit decimal next to a rounding midpoint and about 165 µs for
shortest printing. Separately, `lake test` (block `runtime`, step 5) times
the *conversion* of an already parsed literal with a huge exponent, without
parsing: `ok   X86Float Literal.toBits 1e10000000: 470 ns (limit 2000000)`.

## 5. Compiled speed and the fast paths (2 minutes)

The API is defined as the specification, but compiled code runs the fast
implementation through `@[csimp]` lemmas (step 3). `lake test` measures the
compiled API from a downstream `module` against the reference implementation
(block `runtime`):

```bash
lake test -- --only runtime        # about a second once built
```
```
compiled calls from a downstream module
  ok   F64.add: 2522503 calls/s, Ref 119481 calls/s, ratio 21 (need 5)
  ok   F64.addEnv Env.default: 2434278 calls/s, Ref 119687 calls/s, ratio 20 (need 5)
  ok   F64.fma: 1840844 calls/s, Ref 92057 calls/s, ratio 20 (need 5)
  ok   F32.sqrt: 7050023 calls/s, Ref 424053 calls/s, ratio 16 (need 5)
  ok   C.Double.add: 2563478 calls/s, Ref 122645 calls/s, ratio 20 (need 5)
  ok   C.Double.fmin: 2481866 calls/s, Ref 144286 calls/s, ratio 17 (need 5)
literal conversion with huge exponents, from downstream modules
  ok   core Literal.toBits 1e10000000: 460 ns (limit 2000000)
  ...
  ok   core Literal.parseToBits, 300000-digit significand: 7854847 ns (limit 50000000)
TOTAL checked=25 failures=0 fault=none
```

(The run first prints the names of the tiny-format blocks, `tiny format (3,3)` …,
as headers; they are not run. Rates vary with machine load; this was an AMD
EPYC 9R14.) So x86 `F64.add` runs about 20 times faster compiled than the
integer reference, which is itself proved equal to the specification.

<!-- MILESTONE 13 PLACEHOLDER: fill in once milestone 13 (the fast AArch64
implementation) is on main. -->
> **AArch64 throughput and fast-path `@[csimp]` proofs — to be filled in
> when milestone 13 lands.** Until then the A64 API compiles to the
> reference implementation (`AArch64Float.F64.add_eq_ref : F64.add =
> RefAPI.F64.add`, step 3). Planned content: the A64 counterpart of the
> table above (calls/s, fast against `Ref`), the command that measures it,
> and the `@[csimp]` theorem names and file:line of the A64 fast paths,
> each checked with `#check` in `Demo.lean`.

## 6. The test story (3 minutes)

What is checked against what (from `STATUS.md` and `tests/ORACLES.md`; the
oracle contracts table in `tests/ORACLES.md` says exactly which parts of an
outcome each oracle compares):

| Against | What | Where the number comes from |
|---|---|---|
| x86 hardware, AMD EPYC (`tests/hw`, one real instruction per command, MXCSR explicit) | the operations of the harness's table (`tests/lean/X86FloatTest/Ops.lean`: 34 instructions: `add sub mul div min max sqrt` at ss/sd, `ucomis*`/`comis*`, `cvtss2sd`/`cvtsd2ss`, `cvtsi2ss`/`cvtsi2sd`, the truncating `cvttss2si`/`cvttsd2si`, and the six `vfmadd` forms; not, for example, `cvtsd2si`, `cmpss` or `vfmsub*`), result bits, NaN payloads, all six flags, faults with unmasked exceptions; CI: the fast model at 2.5·10⁶ random inputs per listed op in each of the four rounding-control settings (10⁷ per op), `Ref` 2·10⁵, `Spec` 2·10⁴, plus the fixed corpus and constructed rounding-boundary cases; nightly: `Ref` 10⁷, fast 2.5·10⁷, `Spec` 10⁶ | `scripts/hw-tests.sh` |
| x86 hardware, exhaustive | all 2³² inputs of `sqrtss`, `cvtss2sd`, `cvttss2si` (32 and 64), `cvtsi2ss`, nightly in 16 shards | `scripts/sweep-tests.sh` |
| AArch64 hardware (`tests/hw/a64`; needs AArch64 Linux, CI job on `ubuntu-24.04-arm`; measured on a Graviton4) | every A64 scalar op in scope at H/S/D: run on the Graviton4 with 10⁷ random inputs per op in FPCR = 0, no mismatches; CI also 2·10⁵ per op in each directed rounding mode and 2·10⁴ per op in each of the 13 non-trap FPCR settings; nightly 6·10⁷ per op | STATUS.md, `tests/ORACLES.md` |
| A64 known answers | 89 hand-derived cases from the Arm ARM (the driver self-check, also a `lake test` block) | STATUS.md |
| Berkeley TestFloat | `add sub mul div sqrt mulAdd`, conversions, comparisons at binary16/32/64, x86: all six rounding modes including round-to-odd, tininess after rounding; A64 (`--arch a64`): tininess before rounding, arithmetic in the four FPCR rounding modes, conversions to integer in each instruction's own rounding; CI: a complete level-1 sweep per function and mode (mulAdd: about 500000 sampled of 6133248); nightly: level 2 sampled (2·10⁶ per function) for everything but mulAdd, and complete level 1 for mulAdd | `tests/ORACLES.md` |
| Reference libraries | softfloat-lean-code and FloatLib, x86 and A64 forms | `scripts/reflib-tests.sh` |
| binary16/bfloat16 oracle (`tests/half`) | nightly: every one of the 2³² operand pairs of `add sub mul div` and every binary32 source of the narrowing, both formats, all six modes (60 sweeps of 2³²), plus 16 sweeps of the comparisons and `min`/`max`; full coverage every 8 nights | `tests/ORACLES.md` |
| glibc `strtod`/`strtof`/`printf` | literal parsing in four rounding modes, shortest and hex printing | `tests/ORACLES.md` |
| `lake test` (no external tools) | exhaustive tiny formats (`(3,3)` …) against a brute-force oracle under both policies; the compiled API against `Ref` in all six modes (687324 checks); the docs/SPEC.md bit examples; the C view against the C contract; in all 19813648 checks, about 4 minutes | `tests/lean/X86FloatTest/Main.lean` |
| fault injection | every harness must report failures on deliberately broken models (`swap ulp nan flag zerosign`) | `scripts/fault-injection.sh` |

Quick commands (each a few seconds on this machine, once built):

```bash
lake test -- --only examples,a64-examples,a64-kat
```
```
  bit examples (docs/SPEC.md): 37 checked, 0 failures
  A64 known answers (tests/hw/a64 self-check): 89 checked (3 trap cases), 0 failures
  A64 bit examples (docs/SPEC.md): 43 checked, 0 failures
TOTAL checked=169 failures=0 fault=none
```

Live against the x86 silicon (needs `make -C tests/hw` and `lake build hwdiff`;
1/25 of the CI sample, about 3 seconds on this 192-core machine):

```bash
.lake/build/bin/hwdiff --model fast --n 100000 --seed 1 --envs default,down,up,zero --quiet
```
```
bit examples on hardware: 37 checked, 0 failures
cpu: C AuthenticAMD fma=1 AMD EPYC 9R14
model=fast fault=none seed=1 n=100000
TOTAL checked=14406240 skipped=0 failures=0 errors=0
```

And the harness is not vacuous: break the model by one ulp and it fails
(a few hundred mismatch lines, then exit status 1; `pipefail` keeps
`hwdiff`'s status rather than `tail`'s):

```bash
bash -c 'set -o pipefail; .lake/build/bin/hwdiff --model fast --fault ulp --n 1000 --seed 1 --envs default --quiet | tail -2; echo "exit status: $?"'
```
```
MISMATCH [vfmadd231sd 1f80 0 3 bfd5555555555555] seed=1 env=default: hardware ok 8000000000000001 mxcsr=1fb2, model result=8000000000000002 flags=32
TOTAL checked=235560 skipped=0 failures=113978 errors=0
exit status: 1
```

The full suites (`scripts/hw-tests.sh ci`, `scripts/a64-hw-tests.sh ci`,
which needs AArch64 Linux, and the nightly sweeps) take from tens of minutes
to hundreds of core-hours; quote the numbers above rather than running them.

## 7. The axiom audit (1 minute)

Lines 118–127 of the demo file:

```
'X86Float.Ref.add_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'AArch64Float.Ref.fadd_fn' depends on axioms: [propext, Classical.choice, Quot.sound]
'X86Float.F64.add_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
'AArch64Float.F64.add_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
'X86Float.C.Double.x86_permitted' depends on axioms: [propext, Classical.choice, Quot.sound]
'AArch64Float.C.Double.a64_permitted' depends on axioms: [propext, Classical.choice, Quot.sound]
'AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32?' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only Lean's three standard axioms: no `sorryAx`, nothing project-specific.
(On Lean 4.37.0-rc2 a `native_decide` proof would show up here as a fresh
axiom `_native.native_decide.ax…`, which the audit rejects as outside its
allowlist.) The audit
script checks this for every declaration of the three libraries, scans the
sources for `sorry`/`axiom`/`extern`/`implemented_by`/`native_decide` and
host floats, and checks the compiled call graphs:

```bash
./scripts/audit.sh     # about 8 minutes: show its output, don't run it live
```
```
audit: 13415 theorems, 3958 other declarations, 0 problems (IEEEFloat, X86Float, AArch64Float)
pre-split names: 4445 declarations, 2502 aliases, 2601 of them equation lemmas generated on first use (not in the list), 284 compiler auxiliaries skipped, 0 missing, ambiguous or wrong
x86 methods on core types: 156, 0 not reachable by dot notation
literal conversion csimp routing: 0 wrong
x86 string parsers compiled through ofDecimalFast: 6 of 6
equation lemmas under a narrow import (only the defining module): 529 in 40 modules, 0 missing, ambiguous or wrong
AArch64 C view compiled through the implementation: 50 of 50
frozen foundation: 72 shared definitions, 0 missing or changed
```

(After the build lines and linter warnings; exit status 0.)
