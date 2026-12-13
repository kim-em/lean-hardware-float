# lean-hardware-float

[![CI](https://github.com/kim-em/lean-hardware-float/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/kim-em/lean-hardware-float/actions/workflows/ci.yml)

Bit-exact IEEE 754 binary floating point, as performed by x86-64 scalar
SSE/SSE2 (and FMA3) instructions and by AArch64 (A64) scalar floating-point
instructions, in Lean 4: a specification over `Rat`,
executable reference and fast implementations proved equal to it, the theory
consumers need, and a C11 Annex F view.  See [`PLAN.md`](PLAN.md) for the
full design and [`STATUS.md`](STATUS.md) for progress.

**A guided tour**, with live Lean: the same computation on x86 and AArch64
and where they differ bit for bit, theorems, literals, testing and axioms:
<https://kim-em.github.io/lean-hardware-float/>.

It is intended as the floating-point layer of an x86-64 instruction
semantics (such as Kraken's) and of a C semantics, sharing one toolchain.

## Toolchain

`leanprover/lean4:v4.37.0-rc2` (see `lean-toolchain`), shared with
`lean-c-frontend`, `lean-x86-64-asm`, `lean-verified-c-compiler` and Kraken.
Dependencies: Lean core and `Std` only.

## Using the library

Add it as a Lake dependency (`require hardwarefloat from git
"https://github.com/kim-em/lean-hardware-float" @ "<commit>"`) and `import X86Float`.
The library uses the Lean module system with `@[expose]` definitions, so it
can be imported from both `module` files and ordinary files. In a `module`,
use `public import X86Float`, and add `meta import X86Float` to `#eval` or
`#guard` the API.
Values are raw bit patterns: `BitVec 32` (`F32`) and `BitVec 64` (`F64`),
plus `BitVec 16` for `F16` and `BF16`.

```lean
import X86Float
open X86Float

#eval F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64   -- 0.1 + 0.2 = 0x3fd3333333333334
#eval F64.addWith .up 0x3FB999999999999A#64 0x3FC999999999999A#64   -- result and MXCSR-order flags
#eval F64.ofCLiteral? "0.1"                                  -- C literal parsing, exact rounding
#eval Literal.toShortestDecimal Format.binary64 0x3FD3333333333334#64   -- "3.0000000000000004e-1"
#eval F64.addEnv { Env.default with rc := .up } 0x3FB999999999999A#64 0x3FC999999999999A#64
#eval C.Double.fmin F64.defaultNaN 0x3FF0000000000000#64     -- C11 Annex F view
```

The AArch64 layer (`import AArch64Float`):

```lean
import AArch64Float
open AArch64Float

#eval F32.add 0x7FC00002#32 0x7F800001#32                    -- sNaN beats qNaN: 0x7fc00001
#eval F32.minnmWith { fz := true } 0x7FC00000#32 0x00000001#32   -- (+0, IDC): the subnormal is flushed
#eval F64.cvtnu32With Env.default 0x41EFFFFFFFF00000#64       -- (0xffffffff, IOC): saturates
#eval F32.toF16With { ahp := true } 0x7F800000#32            -- (0x7fff, IOC): alternative half
#eval C.Double.fmin 0x7FF8000000000000#64 0x3FF0000000000000#64  -- C fmin is fminnm: 0x3ff0000000000000
#eval C.Double.toInt32AnnexF 0x7FF8000000000000#64           -- (0x00000000, IOC): (int)NaN saturates
```

The package has three libraries:

| Library | What |
|---|---|
| `IEEEFloat` | architecture-neutral IEEE 754 binary arithmetic: formats, encodings, rounding (generic in the tininess rule), the operations generic in an architecture `Policy`, literals and printing, and the theory that does not depend on an architecture |
| `X86Float` | x86-64 SSE: `x86Policy`, the specification, reference and fast implementations, MXCSR, the API and the C view; `import X86Float` also exposes every `IEEEFloat` name it exposed before the split under its old `X86Float` name |
| `AArch64Float` | AArch64 (A64): the FPCR model (`Env`), `aarch64Policy`, the specification of every A64 scalar instruction in scope at H/S/D (`AArch64Float.Spec`), trapped-exception outcomes, and the API `AArch64Float.F16`/`F32`/`F64` on `BitVec 16/32/64`, defined as the specification and run through proved `@[csimp]` lemmas by the fast implementation `AArch64Float.Fast` (the core's `UInt64` kernels at the A64 policy, proved equal to the reference implementation `AArch64Float.Ref` and so to the specification); the A64 theory (comparisons and `NZCV`, saturating float-to-integer, special-value class tables, identities) |

The layers of `X86Float`:

| Layer | Where | What |
|---|---|---|
| Specification | `IEEEFloat/Spec/`, `IEEEFloat/Policy.lean`, `X86Float/Spec/` | `round` over `Rat` in six modes; every operation, generic in a `Policy`, and its x86 instance; NaN rules and flags (`docs/SPEC.md`) |
| API | `X86Float/API.lean`, `APIEnv.lean`, `APIHalf.lean` | `F32`/`F64` (and `F16`/`BF16`) on `BitVec`, defined as the specification |
| Reference and fast implementations | `X86Float/Ref/`, `X86Float/Fast/` | proved equal to the specification; the API runs the fast code through proved `@[csimp]` lemmas |
| Environment | `X86Float/Env.lean` | MXCSR: rounding control, FTZ, DAZ, masks, sticky flags, faults |
| Literals and printing | `X86Float/Literal/` | C11 floating constants (proved parser and exact conversion), hex and shortest decimal printing |
| C view | `X86Float/C.lean` | `C.Double`/`C.Single`, Annex F semantics, the payload-agnostic `NaNRel` |
| Theory and consumer facts | `X86Float/Theory/`, `X86Float/Consumer/` | characterisation, exactness, scaling, double rounding, class tables, consumer instruction sequences |

The AArch64 specification follows the Arm ARM (DDI 0487) pseudocode; its
rules and bit examples are in `docs/SPEC.md` §18, and its C view
(`AArch64Float.C`: the C operations as single A64 instructions, proved to
give results the core C contract permits, and the consumer facts of
`AArch64Float.Consumer`) in §19, and the FPCR interactions of `bfcvt`
(`AArch64Float/Theory/BFCvt.lean`) in §20.  The x86 specification follows the Intel SDM throughout, including FMA
`0 × ∞ + qNaN` (the quiet NaN `z`, no invalid; Vol. 1 Table 14-17), where
AMD Zen 4 hardware agrees.

## Building and testing

```bash
lake build                      # the libraries (IEEEFloat, X86Float, AArch64Float)
lake test                       # unit and exhaustive tests
./scripts/audit.sh              # no sorry/axiom/extern/implemented_by/host floats; pre-split names resolve
./scripts/gen-aliases.sh        # regenerate the X86Float aliases of IEEEFloat names
make -C tests/hw                # hardware driver (x86-64 only)
lake build hwdiff seqdiff && ./scripts/hw-tests.sh ci   # hardware differential tests
./scripts/fault-injection.sh    # each harness must catch broken models
lake exe litbench --check tests/lit-bench-baseline.txt   # literal/printing time per call
./scripts/fetch-testfloat.sh    # Berkeley TestFloat, pinned
make -C tests/half && lake build halftest && ./scripts/half-tests.sh ci
                                # binary16/bfloat16 against the tests/half oracle
./scripts/half-tests.sh sweep f16 add rne   # one exhaustive 2^32 sweep
lake exe testfloat --arch a64   # the A64 forms against TestFloat (tininess before rounding)
lake exe a64bfcvt spec --fpcr c00000   # bfcvt on every binary32 operand in one FPCR, against its oracle
./scripts/a64-bfcvt-tests.sh list       # the bfcvt sweeps run nightly (8 shards)
./scripts/fetch-reflibs.sh && lake build refcheck && ./scripts/reflib-tests.sh ci
                                # cross-check against the reference libraries (x86 and A64 forms)
```

On an AArch64 Linux machine (the A64 hardware driver and harness):

```bash
make -C tests/hw/a64 && lake build a64hwdiff
./scripts/a64-hw-tests.sh ci    # driver checks, self-check, differential tests (ref, api, spec, host, kat)
lake exe a64hwdiff --model ref --n 100000 --envs all   # one model in every non-trap FPCR setting
lake build a64sweep bench
./scripts/a64-sweep-tests.sh list                     # the exhaustive sweeps (binary32 unary, binary16 pairs)
./scripts/a64-sweep-tests.sh one fadd_h 0 pairs       # one whole sweep against the hardware
.lake/build/bin/bench --check tests/bench-a64-baseline.txt 1000000 a64   # the A64 performance targets
./scripts/a64-bfcvt-hw.sh all   # bfcvt against the hardware (FEAT_BF16), all FPCR settings that matter
```

Oracle contracts are in [`tests/ORACLES.md`](tests/ORACLES.md).

### The tour page

The tour is a [Verso](https://github.com/leanprover/verso) document,
`site/Demo.lean`, in its own Lake package (`site/`), so Verso is never a
dependency of the libraries. Its Lean blocks are elaborated, and their
`#guard`s checked, and their printed outputs compared with the page's
text, when it builds. Build and render it, from the repository root (so
that elan picks the pinned toolchain), with

```bash
lake -d site exe demo-site --output _out    # the page: _out/html-single/index.html
```

The first build fetches and compiles Verso (a few minutes). The Pages
workflow (`.github/workflows/pages.yml`) publishes it from `main`.

## Licence

Apache-2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
