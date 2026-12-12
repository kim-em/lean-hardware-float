# lean-x86-float

[![CI](https://github.com/kim-em/lean-x86-float/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/kim-em/lean-x86-float/actions/workflows/ci.yml)

Bit-exact IEEE 754 binary floating point, as performed by x86-64 scalar
SSE/SSE2 (and FMA3) instructions, in Lean 4: a specification over `Rat`,
executable reference and fast implementations proved equal to it, the theory
consumers need, and a C11 Annex F view.  See [`PLAN.md`](PLAN.md) for the
full design and [`STATUS.md`](STATUS.md) for progress.

It is intended as the floating-point layer of an x86-64 instruction
semantics (such as Kraken's) and of a C semantics, sharing one toolchain.

## Toolchain

`leanprover/lean4:v4.37.0-rc2` (see `lean-toolchain`), shared with
`lean-c-frontend`, `lean-x86-64-asm`, `lean-verified-c-compiler` and Kraken.
Dependencies: Lean core and `Std` only.

## Using the library

Add it as a Lake dependency (`require x86float from git
"https://github.com/kim-em/lean-x86-float" @ "<commit>"`) and `import X86Float`.
Values are raw bit patterns: `BitVec 32` (`F32`) and `BitVec 64` (`F64`).

```lean
import X86Float
open X86Float

#eval F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64   -- 0.1 + 0.2 = 0x3fd3333333333334
#eval F64.addWith .up 0x3FB999999999999A#64 0x3FC999999999999A#64   -- result and MXCSR-order flags
#eval F64.addEnv { Env.default with rc := .up } 0x3FB999999999999A#64 0x3FC999999999999A#64
```

The layers:

| Layer | Where | What |
|---|---|---|
| Specification | `X86Float/Spec/` | `round` over `Rat` in six modes; every operation, NaN rule and flag (`docs/SPEC.md`) |
| API | `X86Float/API.lean`, `APIEnv.lean` | `F32`/`F64` on `BitVec`, defined as the specification |
| Reference and fast implementations | `X86Float/Ref/`, `X86Float/Fast/` | proved equal to the specification; the API runs the fast code through proved `@[csimp]` lemmas |
| Environment | `X86Float/Env.lean` | MXCSR: rounding control, FTZ, DAZ, masks, sticky flags, faults |
| Theory | `X86Float/Theory/` | characterisation, exactness, scaling, double rounding, class tables |

The specification follows the Intel SDM throughout, including FMA
`0 × ∞ + qNaN` (the quiet NaN `z`, no invalid; Vol. 1 Table 14-17), where
AMD Zen 4 hardware agrees.

## Building and testing

```bash
lake build                      # the library
lake test                       # unit and exhaustive tests
./scripts/audit.sh              # no sorry/axiom/extern/implemented_by/host floats
make -C tests/hw                # hardware driver (x86-64 only)
lake build hwdiff && ./scripts/hw-tests.sh ci   # hardware differential tests
./scripts/fault-injection.sh    # each harness must catch broken models
./scripts/fetch-testfloat.sh    # Berkeley TestFloat, pinned
```

Oracle contracts are in [`tests/ORACLES.md`](tests/ORACLES.md).

## Licence

Apache-2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
