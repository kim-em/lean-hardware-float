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
