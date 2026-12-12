# Status of lean-x86-float

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Milestones complete

1 (PR #2, 6d66c99), 2, 3, 8 (PR #5, a26537c), 4, 5

## Available

All of these are in `import X86Float`. Values are raw bit patterns:
`BitVec 32` and `BitVec 64`.
Each first appeared on `main` in PR #5 (milestones 2, 3 and 8, a26537c),
or in the milestones 4 and 5 PR.

- `X86Float.F32` / `X86Float.F64`:
  - `add sub mul div sqrt fma fmadd132 fmadd213 fmadd231 min max`, with
    `…With rm` forms returning `(result, Flags)`;
  - `cmp ucomi comi cmpRflags eq lt le unordered neg abs`, plus
    classification;
  - `ofInt32/64 ofUInt32/64 cvtt32/64 toInt32?/64? toUInt32?/64?`,
    `F32.toF64`, `F64.toF32With`.

  The default environment is used: round to nearest even, exceptions
  masked. The API is defined as the specification and runs the fast
  implementation through proved `@[csimp]` lemmas.
- `X86Float.Spec.*`: the specification over `Rat`, generic in `Format`.
  `docs/SPEC.md` documents it.
- `X86Float.Ref.*`: the reference implementation in exact `Nat`/`Int`
  arithmetic, proved equal to the specification (`X86Float/Ref/Correct.lean`);
  `X86Float.Fast.*`: the fast binary32/binary64 implementation, proved
  equal to the reference.
- `X86Float.Env` and `EnvOps.*` (also `F32/F64.…Env`): MXCSR rounding
  control, FTZ, DAZ, masks, sticky flags and unmasked-exception `Outcome`s.
  `F32/F64.…Env` run the fast operations (`X86Float/Fast/Env.lean`); the
  unbounded-exponent result, needed only with FTZ set or overflow or
  underflow unmasked, is computed by the reference implementation.
- Theory in `X86Float/Theory/`:
  - characterisation and uniqueness in every mode, of the value and of the
    full `(Value, Flags)` pair;
  - monotonicity and error bounds;
  - representability;
  - `scaleB`;
  - double rounding via round-to-odd;
  - class tables (with the finite rules `add_finite`, `mul_finite`,
    `fma_finite`, ...), comparisons and float→int;
  - arithmetic symmetry and sign laws (`X86Float/Theory/Identities.lean`,
    `SignLaws.lean`);
  - the environment theorems.

## Waiting on

- End-to-end consumer checks (PLAN.md, Consumer requirements: masked
  `addsd` through Kraken's semantics including preserved upper bits; one C
  conversion with its defined-input precondition) — deferred; needs the
  scalar SSE semantics on the Kraken fork from lean-x86-64-asm (cross-repo
  issue: https://github.com/kim-em/lean-x86-64-asm/issues/8)

## Notes for consumers

- The project licence is Apache-2.0.
- Kraken has no MXCSR state, so use the default-environment API
  (`F64.add` etc.). Use `Env`/`EnvOps` only if MXCSR is modelled.
- `Spec.fma` follows the SDM (Vol. 1 Table 14-17): FMA `0 × ∞ + qNaN`
  returns the quiet NaN `z` and raises no invalid; invalid is raised only
  for a signalling `z`. AMD Zen 4 hardware agrees.
- `toInt?`/`toUInt?`, classification, `neg` and `abs` still run their
  specification definitions, which are slower than the fast arithmetic.
