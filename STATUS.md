# Status of lean-x86-float

## Toolchain

`leanprover/lean4:v4.37.0-rc2`

## Milestones complete

1 (PR #2, 6d66c99), 2, 3, 8

## Available

All of these are in `import X86Float`. Values are raw bit patterns:
`BitVec 32` and `BitVec 64`.
Each first appeared on `main` in the milestones 2, 3 and 8 PR.

- `X86Float.F32` / `X86Float.F64`:
  - `add sub mul div sqrt fma fmadd132 fmadd213 fmadd231 min max`, with
    `…With rm` forms returning `(result, Flags)`;
  - `cmp ucomi comi cmpRflags eq lt le unordered neg abs`, plus
    classification;
  - `ofInt32/64 ofUInt32/64 cvtt32/64 toInt32?/64? toUInt32?/64?`,
    `F32.toF64`, `F64.toF32With`.

  The default environment is used: round to nearest even, exceptions
  masked. The API is defined as the specification and runs the
  specification's own (slow) definitions.
- `X86Float.Spec.*`: the specification over `Rat`, generic in `Format`.
  `docs/SPEC.md` documents it.
- `X86Float.Ref.*`: the reference implementation in exact `Nat`/`Int`
  arithmetic, checked against hardware.
- `X86Float.Env` and `EnvOps.*` (also `F32/F64.…Env`): MXCSR rounding
  control, FTZ, DAZ, masks, sticky flags and unmasked-exception `Outcome`s.
- The environment theorems, in `X86Float/Theory/Env.lean`.

## Waiting on

(nothing)

## Notes for consumers

- The project licence is Apache-2.0.
- Kraken has no MXCSR state, so use the default-environment API
  (`F64.add` etc.). Use `Env`/`EnvOps` only if MXCSR is modelled.
- `Spec.fma` follows the SDM (Vol. 1 Table 14-17): FMA `0 × ∞ + qNaN`
  returns the quiet NaN `z` and raises no invalid; invalid is raised only
  for a signalling `z`. AMD Zen 4 hardware agrees.
