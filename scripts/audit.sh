#!/usr/bin/env bash
# Forbidden-construct audit of the three libraries (IEEEFloat, X86Float,
# AArch64Float).  Four parts:
#  1. a textual scan of the library sources for `sorry`, `admit`, `axiom`,
#     `@[extern`, `implemented_by`, `native_decide` (which would pull in
#     the compiler as a trusted component), `scoped csimp` and `local csimp`
#     (compiler substitutions the audited `@[csimp]` map does not show), and code-like uses of host
#     `Float`/`Float32` outside the core-float bridge modules, other than
#     core's pure model types `Float.Model.Format` and `UnpackedFloat` (the
#     Lean-level check below is authoritative);
#  2. `lake -d tests exe audit`, which checks the axioms of every
#     declaration (so an admitted definition is caught too) and that no
#     declaration outside the core-float bridge reaches host floating point
#     or the bridge, and no bridge definition reaches a host float
#     operation;
#  3. the literal routing check (tests/HardwareFloatTest/LiteralCsimpCheck.lean):
#     literal conversion is compiled through the Clinger fast path, and the
#     compiled x86 and A64 string parsers call it (a parser that bypasses it,
#     tests/HardwareFloatTest/LiteralRouteFixture.lean, must be reported);
#     under `import IEEEFloat.Literal.Bounded` alone `parseToBits` compiles
#     to the bounded `parseToBitsImpl` (tests/HardwareFloatTest/ModuleRuntimeBounded.lean).
#     The compiled AArch64 C-view check (tests/HardwareFloatTest/A64CsimpCheck.lean):
#     every C-view wrapper over the A64 API is compiled through the
#     reference implementation's `@[csimp]` hooks, the C view's own hooks
#     reach the implementation and never the specification (also behind an
#     implementation helper: tests/HardwareFloatTest/A64CsimpCheckFixture.lean
#     must be caught), and so do a downstream module's calls under the narrow
#     `import AArch64Float.C` (tests/HardwareFloatTest/A64CNarrowRuntime.lean); and
#     (tests/HardwareFloatTest/A64AHPCheck.lean) no compiled declaration of
#     the A64 implementation reaches the alternative half-precision hook over
#     `Rat`: the conversions run the integer hook of AArch64Float/Ref/AHP.lean;
#     The 128-bit conversion check (tests/HardwareFloatTest/Int128CsimpCheck.lean):
#     the compiled `ofInt128`/`ofUInt128` of both APIs and C views (and callers
#     under the narrow `C.Int128` imports) reach the
#     fast implementation and never the specification or `Rat`;
#     The x87 routing check (tests/HardwareFloatTest/X87ArithCsimpCheck.lean):
#     a caller of every x87 entry point under each public module (the probe
#     modules tests/HardwareFloatTest/X87Probe*.lean) reaches its integer
#     kernel, and its whole compiled call graph reaches rational code (Rat,
#     the specification, the references) only through the fallbacks listed
#     for it there; every module importing an entry point imports its hook;
#     The x86 C-view check (tests/HardwareFloatTest/CViewCsimpCheck.lean):
#     downstream probe modules under `import X86Float`, `import X86Float.C`
#     and `import X86Float.C.Fast` call every entry point of `C.Double` and
#     `C.Single`, and the whole compiled call graph of each call reaches no
#     rational code at all (there is no fallback);
#     The value-type check (tests/HardwareFloatTest/ValueTypesCsimpCheck.lean):
#     a downstream probe under `import IEEEFloat.Types` calls every
#     architecture-neutral function of F16/BF16/F32/F64/F128; each has its exact
#     word-level `@[csimp]` target and reaches no generic decoder;
#     The x86 binary16/bfloat16 check (tests/HardwareFloatTest/HalfCsimpCheck.lean):
#     a downstream probe under `import X86Float.APIHalf` calls every hooked
#     function of `X86Float.F16`/`BF16`; each has its exact `@[csimp]` target,
#     and its whole compiled call graph reaches that target and no rational code;
#     The binary128 check (tests/HardwareFloatTest/F128CsimpCheck.lean):
#     downstream probes under `import AArch64Float`, `import AArch64Float.F128`,
#     `import AArch64Float.C` and `import AArch64Float.C.LongDouble` call every
#     entry point of `AArch64Float.F128` and `C.LongDouble`, each reaches its exact
#     `@[csimp]` target and no rational code, and the check reports its
#     negative fixtures (tests/HardwareFloatTest/F128CsimpFixture.lean, erased
#     calls in F128CsimpErasedFixture.lean, and the degenerate-format guard of
#     the literal core in DegenGuardFixture.lean, also for LiteralCsimpCheck);
#  4. the observation check (lake -d tests exe x87obs): every case of the
#     committed x87 observation reports (tests/hw/x87/observations) against
#     the specification of the full control word (X86Float/X87/Exec/Basic.lean).
set -euo pipefail
cd "$(dirname "$0")/.."
# The checks below load .olean files from the build directories of both
# packages, .lake/build (the libraries) and tests/.lake/build (the test
# package), through `lake -d tests env lean --run` and `importModules`.
# With Lake's artifact cache on (LAKE_ARTIFACT_CACHE), a cached module's
# .olean stays in the cache and is not copied into its build directory, so
# ask Lake to restore every artifact there.
export LAKE_RESTORE_ARTIFACTS=true
status=0
forbidden='\bsorry\b|\badmit\b|^\s*(private\s+|protected\s+)?axiom\b|@\[\s*extern|implemented_by|native_decide|\b(scoped|local)\s+csimp\b'
hostfloat='\bFloat(32)?\.[A-Za-z]|[:(→] *Float(32)?\b'
# The core-float bridge states theorems about `Float` and
# `Float32`; only its modules may mention them (the Lean-level audit checks
# that no implementation declaration reaches them).
# The native path runs core's operations in its entry points
# (`X86Float/Native.lean`, `AArch64Float/Native.lean`); the Lean-level audit and
# the compiled call-graph check below confine host floats to them.
# Core's pure model types may be used everywhere:
# `Float.Model.Format`, `UnpackedFloat` with its constructors and `Sign`,
# `pack`, `unpack` and their parts (the list of `isCoreModelType` in
# tests/HardwareFloatTest/AuditCore.lean).  The scan strips exactly those
# names; any other `Float.Model.UnpackedFloat.*` (`add`, `round`, ...) is
# bridge-only and reported, also when written `UnpackedFloat.*` under
# `open Float.Model`.
coremodelfilter() {
  perl -pe '
    BEGIN { $parts = qr/(?:infinity|notANumber|zero|finite|rec|casesOn|recOn|noConfusion|noConfusionType|ctorIdx|pack|unpack|packComponents|packedNaN|packedInfinity|packedZero|unpackMantissa|unpackExponent|unpackSign)/; }
    sub okModel { my $r = shift; return $r =~ /^Format(\.|$)/ || $r eq "UnpackedFloat"
      || $r =~ /^UnpackedFloat\.Sign(\.|$)/ || $r =~ /^UnpackedFloat\.$parts(\.|$)/; }
    my ($loc, $src) = /^([^:]+:[0-9]+:)(.*)$/s ? ($1, $2) : ("", $_);
    $src =~ s/\bopen Float\.Model\b//g;
    $src =~ s{(?<![\w\x27.])Float\.Model\.([\w\x27?!]+(?:\.[\w\x27?!]+)*)}{ okModel($1) ? "" : "Float.Model.$1" }ge;
    $src =~ s{(?<![\w\x27.])(UnpackedFloat(?:\.[\w\x27?!]+)+)}{ okModel($1) ? $1 : "Float.Model.$1" }ge;
    $_ = $loc . $src;'
}
bridge='^(IEEEFloat/Core/[^:]*|X86Float/LeanFloat(SInt)?\.lean|AArch64Float/LeanFloat(SInt)?\.lean|X86Float/Native\.lean|AArch64Float/Native\.lean):'
# host floats outside the bridge, after the pure model names are stripped
hostscan() {
  grep -rnHE "($hostfloat)|\bUnpackedFloat\." "$@" --include='*.lean' | grep -vE "$bridge" | coremodelfilter |
    grep -E "^[^:]+:[0-9]+:.*($hostfloat)"
  true
}
if { grep -rnE "$forbidden" IEEEFloat IEEEFloat.lean X86Float X86Float.lean AArch64Float.lean $(ls -d AArch64Float 2>/dev/null) --include='*.lean'
     hostscan IEEEFloat IEEEFloat.lean X86Float X86Float.lean AArch64Float.lean $(ls -d AArch64Float 2>/dev/null)
     true
   } | grep -vE '^\S+:\s*--'; then
  echo "audit.sh: forbidden construct found in library sources (see above)"
  status=1
fi
# the scan itself: every line of tests/audit-scan/Bad.lean is reported, no
# line of tests/audit-scan/Good.lean is
scanbad=$(hostscan tests/audit-scan/Bad.lean | grep -vE '^\S+:\s*--' | wc -l)
scanwant=$(grep -cvE '^\s*(--|$|open )' tests/audit-scan/Bad.lean)
if [ "$scanbad" != "$scanwant" ]; then
  echo "audit.sh: the host-float scan reported $scanbad of the $scanwant lines of tests/audit-scan/Bad.lean"
  status=1
fi
if [ -n "$(hostscan tests/audit-scan/Good.lean | grep -vE '^\S+:\s*--')" ]; then
  echo "audit.sh: the host-float scan reported lines of tests/audit-scan/Good.lean:"
  hostscan tests/audit-scan/Good.lean
  status=1
fi
lake -d tests exe audit || status=1
# the check of compiler substitutions rejects a scoped `@[csimp]` into the bridge
lake -d tests build HardwareFloatTest.AuditCsimpFixture >/dev/null
lake -d tests env lean --run tests/HardwareFloatTest/AuditCsimpCheck.lean || status=1
# the compiled call graph (after `@[csimp]` substitution) reaches host floats
# only through the native entry points, which run only the allowed core
# operations; no excluded API function (`…With`, `…Env`, binary16, bfloat16)
# reaches an entry point; downstream calls reach the entry points; calls under
# a narrow import of the integer hooks run the fast implementation; and the
# check reports the leaks of its negative fixtures
lake -d tests build X86Float AArch64Float HardwareFloatTest.NativeUse HardwareFloatTest.NativeCheckFixture \
  HardwareFloatTest.NativeBoundaryFixture HardwareFloatTest.NativeNarrowX86 HardwareFloatTest.NativeNarrowA64 \
  HardwareFloatTest.NativeNarrowX86API HardwareFloatTest.NativeNarrowA64API HardwareFloatTest.NativeNarrowX86Half \
  HardwareFloatTest.DegenGuard HardwareFloatTest.DegenGuardFixture HardwareFloatTest.LiteralRouteFixture \
  HardwareFloatTest.ModuleRuntimeBounded HardwareFloatTest.LiteralPrintProbe >/dev/null
lake -d tests env lean --run tests/HardwareFloatTest/NativeCheck.lean || status=1
lake -d tests env lean --run tests/HardwareFloatTest/NativeCheck.lean fixture || status=1
# literal conversion is compiled through the Clinger fast path
lake -d tests env lean --run tests/HardwareFloatTest/LiteralCsimpCheck.lean || status=1
# the compiled AArch64 C view reaches the reference (or fast) implementation
# through the API's `@[csimp]` hooks, never the specification
lake -d tests build AArch64Float HardwareFloatTest.A64CNarrowRuntime HardwareFloatTest.A64CsimpCheckFixture >/dev/null
lake -d tests env lean --run tests/HardwareFloatTest/A64CsimpCheck.lean || status=1
# the compiled 128-bit integer conversions (x86 and A64, API and C view, and
# callers under the narrow imports `X86Float.C.Int128`/`AArch64Float.C.Int128`)
# run integer code only: no specification, no Rat, no reference fallback
lake -d tests build HardwareFloatTest.Int128NarrowX86 HardwareFloatTest.Int128NarrowA64 >/dev/null
lake -d tests env lean --run tests/HardwareFloatTest/Int128CsimpCheck.lean || status=1
# the compiled callers of every x87 entry point, under each public module
# (the probe modules), reach the fast kernels and rational code only
# through their listed fallbacks
lake -d tests build HardwareFloatTest.X87ProbeFull HardwareFloatTest.X87ProbeExt HardwareFloatTest.X87ProbeAPI HardwareFloatTest.X87ProbeCsimp \
  HardwareFloatTest.X87ProbeAPIEnv HardwareFloatTest.X87ProbeLongDouble HardwareFloatTest.X87ProbePermitted \
  HardwareFloatTest.X87ProbeConsumer HardwareFloatTest.X87ProbeLiteral HardwareFloatTest.X87ProbePrint >/dev/null
lake -d tests env lean --run tests/HardwareFloatTest/X87ArithCsimpCheck.lean || status=1
# compiled callers of the x86 C view (`C.Double`, `C.Single`) under the
# supported imports reach no rational code
lake -d tests build HardwareFloatTest.CViewProbeFull HardwareFloatTest.CViewProbeC HardwareFloatTest.CViewProbeFastC >/dev/null
lake -d tests env lean --run tests/HardwareFloatTest/CViewCsimpCheck.lean || status=1
# compiled callers of the value types' neutral functions (`IEEEFloat.Types`)
# run the word-level kernels, never the generic decoder
lake -d tests build HardwareFloatTest.ValueTypesProbe >/dev/null
lake -d tests env lean --run tests/HardwareFloatTest/ValueTypesCsimpCheck.lean || status=1
# compiled callers of the x86 binary16/bfloat16 API (`import X86Float.APIHalf`)
# reach their hook targets and integer code only
lake -d tests env lean --run tests/HardwareFloatTest/HalfCsimpCheck.lean || status=1
# compiled callers of the binary128 API reach integer code only
lake -d tests build HardwareFloatTest.F128ProbeFull HardwareFloatTest.F128ProbeNarrow HardwareFloatTest.LongDoubleProbeFull \
  HardwareFloatTest.LongDoubleProbeC HardwareFloatTest.LongDoubleProbeNarrow HardwareFloatTest.F128CsimpFixture \
  HardwareFloatTest.F128CsimpErasedFixture HardwareFloatTest.DegenGuardFixture HardwareFloatTest.DegenGuard >/dev/null
lake -d tests env lean --run tests/HardwareFloatTest/F128CsimpCheck.lean || status=1
# the compiled A64 implementation runs the integer AHP hook, never the Rat one
lake -d tests env lean --run tests/HardwareFloatTest/A64AHPCheck.lean || status=1
# the x87 observation reports (tests/hw/x87/observations): every
# committed case agrees with the specification of the full control word
lake -d tests build x87obs >/dev/null
tests/.lake/build/bin/x87obs || status=1
exit $status
