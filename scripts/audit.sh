#!/usr/bin/env bash
# Forbidden-construct audit of the three libraries (IEEEFloat, X86Float,
# AArch64Float).  Three parts:
#  1. a textual scan of the library sources for `sorry`, `admit`, `axiom`,
#     `@[extern`, `implemented_by`, `native_decide` (which would pull in
#     the compiler as a trusted component), and code-like uses of host
#     `Float`/`Float32` (the Lean-level check below is authoritative);
#  2. `lake exe audit`, which checks the axioms of every declaration (so an
#     admitted definition is caught too) and that no
#     definition reaches host floating point;
#  3. the name check (tests/lean/X86FloatTest/NameCheck.lean): every name
#     `import X86Float` exposed before the core was split out into
#     `IEEEFloat` (tests/x86-names-pre-split.txt), equation lemmas included,
#     elaborates (as `#check @n` would, generating equation lemmas on
#     demand) to exactly one declaration, itself or the core declaration, as
#     does every equation lemma Lean would generate for a pre-split
#     definition; every x86 method on a type that moved to the core is
#     reachable by dot notation; and literal conversion is compiled through
#     the Clinger fast path.  It must reject every name of
#     tests/x86-names-bad.txt.
set -euo pipefail
cd "$(dirname "$0")/.."
status=0
pattern='\bsorry\b|\badmit\b|^\s*(private\s+|protected\s+)?axiom\b|@\[\s*extern|implemented_by|native_decide|\bFloat(32)?\.[A-Za-z]|[:(→] *Float(32)?\b'
if grep -rnE "$pattern" IEEEFloat IEEEFloat.lean X86Float X86Float.lean AArch64Float.lean $(ls -d AArch64Float 2>/dev/null) --include='*.lean' | grep -vE '^\S+:\s*--'; then
  echo "audit.sh: forbidden construct found in library sources (see above)"
  status=1
fi
lake exe audit || status=1
lake build X86Float >/dev/null
lake env lean --run tests/lean/X86FloatTest/NameCheck.lean tests/x86-names-pre-split.txt || status=1
# the name check rejects names that do not elaborate (an equation lemma
# index past the last one, a name that never existed)
bad=$(lake env lean --run tests/lean/X86FloatTest/NameCheck.lean tests/x86-names-bad.txt) && {
  echo "audit.sh: the name check accepted tests/x86-names-bad.txt"; status=1; }
if [ "$(grep -c '^missing: ' <<<"$bad")" != "$(wc -l < tests/x86-names-bad.txt)" ]; then
  echo "audit.sh: the name check did not reject every name of tests/x86-names-bad.txt:"
  echo "$bad"
  status=1
fi
exit $status
