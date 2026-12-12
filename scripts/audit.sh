#!/usr/bin/env bash
# Forbidden-construct audit.  Two parts:
#  1. a textual scan of the library sources for `sorry`, `axiom`,
#     `@[extern`, `implemented_by` (and `native_decide`, which would pull in
#     the compiler as a trusted component);
#  2. `lake exe audit`, which checks the axioms of every theorem and that no
#     definition reaches host floating point.
set -euo pipefail
cd "$(dirname "$0")/.."
status=0
pattern='\bsorry\b|^\s*(private\s+|protected\s+)?axiom\b|@\[\s*extern|implemented_by|native_decide|\bFloat32?\b'
if grep -rnE "$pattern" X86Float X86Float.lean --include='*.lean' | grep -vE '^\S+:\s*--'; then
  echo "audit.sh: forbidden construct found in library sources (see above)"
  status=1
fi
lake exe audit || status=1
exit $status
