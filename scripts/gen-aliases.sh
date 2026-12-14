#!/usr/bin/env bash
# Regenerate the `X86Float` aliases of the core (`IEEEFloat`) names
# (tests/lean/X86FloatTest/GenAliases.lean describes the rows):
#  * every name that `import X86Float` exposed before the core was split out
#    (tests/x86-names-pre-split.txt) and now lives in `IEEEFloat` gets an
#    `export` in the X86Float module that used to define it, between the
#    `BEGIN/END GENERATED ALIASES` markers, including the equation lemmas of
#    moved definitions (realized first by a private theorem); the `eq_def`
#    of a moved non-recursive definition that the baseline did not realize
#    is a theorem in the x86 namespace instead, its statement computed when
#    it is elaborated (see GenAliases.lean);
#  * every pre-split x86 method `X86Float.T.m` on a type `T` that moved to
#    the core gets an `export` into `IEEEFloat.T`, so that dot notation still
#    finds it, between the `BEGIN/END GENERATED METHOD ALIASES` markers at
#    the end of the module (added if missing).
# Fails if a module that should receive aliases does not exist or lacks the
# alias markers.  Run after changing which declarations live in the core;
# scripts/audit.sh (the name check, tests/lean/X86FloatTest/NameCheck.lean)
# checks that every pre-split name still resolves, and CI checks that the
# generated blocks are current.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build IEEEFloat >/dev/null
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean --run tests/lean/X86FloatTest/GenAliases.lean \
  tests/x86-names-pre-split.txt tests/x86-names-redefined.txt > "$out"
python3 - "$out" <<'PY'
import sys, collections, glob, os, re
F = collections.OrderedDict(); R = collections.OrderedDict(); M = collections.OrderedDict()
TH = collections.OrderedDict()
for l in open(sys.argv[1]):
    l = l.rstrip('\n')
    if not l: continue
    row = l.split('\t')
    if row[0] == 'F':
        _, mod, xns, ns, last = row
        F.setdefault(mod, collections.OrderedDict()).setdefault((xns, ns), []).append(last)
    elif row[0] == 'R':
        _, mod, n = row
        R.setdefault(mod, []).append(n)
    elif row[0] == 'S':
        _, mod, n, d, ext, attrs, stmt = row
        conv = f'ext {ext}; rhs; delta {d}' if ext else f'rhs; delta {d}'
        attr = f'@[{attrs.replace(",", ", ")}] ' if attrs else ''
        TH.setdefault(mod, []).append(
            f'set_option backward.proofsInPublic true in '
            f'{attr}theorem {n} : type_of% (by have h : {stmt} := (by intros; rfl); '
            f'(conv at h => {conv}); exact @h) := by intros; rfl')
    elif row[0] == 'M':
        _, mod, T, xT, last = row
        M.setdefault(mod, collections.OrderedDict()).setdefault((T, xT), []).append(last)
    else:
        sys.exit(f'unknown row: {l}')
BEGIN = '-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)'
END = '-- END GENERATED ALIASES'
MBEGIN = '-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)'
MEND = '-- END GENERATED METHOD ALIASES'
def exports(groups):
    blk = []
    for (ns, src), names in groups.items():
        blk.append(f'namespace {ns}')
        for i in range(0, len(names), 8):
            blk.append(f'export {src} ({" ".join(names[i:i+8])})')
        blk.append(f'end {ns}')
    return blk
def replace(s, b, e, blk):
    a, rest = s.split(b, 1)
    _, c = rest.split(e, 1)
    return a + b + '\n' + '\n'.join(blk) + ('\n' if blk else '') + e + c
wanted = set(F) | set(R) | set(M) | set(TH)
done = set()
for path in sorted(glob.glob('X86Float/**/*.lean', recursive=True)):
    mod = path[:-5].replace('/', '.')
    s = open(path).read()
    new = s
    if BEGIN in s:
        blk = []
        if mod in R:
            blk.append('/-- Realizes the equation lemmas of moved definitions exported below. -/')
            blk.append('private theorem realizeEquationLemmas : True := by')
            for n in R[mod]:
                blk.append(f'  have := @{n}')
            blk.append('  trivial')
        blk += exports(F.get(mod, {}))
        if mod in TH:
            blk.append('/-! `eq_def` of moved non-recursive definitions, as before the split: the')
            blk.append('statement computed by `delta`, so that this text does not depend on the')
            blk.append('toolchain.  (Realizing the core `eq_def` would change what `unfold` does in')
            blk.append('importing modules.) -/')
            blk += TH[mod]
        new = replace(new, BEGIN, END, blk)
        done.add(mod)
    elif mod in F or mod in R or mod in TH:
        sys.exit(f'{path}: aliases needed but no markers')
    if mod in M:
        # method aliases written by hand earlier in the module (needed when the
        # module itself uses the dot notation) are not generated again
        body = new.split(MBEGIN)[0]
        for m_ in re.finditer(r'namespace (\S+)\nexport (\S+) \(([^)]*)\)', body):
            key = (m_.group(1), m_.group(2))
            if key in M[mod]:
                M[mod][key] = [x for x in M[mod][key] if x not in m_.group(3).split()]
                if not M[mod][key]: del M[mod][key]
    if mod in M or MBEGIN in new:
        if MBEGIN not in new:
            new = new.rstrip('\n') + '\n\n' + MBEGIN + '\n' + MEND + '\n'
        new = replace(new, MBEGIN, MEND, exports(M.get(mod, {})))
        done.add(mod)
    if new != s:
        open(path, 'w').write(new)
missing = sorted(m for m in wanted if m not in done)
if missing:
    sys.exit('modules that should receive aliases were not processed (missing files?): ' + ', '.join(missing))
PY
