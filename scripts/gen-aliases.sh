#!/usr/bin/env bash
# Regenerate the `X86Float` aliases of the core (`IEEEFloat`) names: every
# name that `import X86Float` exposed before the core was split out
# (tests/x86-names-pre-split.txt) and now lives in `IEEEFloat` gets an
# `export` in the X86Float module that used to define it, between the
# `BEGIN/END GENERATED ALIASES` markers.  Run after changing which
# declarations live in the core; scripts/audit.sh (the name check,
# tests/lean/X86FloatTest/NameCheck.lean) checks that every pre-split name
# still resolves, and CI checks that the generated blocks are current.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build IEEEFloat >/dev/null
out=$(mktemp)
lake env lean --run tests/lean/X86FloatTest/GenAliases.lean \
  tests/x86-names-pre-split.txt tests/x86-names-redefined.txt > "$out"
python3 - "$out" <<'PY'
import sys, collections, re, glob
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1]) if l.strip()]
per = collections.OrderedDict()
for mod, xns, ns, last in rows:
    per.setdefault(mod, collections.OrderedDict()).setdefault((xns, ns), []).append(last)
BEGIN = '-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)'
END = '-- END GENERATED ALIASES'
files = glob.glob('X86Float/**/*.lean', recursive=True)
for path in files:
    mod = path[:-5].replace('/', '.')
    s = open(path).read()
    if BEGIN not in s:
        if mod in per: sys.exit(f'{path}: aliases needed but no markers')
        continue
    blk = []
    for (xns, ns), names in per.get(mod, {}).items():
        blk.append(f'namespace {xns}')
        for i in range(0, len(names), 8):
            blk.append(f'export {ns} ({" ".join(names[i:i+8])})')
        blk.append(f'end {xns}')
    a, rest = s.split(BEGIN, 1)
    _, b = rest.split(END, 1)
    new = a + BEGIN + '\n' + '\n'.join(blk) + ('\n' if blk else '') + END + b
    if new != s:
        open(path, 'w').write(new)
PY
rm -f "$out"
