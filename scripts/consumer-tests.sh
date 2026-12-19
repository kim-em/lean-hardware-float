#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The consumer boundary: re-check lean-verified-asm's
# end-to-end floating-point theorems and its builtin conversion and
# fmin/fmax sequences against this checkout.
#
#  1. Clone lean-verified-asm and Kraken at the commits in
#     tests/consumers/pins.txt under $CONSUMER_DIR (default
#     tests/.lake/consumers), or reuse clones already there.  Both clones have
#     their push URL disabled before anything is built.
#     lean-verified-asm is reset to its pin and cleaned of every untracked
#     and ignored file (`git clean -ffdx`), so no earlier build, Lake
#     package or `.lake/package-overrides.json` survives.  Kraken keeps its
#     build (`.lake`, the CI cache), but must be at its pin with no other
#     change, tracked, untracked or ignored.
#  2. Check that lean-verified-asm's manifest pins Kraken at the same
#     commit and URL.
#  3. Rewrite its manifest so that Kraken is the clone of step 1 and
#     `hardwarefloat` (the entry Kraken's requirement inherits) is this
#     checkout, both as path dependencies, so Lake fetches nothing.  Lake
#     warns that Kraken's source kind changed from git to path, and uses
#     the manifest as written.  The build uses lean-verified-asm's own
#     toolchain (its lean-toolchain).  When that is not this checkout's
#     toolchain, `hardwarefloat` is a copy of this checkout's sources
#     (tracked and untracked files, not ignored ones) in
#     $CONSUMER_DIR/hardwarefloat, so that the other toolchain never
#     builds into this checkout's .lake.  The script prints which
#     toolchain it uses and why.
#  4. Build X86Asm.Feasibility.Float, X86Asm.Builtin.Convert and
#     X86Asm.Builtin.MinMax, which elaborate the theorems against this
#     checkout, then run tests/consumers/LvaFloat.lean: each theorem exists
#     and depends on no axiom beyond propext, Classical.choice and
#     Quot.sound.
#
# The consumers are test oracles only, never dependencies of the library.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
pins=${CONSUMER_PINS:-$root/tests/consumers/pins.txt}

fail() { echo "consumer-tests: $*" >&2; exit 1; }
pin() { awk -v n="$1" -v f="$2" '$1 == n { print $f }' "$pins"; }
lva_url=$(pin lean-verified-asm 2)
lva_rev=$(pin lean-verified-asm 3)
kraken_url=$(pin kraken 2)
kraken_rev=$(pin kraken 3)
for r in "lean-verified-asm:$lva_rev" "kraken:$kraken_rev"; do
  [[ ${r#*:} =~ ^[0-9a-f]{40}$ ]] || fail "$pins: the ${r%%:*} pin '${r#*:}' is not a full commit SHA"
done
[ -n "$lva_url" ] && [ -n "$kraken_url" ] || fail "$pins must give a URL for lean-verified-asm and kraken"

base=${CONSUMER_DIR:-$root/tests/.lake/consumers}
lva=$base/lean-verified-asm
kraken=$base/kraken

# A read-only clone of $2 at commit $3 in $1, its push URL disabled first.
clone_at() {
  local d=$1 url=$2 rev=$3
  if [ ! -d "$d/.git" ]; then
    mkdir -p "$d"
    git init -q "$d"
    git -C "$d" remote add origin "$url"
  fi
  git -C "$d" remote set-url origin "$url"
  git -C "$d" remote set-url --push origin DISABLED
  if ! git -C "$d" cat-file -e "$rev^{commit}" 2>/dev/null; then
    git -C "$d" fetch -q --depth 1 origin "$rev"
  fi
}

clone_at "$lva" "$lva_url" "$lva_rev"
git -C "$lva" checkout -q --force --detach "$lva_rev"
git -C "$lva" clean -q -ffdx
[ -z "$(git -C "$lva" status --porcelain --ignored)" ] || fail "$lva is not clean"

clone_at "$kraken" "$kraken_url" "$kraken_rev"
if [ "$(git -C "$kraken" rev-parse -q --verify HEAD || true)" != "$kraken_rev" ]; then
  [ -z "$(git -C "$kraken" status --porcelain)" ] || fail "$kraken has local changes; remove it"
  git -C "$kraken" checkout -q --detach "$kraken_rev"
fi
# Only Kraken's own build directory may differ from the pinned tree.
dirty=$(git -C "$kraken" status --porcelain --ignored | grep -vx '!! \.lake/' || true)
[ -z "$dirty" ] || fail "$kraken differs from $kraken_rev; remove it:"$'\n'"$dirty"
[ ! -e "$kraken/.lake/package-overrides.json" ] || fail "$kraken has a .lake/package-overrides.json; remove it"
[ "$(git -C "$kraken" rev-parse HEAD)" = "$kraken_rev" ] || fail "$kraken is not at $kraken_rev"
echo "lean-verified-asm at $(git -C "$lva" rev-parse HEAD), Kraken at $(git -C "$kraken" rev-parse HEAD)"

lva_tc=$(tr -d '[:space:]' < "$lva/lean-toolchain")
our_tc=$(tr -d '[:space:]' < "$root/lean-toolchain")
if [ "$lva_tc" = "$our_tc" ]; then
  hwf=$root
  echo "consumer-tests: toolchain $lva_tc (lean-verified-asm and this checkout pin the same one)"
else
  # A copy, so that $lva_tc never builds into this checkout's .lake.  Its
  # own .lake is kept, so reruns rebuild only what changed.
  hwf=$base/hardwarefloat
  echo "consumer-tests: toolchain $lva_tc, lean-verified-asm's own; this checkout pins $our_tc, so its sources are copied to $hwf and built with $lva_tc"
  mkdir -p "$hwf"
  find "$hwf" -mindepth 1 -maxdepth 1 ! -name .lake -exec rm -rf {} +
  git -C "$root" ls-files -z -c -o --exclude-standard \
    | tar -C "$root" --null --ignore-failed-read -T - -cf - \
    | tar -C "$hwf" -xf -
fi

python3 -I - "$lva/lake-manifest.json" "$kraken_url" "$kraken_rev" "$kraken" "$hwf" <<'PY'
import json, sys
path, kraken_url, kraken_rev, kraken_dir, root = sys.argv[1:]
with open(path) as f:
    m = json.load(f)
pkgs = {p["name"]: p for p in m["packages"]}
if set(pkgs) != {"Kraken", "hardwarefloat"}:
    sys.exit(f"consumer-tests: unexpected packages in lean-verified-asm's manifest: {sorted(pkgs)}")
k, h = pkgs["Kraken"], pkgs["hardwarefloat"]
if k.get("rev") != kraken_rev or k.get("url") != kraken_url:
    sys.exit(f"consumer-tests: lean-verified-asm pins Kraken at {k.get('url')} "
             f"{k.get('rev')}, pins.txt says {kraken_url} {kraken_rev}")
print(f"hardwarefloat {h.get('rev')} -> {root}")
def as_path(p, d):
    return {"type": "path", "scope": p.get("scope", ""), "name": p["name"],
            "manifestFile": p.get("manifestFile", "lake-manifest.json"),
            "inherited": p.get("inherited", False), "dir": d,
            "configFile": p.get("configFile", "lakefile.toml")}
m["packages"] = [as_path(k, kraken_dir), as_path(h, root)]
with open(path, "w") as f:
    json.dump(m, f, indent=1)
    f.write("\n")
PY

cd "$lva"
# No --wfail: the warnings here are in the consumers' code (Kraken, at
# ced3a53d, has a deprecation warning); this library's own modules are
# built with --wfail by the CI build job.
lake build X86Asm.Feasibility.Float X86Asm.Builtin.Convert X86Asm.Builtin.MinMax
lake env lean "$root/tests/consumers/LvaFloat.lean"
echo "consumer-tests: lean-verified-asm's end-to-end and builtin-sequence theorems hold against this checkout"
