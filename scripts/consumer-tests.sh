#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# The consumer boundary (PLAN.md, Testing 8): re-check lean-verified-asm's
# end-to-end floating-point theorems against this checkout.
#
#  1. Clone lean-verified-asm at the commit in tests/consumers/pins.txt
#     into $CONSUMER_DIR (default .lake/consumers/lean-verified-asm), or
#     reuse a clone already there.  The clone's push URL is disabled.
#  2. Check that its manifest pins Kraken at the commit in pins.txt, and
#     that its toolchain is ours.
#  3. Point its `hardwarefloat` (the root manifest entry that Kraken's
#     requirement inherits) at this checkout, as a path dependency.  Kraken
#     stays at its pinned commit.
#  4. Build X86Asm.Feasibility.Float, which elaborates the theorems against
#     this checkout, then run tests/consumers/LvaFloat.lean: each theorem
#     exists and depends on no axiom beyond propext, Classical.choice and
#     Quot.sound.
#
# The consumer is a test oracle only, never a dependency of the library.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
pins="$root/tests/consumers/pins.txt"

pin() { awk -v n="$1" -v f="$2" '$1 == n { print $f }' "$pins"; }
lva_url=$(pin lean-verified-asm 2)
lva_rev=$(pin lean-verified-asm 3)
kraken_rev=$(pin kraken 3)
if [ -z "$lva_rev" ] || [ -z "$kraken_rev" ]; then
  echo "consumer-tests: $pins must name lean-verified-asm and kraken"; exit 1
fi

dir=${CONSUMER_DIR:-$root/.lake/consumers/lean-verified-asm}
if [ ! -d "$dir/.git" ]; then
  mkdir -p "$(dirname "$dir")"
  git init -q "$dir"
  git -C "$dir" remote add origin "$lva_url"
fi
# Read-only: nothing can be pushed from this clone.
git -C "$dir" remote set-url --push origin DISABLED
if ! git -C "$dir" cat-file -e "$lva_rev^{commit}" 2>/dev/null; then
  git -C "$dir" fetch -q --depth 1 origin "$lva_rev"
fi
# Drop any earlier run's manifest edit before checking out.
git -C "$dir" checkout -q --force --detach "$lva_rev"
echo "lean-verified-asm at $(git -C "$dir" rev-parse HEAD)"

if ! cmp -s "$dir/lean-toolchain" "$root/lean-toolchain"; then
  echo "consumer-tests: lean-verified-asm uses $(cat "$dir/lean-toolchain")," \
    "this checkout $(cat "$root/lean-toolchain")"
  exit 1
fi

# Check the Kraken pin and redirect hardwarefloat to this checkout.
python3 -I - "$dir/lake-manifest.json" "$kraken_rev" "$root" <<'PY'
import json, sys
path, kraken_rev, root = sys.argv[1:]
with open(path) as f:
    m = json.load(f)
pkgs = {p["name"]: p for p in m["packages"]}
k = pkgs.get("Kraken")
if k is None or k.get("rev") != kraken_rev:
    sys.exit(f"consumer-tests: lean-verified-asm pins Kraken at "
             f"{k and k.get('rev')}, pins.txt says {kraken_rev}")
h = pkgs.get("hardwarefloat")
if h is None:
    sys.exit("consumer-tests: lean-verified-asm's manifest has no hardwarefloat entry")
print(f"Kraken at {k['rev']}; hardwarefloat {h.get('rev')} -> {root}")
new = {"type": "path", "scope": h.get("scope", ""), "name": "hardwarefloat",
       "manifestFile": "lake-manifest.json", "inherited": h.get("inherited", True),
       "dir": root, "configFile": h.get("configFile", "lakefile.toml")}
m["packages"] = [new if p["name"] == "hardwarefloat" else p for p in m["packages"]]
with open(path, "w") as f:
    json.dump(m, f, indent=1)
    f.write("\n")
PY
# Remove any copy of the library fetched as a git dependency by an earlier
# run, so that only this checkout can be on the search path.
rm -rf "$dir/.lake/packages/hardwarefloat"

# Kraken's clone, made by Lake (or restored from the CI cache), is read-only too.
kraken_ro() {
  if [ -d "$dir/.lake/packages/Kraken/.git" ]; then
    git -C "$dir/.lake/packages/Kraken" remote set-url --push origin DISABLED
  fi
}
kraken_ro
cd "$dir"
lake build X86Asm.Feasibility.Float
kraken_ro
lake env lean "$root/tests/consumers/LvaFloat.lean"
echo "consumer-tests: lean-verified-asm's end-to-end theorems hold against this checkout"
