#!/usr/bin/env bash
# Fetch and build Berkeley SoftFloat 3 and TestFloat 3 (BSD licence) at
# pinned commits.  Git commit hashes are content hashes, so checking out an
# exact commit and verifying HEAD pins the sources.  Output:
#   tests/.lake/testfloat/testfloat_gen
#   tests/.lake/testfloat/testfloat_gen.stamp  (the revisions it was built from)
set -euo pipefail
cd "$(dirname "$0")/.."
SOFTFLOAT_SHA=7ba7965422693f5f45b41378481f25916673d3b1
TESTFLOAT_SHA=a9c849f1b0eb0264b626d9686ffae167d996e3be
dest=tests/.lake/testfloat
mkdir -p "$dest"
fetch() { # repo sha dir
  if [[ ! -d "$dest/$3/.git" ]]; then
    git init -q "$dest/$3"
    git -C "$dest/$3" remote add origin "https://github.com/ucb-bar/$1.git"
  fi
  if [[ "$(git -C "$dest/$3" rev-parse HEAD 2>/dev/null)" != "$2" ]]; then
    git -C "$dest/$3" fetch -q --depth 1 origin "$2"
    git -C "$dest/$3" checkout -q --detach FETCH_HEAD
  fi
  [[ "$(git -C "$dest/$3" rev-parse HEAD)" == "$2" ]] || { echo "pin mismatch for $1"; exit 1; }
}
fetch berkeley-softfloat-3 "$SOFTFLOAT_SHA" berkeley-softfloat-3
fetch berkeley-testfloat-3 "$TESTFLOAT_SHA" berkeley-testfloat-3
# The binary is tied to the revisions it was built from by a stamp file next
# to it; a change to either pin forces a clean rebuild.
stamp="$dest/testfloat_gen.stamp"
want="softfloat=$SOFTFLOAT_SHA testfloat=$TESTFLOAT_SHA"
if [[ ! -x "$dest/testfloat_gen" || "$(cat "$stamp" 2>/dev/null)" != "$want" ]]; then
  rm -f "$dest/testfloat_gen" "$stamp"
  make -s -C "$dest/berkeley-softfloat-3/build/Linux-x86_64-GCC" clean >/dev/null
  make -s -C "$dest/berkeley-testfloat-3/build/Linux-x86_64-GCC" clean >/dev/null
  make -s -C "$dest/berkeley-softfloat-3/build/Linux-x86_64-GCC" -j"$(nproc)" >/dev/null
  make -s -C "$dest/berkeley-testfloat-3/build/Linux-x86_64-GCC" -j"$(nproc)" testfloat_gen >/dev/null
  cp "$dest/berkeley-testfloat-3/build/Linux-x86_64-GCC/testfloat_gen" "$dest/testfloat_gen"
  echo "$want" > "$stamp"
fi
"$dest/testfloat_gen" -n 46464 f64_add >/dev/null
echo "testfloat_gen ready: $dest/testfloat_gen"
