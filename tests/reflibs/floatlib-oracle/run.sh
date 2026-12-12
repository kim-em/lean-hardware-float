#!/usr/bin/env bash
# FloatLib oracle driver: reads commands on stdin, answers on stdout.
# Runs Main.lean with `lake env lean --run` against the FloatLib checkout
# built by scripts/fetch-reflibs.sh (see lakefile.toml for why it is not
# compiled).
set -euo pipefail
cd "$(dirname "$0")"
exec lake env lean --run Main.lean
