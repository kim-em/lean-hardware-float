#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Stand-in for f128-oracle, so that f128diff can check the AArch64 runtime
on a machine without Lean (scripts/f128-a64-offline.sh).

F128_REPLAY_MODE=record: append every question to $F128_REPLAY_LOG and
  answer `info` with an AArch64 line and everything else with a placeholder
  (the run's comparisons are meaningless; only the log is kept).
F128_REPLAY_MODE=replay: answer from $F128_REPLAY_DB, the questions and the
  AArch64 oracle's replies, alternating lines (`f128-oracle < questions`
  interleaved with the questions).  An unknown question is an error (exit 3).
"""
import os
import sys

A64_INFO = "I type=long double (AArch64) mant=113 size=16 f16=1"


def main() -> int:
    mode = os.environ.get("F128_REPLAY_MODE", "")
    lines = sys.stdin.read().splitlines()
    out = []
    if mode == "record":
        with open(os.environ["F128_REPLAY_LOG"], "a") as log:
            for q in lines:
                if q.strip() == "info":
                    out.append(A64_INFO)
                else:
                    log.write(q + "\n")
                    out.append("R 0 0")
    elif mode == "replay":
        db = {}
        with open(os.environ["F128_REPLAY_DB"]) as f:
            rows = f.read().splitlines()
        if len(rows) % 2:
            print("replay: odd number of lines in the database", file=sys.stderr)
            return 3
        for i in range(0, len(rows), 2):
            db[rows[i]] = rows[i + 1]
        for q in lines:
            if q.strip() == "info":
                out.append(db.get("info", A64_INFO))
            elif q in db:
                out.append(db[q])
            else:
                print(f"replay: no recorded reply for: {q}", file=sys.stderr)
                return 3
    else:
        print("replay: set F128_REPLAY_MODE to record or replay", file=sys.stderr)
        return 2
    sys.stdout.write("".join(l + "\n" for l in out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
