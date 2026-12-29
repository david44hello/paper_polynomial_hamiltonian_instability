#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Rebuild and replay the library. Run Lake Comparator separately.
# REPLAY_JOBS=1..4 controls export checks. NANODA_BIN adds a second NanoDa.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if (( $# )); then
    echo 'Usage: scripts/kernel_replay.sh' >&2
    exit 2
fi

export LEAN_ABORT_ON_PANIC=1
bash scripts/check.sh
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH" LEAN_NUM_THREADS=1
ulimit -S -s 65536
mkdir -p .lake/kernel_replay
work=$(mktemp -d .lake/kernel_replay/run.XXXXXXXX)
echo "Replay evidence in $work"
"$prefix/bin/lean" --version | tee "$work/toolchain.txt"
python3 -B scripts/replay.py "$prefix/bin" "$work"
echo 'PASS Native module replays and all requested whole-library export checks.'
