#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Run with the pinned dependencies and Python 3.11 or later.
# Run Lake Comparator separately against the independent challenge.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if (( $# )); then
    echo 'Usage: scripts/check.sh' >&2
    exit 2
fi

# Accepted manifests use paths relative to the project or its repository.
check_frozen() {
    if grep -Eq '^[[:xdigit:]]{64} [ *](lean|comparator)/' FROZEN_STATEMENTS_SHA256SUMS; then
        (cd .. && sha256sum --check --strict lean/FROZEN_STATEMENTS_SHA256SUMS)
    else
        sha256sum --check --strict FROZEN_STATEMENTS_SHA256SUMS
    fi
}

frozen=
if [[ -f FROZEN_STATEMENTS_SHA256SUMS ]]; then
    frozen=$(sha256sum FROZEN_STATEMENTS_SHA256SUMS)
    check_frozen
fi

python3 -B scripts/audit.py
if [[ -n "$frozen" ]]; then
    sha256sum --check --status <<< "$frozen"
    check_frozen >/dev/null
fi
echo 'Elliptic build, source scan and theorem audit passed.'
