#!/usr/bin/env bash
# Compile audit/Assumptions.v and fail unless every Print Assumptions in
# it reports a closed theorem (standards: proofs.md). Run after the build,
# so the theories it imports are compiled.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

if [ -d "${OPAM_SWITCH:-$ROOT_DIR}/_opam" ]; then
    run() { opam exec --switch="${OPAM_SWITCH:-$ROOT_DIR}" -- "$@"; }
else
    run() { "$@"; }
fi

expected=$(grep -c '^Print Assumptions ' audit/Assumptions.v)
output=$(run rocq compile -Q theories Loquat -Q audit Loquat.Audit audit/Assumptions.v 2>&1)
closed=$(grep -c '^Closed under the global context$' <<<"$output" || true)

if [ "$closed" != "$expected" ]; then
    echo "assumptions: $closed of $expected headline theorems are closed" >&2
    echo "$output" >&2
    exit 1
fi
echo "assumptions: all $expected headline theorems closed"
