#!/usr/bin/env bash
# Compile every audit file (audit/*.v) and fail unless every Print
# Assumptions in them reports a closed theorem (standards: proofs.md). Run
# after the build, so the theories they import are compiled.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

if [ -d "${OPAM_SWITCH:-$ROOT_DIR}/_opam" ]; then
    run() { opam exec --switch="${OPAM_SWITCH:-$ROOT_DIR}" -- "$@"; }
else
    run() { "$@"; }
fi

expected=0
output=""
for f in audit/*.v; do
    expected=$((expected + $(grep -c '^Print Assumptions ' "$f")))
    output+=$(run rocq compile -Q theories Loquat -Q audit Loquat.Audit "$f" 2>&1)
    output+=$'\n'
done
closed=$(grep -c '^Closed under the global context$' <<<"$output" || true)

if [ "$closed" != "$expected" ]; then
    echo "assumptions: $closed of $expected headline theorems are closed" >&2
    echo "$output" >&2
    exit 1
fi
echo "assumptions: all $expected headline theorems closed"
