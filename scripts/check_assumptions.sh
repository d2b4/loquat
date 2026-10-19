#!/usr/bin/env bash
# Compile every audit file (audit/*.v) and fail unless every Print
# Assumptions in them reports a closed theorem (standards: proofs.md). Run
# after the build, so the theories they import are compiled under _build.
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
# Compile copies in a temporary directory: dune refuses to build while a
# .vo or .glob sits beside a source.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in audit/*.v; do
    expected=$((expected + $(grep -c '^Print Assumptions ' "$f")))
    cp "$f" "$tmp/"
    output+=$(run rocq compile -R "$ROOT_DIR/_build/default/theories" Loquat \
        -R "$tmp" Loquat.Audit "$tmp/$(basename "$f")" 2>&1)
    output+=$'\n'
done
closed=$(grep -c '^Closed under the global context$' <<<"$output" || true)

if [ "$closed" != "$expected" ]; then
    echo "assumptions: $closed of $expected headline theorems are closed" >&2
    echo "$output" >&2
    exit 1
fi
echo "assumptions: all $expected headline theorems closed"
