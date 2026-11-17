#!/usr/bin/env bash
# Load every audit file (audit/*.v) and fail unless every Print
# Assumptions in them reports a closed theorem (standards: proofs.md).
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

if [ -d "${OPAM_SWITCH:-$ROOT_DIR}/_opam" ]; then
    run() { opam exec --switch="${OPAM_SWITCH:-$ROOT_DIR}" -- "$@"; }
else
    run() { "$@"; }
fi

# Each audit file's output is a dune target (audit/dune), rebuilt only
# when the audit file or a compiled theory changes; a file that fails to
# load fails the build.
targets=()
expected=0
for f in audit/*.v; do
    expected=$((expected + $(grep -c '^Print Assumptions ' "$f")))
    targets+=("${f%.v}.out")
done
# A failed eight-job build runs again with three jobs, as the Makefile's
# build target does: several workers of about 1.5 GB can fill a memory
# cap (owner request of 2026-11-16).
run dune build -j8 "${targets[@]}" || run dune build -j3 "${targets[@]}"
output=$(cd _build/default && cat "${targets[@]}")
closed=$(grep -c '^Closed under the global context$' <<<"$output" || true)

if [ "$closed" != "$expected" ]; then
    echo "assumptions: $closed of $expected headline theorems are closed" >&2
    echo "$output" >&2
    exit 1
fi
echo "assumptions: all $expected headline theorems closed"
