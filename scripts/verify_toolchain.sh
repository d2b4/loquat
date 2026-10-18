#!/usr/bin/env bash
# Check that the local OPAM switch holds exactly the pinned toolchain and
# that the standard library and Equations load. Exits non-zero on the
# first mismatch.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SWITCH_DIR="${OPAM_SWITCH:-$ROOT_DIR}"
case "$SWITCH_DIR" in
    /*) ;;
    *) SWITCH_DIR="$ROOT_DIR/$SWITCH_DIR" ;;
esac

fail() {
    echo "toolchain check failed: $*" >&2
    exit 1
}

command -v opam >/dev/null 2>&1 || fail "opam is not on PATH"
[ -d "$SWITCH_DIR/_opam" ] || fail "$SWITCH_DIR is not a local OPAM switch (run make setup)"

expected_packages=(
    "ocaml:5.2.1"
    "rocq-runtime:9.1.1"
    "rocq-core:9.1.1"
    "rocq-stdlib:9.1.0"
    "rocq-equations:1.3.1+9.1"
    "coq-lsp:0.2.5+9.1"
)

for entry in "${expected_packages[@]}"; do
    package="${entry%%:*}"
    expected="${entry#*:}"
    actual="$(
        opam list --switch="$SWITCH_DIR" --installed --short \
            --columns=version "$package"
    )"
    if [ "$actual" != "$expected" ]; then
        fail "$package must be $expected; found ${actual:-not installed}"
    fi
done

printf 'From Stdlib Require Import List Lia.\nFrom Equations Require Import Equations.\n' |
    opam exec --switch="$SWITCH_DIR" -- \
        rocq repl -quiet -batch >/dev/null

echo "Toolchain verified: $(opam exec --switch="$SWITCH_DIR" -- rocq --version | head -1), Stdlib 9.1.0, Equations 1.3.1+9.1, coq-lsp 0.2.5+9.1."
