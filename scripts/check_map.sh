#!/usr/bin/env bash
# Mechanical checks of docs/system-map.md against its own rules and the
# audit files. Exits non-zero if any rule fails, after reporting them
# all. Added by the owner's request of 2026-10-20 (backlog).
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

MAP=docs/system-map.md
CELLS=audit/cells.txt
# The map's "Notes" rule: a row's notes stay within this many lines.
MAX_NOTE_LINES=15
# Rows built from another row's files, each with the row it follows.
# A warning names a cell of the base row that is ahead of the row's.
INHERITS=("D4 D3" "D5 D3")

status=0
report() { echo "map: $*" >&2; status=1; }
warn() { echo "map: warning: $*" >&2; }

# Notes rule (system-map.md, "Notes").
while read -r key n; do
    [ "$n" -le "$MAX_NOTE_LINES" ] ||
        report "row $key has $n lines of notes (limit $MAX_NOTE_LINES)"
done < <(awk -f scripts/map-notes.awk "$MAP")

# Every present cell but Spec names audit entries that exist
# (system-map.md, "States"), and every line of the cells file names a
# present or partial cell.
declare -A STATE=()
while read -r key prop state; do
    STATE["$key $prop"]=$state
done < <(awk -f scripts/map-cells.awk "$MAP")
mapfile -t AUDITED < <(sed -nE 's/^Print Assumptions ([^ ]+)\.$/\1/p' audit/*.v | sort -u)
declare -A IN_AUDIT=()
for e in "${AUDITED[@]}"; do IN_AUDIT["$e"]=1; done
declare -A NAMED=()
while read -r key prop entries; do
    cell="$key $prop"
    case "${STATE[$cell]:-missing}" in
        present|partial) NAMED["$cell"]=1 ;;
        missing) report "$CELLS names $cell, which the map does not have" ;;
        *) report "$CELLS names $cell, which the map says is ${STATE[$cell]}" ;;
    esac
    [ -n "$entries" ] || report "$CELLS names $cell without an audit entry"
    for e in $entries; do
        [ -n "${IN_AUDIT[$e]+set}" ] || report "$CELLS names $e for $cell, which no audit file prints"
    done
done < <(grep -vE '^(#|$)' "$CELLS")
for cell in "${!STATE[@]}"; do
    [ "${STATE[$cell]}" = present ] || continue
    case "$cell" in *" Spec") continue ;; esac
    [ -n "${NAMED[$cell]+set}" ] || report "$cell is present, but $CELLS names no audit entry for it"
done

# Inheriting rows (warnings only).
rank() { case "$1" in present) echo 2 ;; partial) echo 1 ;; *) echo 0 ;; esac; }
for pair in "${INHERITS[@]}"; do
    read -r row base <<<"$pair"
    for prop in Spec Stab Safe Norm Cons Bound Dec; do
        b=${STATE["$base $prop"]:-absent}; r=${STATE["$row $prop"]:-absent}
        [ "$r" = n/a ] || [ "$(rank "$b")" -le "$(rank "$r")" ] ||
            warn "$row's $prop is $r, behind $base's ($b), which $row is built from"
    done
done

if [ "$status" = 0 ]; then
    echo "map: ${#STATE[@]} cells checked, no violations"
fi
exit $status
