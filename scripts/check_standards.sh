#!/usr/bin/env bash
# Mechanical checks for docs/standards/. Each rule names the standard it
# enforces. Exits non-zero if any rule fails, after reporting them all.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

MAX_LINES=250
# License names a file header may declare (standards: licensing.md).
LICENSE_ALLOWED='MIT|Apache-2\.0'
# Systems, libraries and translations, and the other directories each
# may import (standards: systems-and-layers.md). Every directory under
# theories/ must appear.
declare -A SYSTEM_IMPORTS=(
    [STLC]="LibSteps LibRen"
    [SystemT]="LibSteps LibRen"
    [STLC_Intrinsic]="LibSteps"
    [STLC_Scoped]="LibSteps"
    [STLC_NbE]="STLC"
    [SystemF]="LibSteps LibRen"
    [Linear]="LibRen"
    [Graded]="LibSteps LibGrades LibRen"
    [Fuzz]="LibSteps LibGrades LibRen"
    [NumFuzz]="Fuzz LibSteps LibGrades LibRen"
    [Cost]="LibSteps LibRen"
    [AARA]="LibRen"
    [Session]="LibSteps LibRen"
    [LibSteps]=""
    [LibGrades]=""
    [LibRen]=""
    [LibLogRel]=""
    [MLTT]="LibLogRel"
    [MLTTSigmaId]="LibLogRel"
    [MLTTUniverses]="LibLogRel"
    [MLTTUnivalence]="MLTTUniverses"
    [MLTTTarget]="LibLogRel"
    [MLTTSigmaId_WeakJ]="LibLogRel"
    [MLTTSigmaId_WeakJ_to_MLTTSigmaId]="MLTTSigmaId_WeakJ MLTTSigmaId LibLogRel"
    [CartesianInterval]=""
    [CartesianPaths]="CartesianInterval LibRen"
    [CartesianPaths_SNe]="CartesianPaths CartesianInterval"
)

status=0
report() { echo "standards: $*" >&2; status=1; }
# A warning is printed but does not fail the check.
warn() { echo "standards: warning: $*" >&2; }

mapfile -t VFILES < <(find theories audit -name '*.v' | sort)

for f in "${VFILES[@]}"; do
    # Top-level docstring on line 1 (file-layout.md).
    head -1 "$f" | grep -q '^(\*\*' || report "$f does not start with a (** ... *) docstring"

    # File size guideline, a warning only (file-layout.md).
    lines=$(wc -l < "$f")
    [ "$lines" -le "$MAX_LINES" ] || warn "$f has $lines lines (guideline $MAX_LINES; split by subject, never compress)"

    # Header fields (file-layout.md).
    hdr_end=$(grep -n -m1 '\*)' "$f" | cut -d: -f1 || true)
    header=$(head -n "${hdr_end:-0}" "$f")
    for field in Source System Dependencies; do
        grep -qE "(^|[[:space:].])$field:" <<<"$header" || report "$f header has no '$field:' field"
    done
    grep -qE "^ *License: ($LICENSE_ALLOWED)" <<<"$header" ||
        report "$f header has no 'License:' line naming one of: $LICENSE_ALLOWED"

    # Apache-2.0 files name an existing notice and say what changed (licensing.md).
    if grep -qE '^ *License: Apache-2\.0' <<<"$header"; then
        notice=$(grep -oE 'docs/sources/licenses/[A-Za-z0-9._-]+' <<<"$header" | head -n 1 || true)
        notice=${notice%.}
        { [ -n "$notice" ] && [ -f "$notice" ]; } ||
            report "$f is Apache-2.0 but its header names no existing notice in docs/sources/licenses/"
        grep -qE '^ *Changes:' <<<"$header" ||
            report "$f is Apache-2.0 but its header has no 'Changes:' line"
    fi

    # No axioms or parameters in theories/ (proofs.md).
    case "$f" in
        theories/*)
            grep -qE '^ *(Axiom|Axioms|Parameter|Parameters|Conjecture) ' "$f" &&
                report "$f declares an axiom or parameter"
            ;;
    esac

    # Admitted only with the stuck marker (proofs.md).
    if grep -q 'Admitted\.' "$f" && ! grep -q 'TODO: stuck' "$f"; then
        report "$f uses Admitted without a 'TODO: stuck' marker"
    fi

    # No trailing whitespace or tabs (file-layout.md).
    grep -qE '[[:space:]]+$' "$f" && report "$f has trailing whitespace"
    grep -q $'\t' "$f" && report "$f contains a tab"
done

# Import table (systems-and-layers.md): a directory imports only itself
# and the directories its row lists. A library (prefix Lib) lists only
# libraries, and no row lists a translation (infix _to_).
for sys in "${!SYSTEM_IMPORTS[@]}"; do
    for other in ${SYSTEM_IMPORTS[$sys]}; do
        case "$other" in *_to_*) report "row $sys lists the translation $other" ;; esac
        case "$sys" in Lib*) case "$other" in Lib*) ;; *) report "library $sys lists $other, which is not a library" ;; esac ;; esac
    done
done
for dir in theories/*/; do
    sys=$(basename "$dir")
    [ -n "${SYSTEM_IMPORTS[$sys]+set}" ] || { report "theories/$sys has no row in SYSTEM_IMPORTS"; continue; }
    while IFS= read -r line; do
        [ -n "$line" ] || continue
        file=${line%%:*}
        other=$(sed -E 's/.*From Loquat\.([A-Za-z0-9_]+).*/\1/' <<<"$line")
        [ "$other" = "$sys" ] || [[ " ${SYSTEM_IMPORTS[$sys]} " == *" $other "* ]] ||
            report "$file (system $sys) imports from Loquat.$other"
    done < <(grep -rnE 'From Loquat\.' "$dir" || true)
done

# Every adapted source's notice exists (licensing.md).
while IFS= read -r n; do
    [ -f "docs/sources/licenses/$n" ] || report "NOTICE names docs/sources/licenses/$n, which is missing"
done < <(grep -oE 'docs/sources/licenses/[^ ,;)]+' NOTICE | sed 's|docs/sources/licenses/||' || true)

if [ "$status" = 0 ]; then
    echo "standards: ${#VFILES[@]} files checked, no violations"
fi
exit $status
