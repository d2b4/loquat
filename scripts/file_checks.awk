# The per-file checks of check_standards.sh, in one pass over the .v
# files given, so that the check spawns no process per file (owner
# request of 2026-10-20, for a fast make verify). Prints one line per
# finding: "E\t<message>" for a violation, "W\t<message>" for a
# warning, and "I\t<file>\t<copy>" when <copy>, under theories/, has
# the same body as the earlier <file> apart from header and imports.
# Needs gawk (BEGINFILE, ENDFILE, RT). Reads MAX_LINES and
# LICENSE_ALLOWED from the environment, since -v would expand the
# backslashes of the licence pattern.

BEGINFILE {
    hdr_end = 0; header_n = 0; body = ""; in_hdr = 0
    has_admitted = 0; has_stuck = 0; bad_defined = 0
    axiom = 0; trailing = 0; tab = 0; first_ok = 0
}

{
    # Top-level docstring on line 1 (file-layout.md).
    if (FNR == 1 && /^\(\*\*/) first_ok = 1

    # The header runs to the first line that closes a comment.
    if (!hdr_end) { header[++header_n] = $0; if (/\*\)/) hdr_end = FNR }

    if (FILENAME ~ /^theories\// && /^ *(Axiom|Axioms|Parameter|Parameters|Conjecture) /) axiom = 1
    if (index($0, "Admitted.")) has_admitted = 1
    if (index($0, "TODO: stuck")) has_stuck = 1
    rest = $0
    while ((i = index(rest, "Defined.")) > 0) {
        rest = substr(rest, i + 8)
        if (rest !~ /^ +\(\*/) bad_defined = 1
    }
    if (/[[:space:]]+$/) trailing = 1
    if (index($0, "\t")) tab = 1

    # The body, for the copy check: no header, imports or blank lines.
    if (FNR == 1 && /^\(\*\*/) in_hdr = 1
    if (in_hdr) { if (/\*\)/) in_hdr = 0; next }
    if (/^(From|Require|Import|Export)[[:space:]]/ || /^[[:space:]]*$/) next
    body = body $0 "\n"
}

ENDFILE {
    f = FILENAME
    if (!first_ok) print "E\t" f " does not start with a (** ... *) docstring"

    # File size guideline, a warning only (file-layout.md); as wc -l, a
    # last line without a newline is not counted.
    lines = (FNR > 0 && RT == "") ? FNR - 1 : FNR
    if (lines > ENVIRON["MAX_LINES"] + 0)
        print "W\t" f " has " lines " lines (guideline " ENVIRON["MAX_LINES"] "; split by subject, never compress)"

    # Header fields (file-layout.md).
    if (!hdr_end) header_n = 0
    split("Source System Dependencies", fields, " ")
    for (k = 1; k <= 3; k++) {
        found = 0
        for (j = 1; j <= header_n; j++)
            if (header[j] ~ ("(^|[[:space:].])" fields[k] ":")) found = 1
        if (!found) print "E\t" f " header has no '" fields[k] ":' field"
    }
    lic = 0; apache = 0; changes = 0; notice = ""
    for (j = 1; j <= header_n; j++) {
        if (header[j] ~ ("^ *License: (" ENVIRON["LICENSE_ALLOWED"] ")")) lic = 1
        if (header[j] ~ /^ *License: Apache-2\.0/) apache = 1
        if (header[j] ~ /^ *Changes:/) changes = 1
        if (notice == "" && match(header[j], /docs\/sources\/licenses\/[A-Za-z0-9._-]+/))
            notice = substr(header[j], RSTART, RLENGTH)
    }
    if (!lic) print "E\t" f " header has no 'License:' line naming one of: " ENVIRON["LICENSE_ALLOWED"]

    # Apache-2.0 files name an existing notice and say what changed (licensing.md).
    if (apache) {
        sub(/\.$/, "", notice)
        exists = 0
        if (notice != "" && (getline dummy < notice) >= 0) { exists = 1; close(notice) }
        if (!exists)
            print "E\t" f " is Apache-2.0 but its header names no existing notice in docs/sources/licenses/"
        if (!changes) print "E\t" f " is Apache-2.0 but its header has no 'Changes:' line"
    }

    # No axioms or parameters in theories/ (proofs.md).
    if (axiom) print "E\t" f " declares an axiom or parameter"
    # Admitted only with the stuck marker (proofs.md).
    if (has_admitted && !has_stuck) print "E\t" f " uses Admitted without a 'TODO: stuck' marker"
    # Every Defined says on its line why it stays transparent (proofs.md).
    if (bad_defined) print "E\t" f " has a Defined. with no comment after it on its line"
    # No trailing whitespace or tabs (file-layout.md).
    if (trailing) print "E\t" f " has trailing whitespace"
    if (tab) print "E\t" f " contains a tab"

    # Copies (systems-and-layers.md); a file with no body only re-exports.
    if (f ~ /^theories\// && body != "") {
        if (body in body_of) print "I\t" body_of[body] "\t" f
        else body_of[body] = f
    }
    delete header
}
