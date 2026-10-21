# Prints "<row key> <note lines>" for each row of docs/system-map.md,
# for check_map.sh. A row's key is its ID (`D3`, `C1b-SNe`) or, without
# one, the directory its System cell names. A note bullet belongs to
# the row it starts by naming (the longest key that matches); to the
# row of the bullet before when it starts "Its"; to the first, second,
# ... row of its section when it starts "In the first row" or "The
# second row"; and, in a section with one row, to that row when it
# starts "The row". Other bullets are the section's.
function flush() {
    if (blines == 0) return
    t = btext; sub(/^- /, "", t); gsub(/`/, "", t)
    owner = ""
    if (t ~ /^Its[^A-Za-z]/) owner = last
    else if (t ~ /^The row[^A-Za-z]/ && nsec == 1) owner = order[n]
    else if (match(t, /^(In the|The) (first|second|third|fourth) row/)) {
        split("first second third fourth", ord, " ")
        for (j = 1; j <= 4; j++) if (index(t, ord[j] " row")) owner = order[n - nsec + j]
    }
    else {
        best = ""
        for (k in keys) if (index(t, k) == 1 && length(k) > length(best)) {
            c = substr(t, length(k) + 1, 1)
            if (c !~ /[A-Za-z0-9_-]/) best = k
        }
        owner = best
    }
    if (owner != "") { lines[owner] += blines; last = owner }
    blines = 0
}
/^## / { flush(); delete keys; last = ""; nsec = 0; next }
/^\| / {
    flush()
    split($0, f, "|"); s = f[2]
    if (s ~ /^ (System|Column|---|Spec|Stab|Safe|Norm|Cons|Bound|Dec) $/) next
    if (match(s, /^ [A-Z][0-9A-Za-z-]*\./)) k = substr(s, 2, RLENGTH - 2)
    else if (match(s, /`[A-Za-z0-9_]+\/`/)) k = substr(s, RSTART + 1, RLENGTH - 3)
    else next
    keys[k] = 1; order[++n] = k; nsec++; next
}
/^- / { flush(); btext = $0; blines = 1; next }
/^  / && blines > 0 { blines++; next }
{ flush() }
END { flush(); for (i = 1; i <= n; i++) printf "%s %d\n", order[i], lines[order[i]] }
