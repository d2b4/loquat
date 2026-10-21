# Prints "<row key> <property> <state>" for each cell of the tables of
# docs/system-map.md, for check_map.sh; keys as in map-notes.awk.
BEGIN { split("Spec Stab Safe Norm Cons Bound Dec", prop, " ") }
/^\| / {
    split($0, f, "|"); s = f[2]
    if (s ~ /^ (System|Column|---|Spec|Stab|Safe|Norm|Cons|Bound|Dec) $/) next
    if (match(s, /^ [A-Z][0-9A-Za-z-]*\./)) k = substr(s, 2, RLENGTH - 2)
    else if (match(s, /`[A-Za-z0-9_]+\/`/)) k = substr(s, RSTART + 1, RLENGTH - 3)
    else next
    for (i = 1; i <= 7; i++) {
        c = f[i + 2]; sub(/^ +/, "", c); split(c, w, /[ (]/)
        print k, prop[i], w[1]
    }
}
