# Prints "<name>\t<file>" for each declaration in the .v files given, the
# name qualified by the modules around it (sections do not qualify).
# Used by check_standards.sh for the duplicate check
# (standards: systems-and-layers.md). Lines inside comments that open
# on a line of their own are skipped.
FNR == 1 { depth = 0; incomment = 0 }
{
    line = $0
    if (incomment) { if (line ~ /\*\)/) incomment = 0; next }
    if (line ~ /^[[:space:]]*\(\*/ && line !~ /\*\)/) { incomment = 1; next }
    if (match(line, /^[[:space:]]*Module[[:space:]]+(Type[[:space:]]+)?((Import|Export)[[:space:]]+)?[^[:space:]:({.]+/)) {
        if (line ~ /:=/) next
        n = split(substr(line, RSTART, RLENGTH), w, /[[:space:]]+/)
        stack[++depth] = "M:" w[n]; next
    }
    if (match(line, /^[[:space:]]*Section[[:space:]]+[^[:space:].]+/)) {
        stack[++depth] = "S:"; next
    }
    if (line ~ /^[[:space:]]*End[[:space:]]+[^[:space:].]+[[:space:]]*\./) { if (depth > 0) depth--; next }
    if (match(line, /^[[:space:]]*(Lemma|Theorem|Corollary|Proposition|Fact|Remark|Definition|Fixpoint|CoFixpoint|Inductive|CoInductive|Variant|Record|Structure|Class|Instance|Program[[:space:]]+(Definition|Fixpoint|Lemma)|Equations\??)[[:space:]]+[^[:space:]:({@`.]+/)) {
        n = split(substr(line, RSTART, RLENGTH), w, /[[:space:]]+/)
        name = w[n]
        if (name == "Derive") next
        q = ""
        for (i = 1; i <= depth; i++) if (stack[i] ~ /^M:/) q = q substr(stack[i], 3) "."
        print q name "\t" FILENAME
    }
}
