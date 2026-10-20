# Reviewing

Coherence defects are fixed before other work
([selecting-work.md](selecting-work.md), item 1), but fixing them does
not find them. A review looks over one part of the collection for
defects and records what it finds as entries in the map's "Coherence
defects" section, for later batches to fix. Added by the owner's
decision of 2026-10-19.

## When a review is due

A review is due when five commits have landed on `main` since the last
commit whose subject begins `Review:`, counting from the commit that
added this file. `git log --format=%s` answers the question, so
nothing records the count. A review is not due while the map's
"Coherence defects" section has three or more open entries: those are
fixed first. So at most one batch in six is a review.

## What one review covers

One section of the [system map](../system-map.md), or, in section 6,
one system (D1, D2, D2-W, D3, D4 or D5) or the library `LibLogRel`:
the one whose last `Review:` commit naming it is oldest. One never
reviewed counts as oldest, and ties go in map order.

## How to look

Start from cheap signals, and read only what they point at:

- the line-count warnings of `scripts/check_standards.sh` for the
  files under review (`make verify` prints dozens);
- a declaration name, or a statement of the same shape, that appears
  in two files of one system, or in a system and in `LibLogRel`;
- files identical but for their imports across systems that the
  deduplication has not reached;
- declarations that nothing uses and that are not headline theorems;
- proofs much longer than their neighbours;
- backlog lines that name the part under review;
- a row's notes in the map over the limit of the map's "Notes" rule
  (about 15 lines), or listing lemmas or files.

List a module's statements instead of reading it, as in any batch.

## What counts as a finding

- A notion stated twice within one system.
- A file or lemma whose statement holds unchanged in several systems
  and that is not yet in a shared library.
- A lemma proved for a special case that a more general lemma already
  covers.
- A hypothesis or section variable that a file now present makes
  removable.
- Names or a split into files that break the standards, or a file over
  the line guideline that splits by subject.
- A map row whose notes break the map's "Notes" rule.
- A map cell whose state no longer matches its files, or a ledger row
  or backlog line that is stale.

Two systems stating a notion differently is not a finding: that is how
variants compare techniques ([`../vision.md`](../vision.md),
"Discovery over uniformity"). Nor is a style preference that gains
nothing.

## What a review produces

A review changes no `.v` file. Each finding becomes an entry in the
map's "Coherence defects" section, saying what is wrong, the files
involved, what fixing it gains, what builds on it (so that the cost of
waiting shows), and a fix sized to one batch. The commit's subject is
`Review: <section or system>`, and its body lists the findings, or
says that nothing was found. A review that finds nothing still counts.

## Fixing a finding

Findings are coherence defects, so item 1 of
[selecting-work.md](selecting-work.md) takes them first, one per
batch. A fix that refactors keeps every headline statement unchanged:
the audit files list them, so compare their statements before and
after, and check that the assumption audit still prints "Closed under
the global context" for each. The commit names any other statement
that changed, and why. The fix removes the finding's entry.
