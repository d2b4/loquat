# Reviewing

Coherence defects are fixed before other work
([selecting-work.md](selecting-work.md), item 1), but fixing them does
not find them. A review looks over one part of the collection for
defects and records what it finds as entries in the map's "Coherence
defects" section, for later batches to fix. Added by the owner's
decision of 2026-10-19.

## When a review is due

A review is due when enough commits have landed on `main` since the
last commit whose subject begins `Review:`: five, doubled once for
each review in the unbroken run of reviews, counting back from the
last, whose commit body says it found nothing. So after one empty
review the interval is ten, after two twenty, and a review with
findings brings it back to five (owner request of 2026-10-20, since
reviews on a fixed schedule kept finding nothing). `git log` answers
the question, so nothing records the count; a review that finds
nothing says `Findings: none.` in its body. A review is not due while
the map's "Coherence defects" section has three or more open entries:
those are fixed first.

## What one review covers

One section of the [system map](../system-map.md), or, in section 6,
one system (D1, D2, D2-W, D3, D4 or D5) or the library `LibLogRel`:
the one with the most commits touching its directories under
`theories/` since its last `Review:` commit
(`git log --oneline <that commit>..main -- <its directories> | wc -l`),
so that review follows the work (owner request of 2026-10-20). One
never reviewed comes first, and ties go in map order.

## How to look

Start from cheap signals, and read only what they point at:

- the line-count warnings of `scripts/check_standards.py` for the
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
- imports: each file under review imports exactly what it needs and
  nothing else (owner request of 2026-11-06). An import names a module
  whose declarations, notations, instances, hints or tactics the file
  uses. To test one, compile a copy of the file outside the repository
  against the built tree with that import removed, one at a time, since
  several imports often re-export the same thing; then rebuild, since a
  file above may have relied on a module loaded only through the import
  removed, and such a file gets the import itself. A `Require Export`
  serves the files that import it, so it is judged by them, not by this
  test. A file that declares a notation keeps the import of its
  `Reserved Notation`, even if it compiles without it: the notation then
  gets default levels, and the files above it stop parsing. No script
  checks this; it takes a compile to tell.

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
- An import that a file does not need, where removing it spares the
  file modules it loads by no other route; the fix takes the import out.
- A map row whose notes break the map's "Notes" rule.
- A map cell whose state no longer matches its files, or a ledger row
  or backlog line that is stale.
  A stale derivable reference (a header naming its importers or
  re-exporters, a hand-kept count, a list of paths the tree
  determines) is not a finding: the review deletes it in its own
  commit, and a review whose only such finding that was counts as
  empty (owner decision of 2026-11-19, [decisions.md](decisions.md)).
- A citation that overstates its formal statement: a header or comment
  citing a numbered result of a paper, book or development, where the
  statement proved is not that result and the difference is not named
  (an added hypothesis, or a proof step taken as one; a weaker
  conclusion; a special case; one step of a proof), or a map cell
  counting the result as present beyond what is proved. Read the cited
  statement in the source, not from memory (owner request of
  2026-11-07).

Two systems stating a notion differently is not a finding: that is how
variants compare techniques ([`../vision.md`](../vision.md),
"Discovery over uniformity"). Nor is a style preference that gains
nothing.

## What a review produces

A review changes no `.v` file, except to delete a stale derivable
reference, as above. Each finding becomes an entry in the
map's "Coherence defects" section, saying what is wrong, the files
involved, what fixing it gains, what builds on it (so that the cost of
waiting shows), and a fix sized to one batch. The commit's subject is
`Review: <section or system>`, and its body lists the findings, or
says `Findings: none.` A review that finds nothing still counts, and
doubles the interval before the next.

Each review also consolidates one section of
[pitfalls.md](pitfalls.md), the one consolidated longest ago: it merges
entries that describe the same trap into one, starts each entry with the
tactic or command and the exact error text, then the fix and one date,
drops a tail naming where a trap was first met unless the fix depends on
it, removes entries for tool problems that no longer occur, and splits a
section over about 300 lines by subject. Whether two entries describe one
trap takes judgment, so no script checks it. The commit message names the
section consolidated, so `git log` answers which comes next (owner request
of 2026-11-05).

## Fixing a finding

Findings are coherence defects, so item 1 of
[selecting-work.md](selecting-work.md) takes them first, one per
batch. A fix that refactors keeps every headline statement unchanged:
the audit files list them, so compare their statements before and
after, and check that the assumption audit still prints "Closed under
the global context" for each. The commit names any other statement
that changed, and why. The fix removes the finding's entry.

A fix for a duplicate or a wrong cell does not stop at the part
reviewed: it greps every sibling (in section 6, D1, D2, D2-W, D3, D4,
D5 and `LibLogRel`; elsewhere, the rows of the section and the
libraries they import) for the same defect and fixes every instance in
the same batch, so that the next review does not find the sibling's
copy (owner request of 2026-10-20). If the entries of "Coherence
defects" are numbered, a number is never reused or changed, and the
commit subject of a fix cites the number it fixes.
