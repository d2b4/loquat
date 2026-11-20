# Reviewing

Fixing coherence defects does not find them. A review looks over one
part of the collection for defects and records what it finds as
entries in the map's "Coherence defects" section, for later batches to
fix. Read this file when [selecting-work.md](selecting-work.md) says a
review is due.

## When a review is due

A review is due when enough commits have landed on `main` since the
last commit whose subject begins `Review:`: five, doubled once for
each review in the unbroken run of reviews, counting back from the
last, whose commit body says it found nothing. So after one empty
review the interval is ten, after two twenty, and a review with
findings brings it back to five (owner, 2026-10-20). Reviews on a
fixed schedule kept finding nothing, so the interval follows the
findings. `git log` answers the question, so nothing records the
count; a review that finds nothing says `Findings: none.` in its body.

Two kinds of commit are counted otherwise (owner, 2026-11-20). A
commit whose subject begins "Decision:" records an owner's message and
is not counted. The commits of one mechanical change
([mechanical-changes.md](mechanical-changes.md)) count as one, so that
its batches do not bring reviews of files it did not change.

A review is not due while the map's "Coherence defects" section has
three or more open entries: those are fixed first.

## What one review covers

One section of the [system map](../system-map.md), or, in section 6,
one system (D1, D2, D2-W, D3, D4 or D5) or the library `LibLogRel`,
or the certificates: `Certificates/` and `LibCert/`, which state the
map's cells for every section and so belong to none. Its review reads
a certificate against the cell it states and the theorem it cites.
Take the one with the most commits touching its directories under
`theories/` since its last `Review:` commit
(`git log --oneline <that commit>..main -- <its directories> | wc -l`),
so that review follows the work (owner, 2026-10-20). One never reviewed comes first, and
ties go in map order.

## How to look

Start from cheap signals, and read only what they point at. List a
module's statements instead of reading it, as in any batch.

- The line-count warnings of `scripts/check_standards.py` for the
  files under review (`make verify` prints dozens).
- A declaration name, or a statement of the same shape, that appears
  in two files of one system, or in a system and in `LibLogRel`.
- Files identical but for their imports across systems that the
  deduplication has not reached.
- Declarations that nothing uses and that are not headline theorems.
- Proofs much longer than their neighbours.
- Backlog lines that name the part under review.
- A row's notes in the map over the limit of the map's "Notes" rule,
  or listing lemmas or files.
- Imports: each file under review imports exactly what it needs and
  nothing else (owner, 2026-11-06; "Testing an import", below).
- Every `boundary:` line that `scripts/near-copy-pairs.txt` gained
  since the last review, whatever its section (owner's recommendations
  of 2026-11-16, item 10): `git log -p` on that file since the last
  `Review:` commit lists them.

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
  file modules it loads by no other route. The fix takes the import
  out.
- A `boundary:` line whose reason every copy could give, and which so
  says nothing of why this pair cannot share a library file.
- A map row whose notes break the map's "Notes" rule.
- A map cell whose state no longer matches its files, or a ledger row
  or backlog line that is stale.
- A citation that overstates its formal statement: a header or comment
  citing a numbered result of a paper, book or development, where the
  statement proved is not that result and the difference is not named
  (an added hypothesis, or a proof step taken as one; a weaker
  conclusion; a special case; one step of a proof), or a map cell
  counting the result as present beyond what is proved. Read the cited
  statement in the source, not from memory. A reader trusts a cited
  theorem number, so an overstated one misleads more than a missing
  one.

These are not findings:

- Two systems stating a notion differently. That is how variants
  compare techniques ([`../vision.md`](../vision.md), "Discovery over
  uniformity").
- A style preference that gains nothing.
- A stale derivable reference: a header naming its importers or
  re-exporters, a hand-kept count, a list of paths the tree
  determines. The review deletes it in its own commit, and a review
  that finds nothing else counts as empty (owner, 2026-11-19). Raising
  a defect for each would spend a batch on what a later edit removes
  anyway ([`../standards/file-layout.md`](../standards/file-layout.md),
  "A file states facts about itself").

## Testing an import

An import names a module whose declarations, notations, instances,
hints or tactics the file uses. No script checks this; it takes a
compile to tell.

- Compile a copy of the file outside the repository against the built
  tree with that import removed, one import at a time, since several
  imports often re-export the same thing. A file that compiles without
  an import may still use declarations loaded through another import;
  it is a finding only under the criterion in "What counts as a
  finding" above.
- When the fix removes the import, rebuild: a file above may have
  relied on a module loaded only through the import removed, and such a
  file gets the import itself.
- A `Require Export` serves the files that import it, so it is judged
  by them, not by this test.
- A file that declares a notation keeps the import of its `Reserved
  Notation`, even if it compiles without it: the notation then gets
  default levels, and the files above it stop parsing.

## What a review produces

A review changes no `.v` file, except to delete a stale derivable
reference. Each finding becomes an entry in the map's "Coherence
defects" section, saying what is wrong, the files involved, what
fixing it gains, what builds on it (so that the cost of waiting
shows), and a fix sized to one batch. The commit's subject is
`Review: <section or system>`, and its body lists the findings, or
says `Findings: none.` A review that finds nothing still counts, and
doubles the interval before the next.

Each review also consolidates one section of
[pitfalls.md](pitfalls.md), the one consolidated longest ago, so that
the file stays searchable as it grows:

- it merges entries that describe the same trap into one;
- it starts each entry with the tactic or command and the exact error
  text, then the fix and one date;
- it drops a tail naming where a trap was first met unless the fix
  depends on it;
- it removes entries for tool problems that no longer occur;
- it splits a section over about 300 lines by subject, and updates the
  index at the head of the file.

Whether two entries describe one trap takes judgment, so no script
checks it. The commit message names the section consolidated, so
`git log` answers which comes next.

## Fixing a finding

Findings are coherence defects, so "The order" takes them before the
slots. A finding whose fix fills a batch has a batch of its own; the
small findings of one review share one fix batch, whose commit cites
each, because a batch apiece for fixes of a few lines spends more on
planning and verifying than on the fixes (owner, 2026-11-20). A
finding is small when its fix changes at most three files and about 40
lines. A fix
that refactors keeps every headline statement unchanged:
the audit files list them, so compare their statements before and
after, and check that the assumption audit still prints "Closed under
the global context" for each. A statement is unchanged when the closed
statement that `About` prints is: a section variable or instance it
gains or loses changes it, even when its text in the file is the same.
The commit names any other statement that changed, and why. The fix
removes the finding's entry.

A review that records a finding of a kind an earlier review also
recorded says so in its entry, and the batch that fixes that entry also
updates the guidelines or the checks to stop the third
([README.md](README.md), "How the guidelines change").

A fix for a duplicate or a wrong cell does not stop at the part
reviewed. It greps every sibling for the same defect (in section 6,
D1, D2, D2-W, D3, D4, D5 and `LibLogRel`; elsewhere, the rows of the
section and the libraries they import) and fixes every instance in the
same batch, so that the next review does not find the sibling's copy
(owner, 2026-10-20).
If the entries of "Coherence defects" are numbered, a number is never
reused or changed, and the commit subject of a fix cites the number it
fixes.
