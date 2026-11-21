# Review checklist

Before a commit to `main`. `make verify` enforces the mechanical
rules, so nobody checks those by hand. The lists below are what only
the author can check, and are where a batch goes wrong unseen.

## What `make verify` checks

`make verify` exits 0. It runs the toolchain pin check, the full
build, `scripts/check_standards.py`, `scripts/check_map.py`, the
checks' own fixtures, the search skill's tests and the assumption
audit. The scripts fail on a missing header field or ledger row, an
axiom or an unmarked `Admitted`, a `Defined.` without its comment, an
import outside the import table, a duplicate or copied file or a
top-level lemma stated twice in one system that no list file holds, a
plan line that says a part landed, a map row over
the notes limit, a `present` cell without its audit entries and
certificates, a library path in the map's features table that the
tree does not have, and a headline theorem that depends on an axiom.

## Every batch

- Each new or changed `.v` file's header credits the work it follows
  or adapts and names its system, and its row under
  `docs/sources/ledger/`, which `scripts/gen_ledger.py` writes from
  the header, is regenerated. A batch that adds a part following
  another file (a system's module in a certificate file, a lemma moved
  in) reads the header's `Source:` too and adds that file to it; a
  sentence there about a cell's state is checked against the map.
- Each new or changed `.v` file imports exactly what it needs and
  nothing else: each import names a module whose declarations,
  notations, instances, hints or tactics it uses. When in doubt,
  remove the import and compile. A new file, or a new rung's copy of a
  file, starts from the imports it fails without, not from a sibling's
  list.
- Each new or changed `.v` file whose header or comments cite a
  numbered result (a theorem, lemma, proposition, corollary, remark or
  definition of a paper, book or development such as LogRel-Coq)
  states the same result, or names each difference: an added
  hypothesis, or a proof step taken as one; a weaker conclusion; a
  special case; one step of a proof. The cited statement is read in
  the source, not recalled, and the map cell's state covers only what
  the formal statement proves (owner, 2026-11-07).
- Each changed file states facts about itself: the change removes its
  derivable cross-references (importers, re-exporters, where else its
  content lives) and hand-kept counts, and adds none
  (`../standards/file-layout.md`; owner, 2026-11-19).
- Each new judgment has an `Example`.
- Each new headline theorem is in its audit file, and a cell that
  becomes `present` has its line in `audit/cells.txt`
  ([writing-workflow.md](writing-workflow.md), step 8).
- Each `Admitted` stub has a backlog line saying what was tried, and
  at most one file of the batch has one.
- The change updates the states of the map cells it fills. It changes
  a note only when what the note says about a cell changed, and adds
  no lemma or file lists (the map's "Notes" rule).
- A variant that reaches the properties of the system it is compared
  with has its experiment note in `docs/experiments/`.
- An adapted file's source has passed the license gate.
- The backlog lines that the change resolves are removed, a plan part
  that landed has lost its bullet, and no line anywhere says what
  landed ([README.md](README.md), "Where things go").
- A change that alters whether queued work can start (a budget spent,
  a block lifted) updates every backlog line that says it can or cannot.
- The final message lists, before the STOP line, the decisions made
  under rule 3 and the backlog lines the batch removed, or says
  "Rule-3 decisions: none." and "Backlog lines removed: none."

## A new file, system or feature

The rules are in `../standards/systems-and-layers.md`, "No copies";
the scripts hold the lists. These are the parts a script cannot check.

- The plan names where the file's lemmas live, a library or the
  system's own directory, and why
  ([writing-workflow.md](writing-workflow.md), step 2).
- A change to a library file (under a `Lib*` directory, or C1a's
  `CartesianInterval/`) states in its commit message how many files
  import it, directly or through others, as
  `python3 scripts/importers.py <file>` counts them, so that the
  reach of a library edit is seen without a build (owner recommendation
  of 2026-11-16, item 9). No build runs only to measure it
  (`../standards/foundation-and-build.md`).
- A new definition over a system's terms (an iterated former, an
  operation on terms) is not one that a library its `Syntax/All.v`
  exports already gives: search for it by name and by shape (the
  `rocq-search` skill) before stating it, since a local definition
  silently shadows the library's.
- A feature that a second system now needs with the same statements
  has moved into a library, and a feature with one user names no other
  feature's constructors outside an interaction module.
- A new line of `scripts/near-copy-pairs.txt` matches the batch's
  plan: the plan names the library file the copy waits on, or records
  a boundary after a library attempt of at most two batches, with that
  attempt's result.
- A new cubical file outside normalization and gluing that copies a
  file of another rung takes route (b) of `../plans/cubical-reuse.md`
  when it is identical, and otherwise its plan says what in its
  proofs changes. Importing its own rung's modules is no reason.
- A new `identical` line of `scripts/duplicate-exceptions.txt` for a
  pair with no cubical file names, in its reason, the owner's decision
  that allows the copy, and the batch adds the pair to
  `scripts/duplicate-exceptions-other.txt`. A rename of both files of
  a listed pair needs no decision under the conditions the standard
  gives.

## A review or a fix

- A `Review:` commit changes no `.v` file but to delete a stale
  derivable reference, and each of its findings has an entry in the
  map's "Coherence defects" section ([reviewing.md](reviewing.md)).
- A commit that fixes a finding removes its entry, and names the
  statements it changed besides the headline ones, which stay
  unchanged as `About` prints them ([reviewing.md](reviewing.md),
  "Fixing a finding").
