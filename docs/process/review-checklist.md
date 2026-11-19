# Review checklist

Before a commit to `main`:

- `make verify` exits 0: toolchain pins, full build, standards script,
  assumption audit.
- Each new or changed `.v` file's header credits the work it follows
  or adapts, names its system, and matches its ledger
  row, in its system's file under `docs/sources/ledger/`.
- Each new or changed `.v` file imports exactly what it needs and
  nothing else: each import names a module whose declarations,
  notations, instances, hints or tactics it uses (owner request of
  2026-11-06). When in doubt, remove the import and compile. A new file,
  or a new rung's copy of a file, starts from the imports it fails
  without, not from a sibling's list.
- A new cubical file outside normalization and gluing that copies a file
  of another rung, identically or as a near-copy (80% or more of its
  lines unchanged), is either taken through route (b) of
  `../plans/cubical-reuse.md` or its plan says what in its proofs
  changes (a near-copy also in its line in `scripts/near-copies.txt`);
  importing its own rung's modules is no reason (owner decision of
  2026-11-13, `../standards/systems-and-layers.md`).
- A feature that a second system now needs with the same statements
  has moved into a library, and a feature with one user names no other
  feature's constructors outside an interaction module (owner
  recommendations of 2026-11-16, item 7,
  `../standards/systems-and-layers.md`).
- A new near-copy pair, of any system or name, in
  `scripts/near-copy-pairs.txt`: the batch's plan names the library
  file it waits on, or records a boundary after a library attempt of at
  most two batches with that attempt's result (owner decision of
  2026-11-16, `../standards/systems-and-layers.md`).
- A new `identical` line of `scripts/duplicate-exceptions.txt` for a
  pair with no cubical file names, in its reason, the owner's decision
  that allows the copy, and its batch adds the pair to
  `scripts/duplicate-exceptions-other.txt` (owner decision of
  2026-11-13, `../standards/systems-and-layers.md`).
- Each new or changed `.v` file whose header or comments cite a
  numbered result (a theorem, lemma, proposition, corollary, remark or
  definition of a paper, book or development such as LogRel-Coq)
  states the same result, or names each difference: an added
  hypothesis, or a proof step taken as one; a weaker conclusion; a
  special case; one step of a proof. The cited statement is read in
  the source, not recalled, and the map cell's state covers only what
  the formal statement proves (owner request of 2026-11-07).
- Each new judgment has an `Example`.
- Each new headline theorem is in its audit file (`audit/Assumptions.v`,
  `audit/Dependent.v`, `audit/DependentDec.v` or `audit/Cubical.v`).
- No `Admitted` without the `TODO: stuck` marker and a backlog line.
- Backlog lines that the change resolves are removed, and the
  backlog holds only open work: decisions go in `decisions.md`, plans
  of more than a few parts under `docs/plans/` (deleted with their
  last part), pitfalls in `pitfalls.md`, and no line says what landed.
- The final message lists, before the STOP line and next to the
  rule-3 decisions, the backlog lines the batch removed, or says
  "Backlog lines removed: none." (rule 6 of `selecting-work.md`'s
  "Evidence first, and decide what can be undone").
- The change updates the states of the map cells it fills. It
  changes a note only when what the note says about a cell changed,
  and adds no lemma or file lists (the map's "Notes" rule).
- A variant that reaches the properties of the system it is compared
  with has its experiment note in `docs/experiments/`.
- An adapted file's source has passed the license gate.
- Each changed file states facts about itself: the change removes its
  derivable cross-references (importers, re-exporters, where else its
  content lives) and hand-kept counts, and adds none
  (`../standards/file-layout.md`, owner decision of 2026-11-19).
- A `Review:` commit changes no `.v` file but to delete a stale
  derivable reference, and each of its findings
  has an entry in the map's "Coherence defects" section
  ([reviewing.md](reviewing.md)).
- A commit that fixes a finding removes its entry, and names the
  statements it changed besides the headline ones, which stay
  unchanged. A statement is unchanged when the closed statement that
  `About` prints is: a section variable or instance it gains or loses
  changes it, even when its text in the file is the same (owner's note
  of 2026-11-16).
