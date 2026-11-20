# Decisions

This file holds the decisions that are still open: questions waiting on
the owner, owner decisions that no rule or plan can state yet, and
choices a session made under the reversible-decision rule
([selecting-work.md](selecting-work.md), rule 3) on work still in
progress. It stays short enough to read whole, so that a session can
tell what binds it without searching (owner, 2026-11-20, replacing the
append-only log of 2026-10-23).

The entries of the earlier log, up to 2026-11-20, are in
[decisions-archive.md](decisions-archive.md), frozen. A header, plan,
script or map note that cites "decisions.md" with such a date means
that file.

## Where a decision is written

A decision is written where its reader will apply it, and once.

- **An owner decision that changes a rule** goes into the standard or
  process file that holds the rule, with its reason, in the commit that
  records it. One that changes the order of work edits the queues in
  [backlog.md](backlog.md). One about a piece of work goes into that
  work's plan under [`../plans/`](../plans/), or its map note.
- **A decision that settles a question** also updates every line that
  still calls the question open: grep `docs/` for its name (a plan
  part such as "(p5)", a backlog date) and reword each line to the
  decision, the design note and the map's tables included. Two
  reviews of section 7 found lines that decisions had left behind
  (2026-11-20).
- **An entry here** is for what none of those can hold yet: the
  decision's reasons and the options it weighed, a decision about work
  that has no plan, or a revision of an earlier decision that needs
  saying. The message of the commit that records a decision quotes the
  owner's words where they were given, so `git log` keeps them.
- **A reversible decision** gets a dated entry with the options, the
  choice, why, what reversing it would cost, when it stops being
  cheap, and the words "decided under the reversible-decision rule;
  the owner may overturn it". The plan states the choice; the entry
  holds the reasons.
- **A question for the owner** gets a dated entry with the options and a
  recommendation, and one line in the backlog's "Questions for the
  owner" pointing to it.

## When an entry leaves

The batch that lands the last part an entry concerns deletes the
entry, as it deletes the plan. By then the choice is in the code and
its file headers, and `git log -S'<a phrase of the entry>' --
docs/process/decisions.md` finds the text. An owner decision's entry
leaves once the rule or plan it changed states all of it. A question
leaves when the owner answers; the answer is written as the first
bullet above says.

Say what the owner approved, in the owner's words where the relay
gives them, and attribute nothing else to the owner. Where a session
must read a decision one way or another (how a priority fits the
order, how a check counts), that reading is the session's own
reversible decision and its entry says so.

## Waiting on the owner

- 2026-11-20, item 3 of the owner's decision of 2026-11-19 on
  bookkeeping ([decisions-archive.md](decisions-archive.md)): the
  source ledger generated from the files' headers. The trial, over the
  tree as it stood: the ledger has 3,965 rows, one per file. The
  header's `Source:` gives the Kind of every row but two: one row
  (D5's `Checker/TypingDecisionBasics.v`, `adapted` for a file written
  here) was wrong and is fixed, and C4's `NbePerMove.v` says "Moved
  from", which reads as written. The headers name every upstream
  commit that an `adapted` or `ported` row names (574 rows), but the
  23 `ported` rows' headers say "Adapted from", so a generated Kind
  cannot tell the two apart. What no header can hold: 3,496 rows name
  another `.v` file in their Follows cell, 490 numbered notes continue
  those cells, and 791 row and note lines carry dated history (what
  moved where, what was deleted); `../standards/file-layout.md` keeps
  all of it out of headers. The ledger files' preambles (each system's
  source, license and notice, 427 lines) are per system, and a rename
  of one file seldom touches them.
  Landed meanwhile, as the narrow reading (decided under the
  reversible-decision rule; the owner may overturn it): the ledger
  stays hand-kept and `scripts/check_standards.py` checks each row's
  Kind and commits against its header. Options for the rest: (a) the
  rows generated from the headers by a script in `make verify`, each
  ledger file keeping its preamble, the 23 `ported` headers saying
  "Ported from", and the Follows cells' notes and history dropped, git
  keeping them; about 30 files edited besides the 23 headers, and a
  rename then costs no ledger edit; (b) as (a), with the notes kept in
  a hand-kept file per system keyed by path, so that a rename costs an
  edit only where a note names the file; (c) nothing more: the check
  stays, and a rename still edits its row. Recommendation: (a). The licensing
  facts a row holds, its kind, upstream and commit, are in its header
  (the check reads the kind and commit; the sampled headers name the
  upstream file too); the rest is history that `git log --follow` gives
  and cross-references that the rule of 2026-11-19 asks not to keep by
  hand.

- 2026-11-20, item 3 of the owner's decision of 2026-11-20 at (p5): the
  conversion of C2's to C5's normalization and gluing copies to classes,
  (p6)'s item 2 of `../plans/cubical-reuse.md`, which gives the count
  and its commands. It fits `mechanical-changes.md`'s rule 2: the
  request came without a count. The count: 1,605 files (283,821 lines)
  named `Nbe*`, `Eval*` or `Gluing*` in C2 to C5; 251 identical pairs
  among them, nearly all C2 with C3 (92) and C4 with C5 (157); 341
  near-copies among them; 750 files in no pair. What it changes (rule
  1): source text, if each rung keeps the statements of its audited
  theorems, the copies' proofs moving to library files over classes with
  an instance per rung; the measure is copies removed, at most the 251
  pairs and the shared part of the 341 near-copies. The evidence: the
  feature pilot built syntax, typing, stability and a fundamental
  lemma's cases over a model, not normalization or gluing, and its note
  gives low confidence for these layers, where a relation is defined by
  recursion on the syntax and must be stated per former
  (`../experiments/feature-pilot.md`, "Verdict"); where it measured,
  versions (i) and (ii) cost about three times the lines of the closed
  form. Options: (a) the sweep the decision names, every shared part of
  the 1,605 files, at a rate the pilot cannot predict; (b) the identical
  pairs only, 502 files, each pair one library file over classes with an
  instance per rung, the near-copies and the files in no pair staying;
  (c) a trial first, by rule 4: at most 20 files, ten C4 and C5
  identical pairs of one subject converted, with lines, edits and build
  time against the copies, then (a), (b) or stop on its result; (d) no
  sweep, converting a file only when a batch touches it for another
  reason, rule 1's default for source text. Recommendation: (c), since
  these are the layers the pilot did not reach and (a) or (b) edits
  hundreds of files on a cost no measure yet gives. Meanwhile the
  refactoring slot takes its queue's next items.

## Owner decisions that no rule or plan states yet

- 2026-11-20, what D4's and D5's Cons under their axioms must prove,
  and the map state `relative` for them: the entry of that date in
  [decisions-archive.md](decisions-archive.md) has the ten items, and
  the map's D4 and D5 notes cite it. The backlog's line of 2026-11-20
  lists what is still to do: `relative` in the map's preamble and in
  `scripts/check_map.py`, and the two theorems by
  [`../plans/d4-d5-cons.md`](../plans/d4-d5-cons.md). This line leaves
  when the preamble, the script and the plan state all of it.

## Reversible decisions on open work

Each plan states the choice. The reasons are the entries below, or,
for a line naming only dates, the entries of those dates in
[decisions-archive.md](decisions-archive.md).

- 2026-11-20, [`../plans/d4-d5-cons.md`](../plans/d4-d5-cons.md),
  part (t): how the translation of D5 into C5 sends identity types.
  D5's J is based at the left end, its motive over `y` and
  `e : Id A x y`; C5's J is based at the right end, its motive over the
  singleton type `Σ (y : A), Id A y x`. Options: (a) D5's `Id A x y`
  to C5's `TId A y x`, so that D5's J is C5's J with the motive read
  off the singleton's pair; (b) the ends kept, and J through a symmetry
  of C5's identity types, whose computation on `refl` would have to
  hold judgmentally for D5's J rule, and whose round trip does not.
  Chosen: (a), since it needs no new C5 term and keeps J's computation
  rule an instance of C5's. Reversing it rewrites
  `MLTTTarget_to_CartesianTarget/Translation.v`'s two clauses and
  whatever parts (t2) to (t4) build on them; it stops being cheap
  once (t4) lands. Decided under the reversible-decision rule; the
  owner may overturn it.

- [`../plans/d5-families.md`](../plans/d5-families.md), which part
  (i7) builds on: 2026-11-17, how D5-Ind reuses D5 and by which
  technique; 2026-11-17, the form of the family's case of the logical
  relation; 2026-11-17, how that case meets its infinitary arguments'
  domain relations; 2026-11-19, how the eliminator meets a
  constructor's infinitary recursive arguments, and its refinement of
  the same day.
- [`../plans/d5-levels.md`](../plans/d5-levels.md): 2026-11-17, where
  D5-Lvl is built. The owner overturned that entry's "when" on
  2026-11-18; the features queue in the backlog holds the order.

## Reversible decisions on process

- 2026-11-20: decided under the reversible-decision rule; the owner
  may overturn it. A reading made when the refactoring slot first
  took its "unslotted" entry; its other reading, which dated backlog
  lines that slot can start, is replaced by the backlog's list "Work
  that fills no cell" (owner, 2026-11-20). The line of 2026-11-06,
  which unit of `reviewing.md` takes `Certificates/` and `LibCert/`. Options: (a) a unit of their own;
  (b) each certificate's module reviewed with the system it
  certifies, and `LibCert` with `LibLogRel`. Chosen: (a), one rule
  line, while (b) splits files whose modules cover every section and
  ties `LibCert` to a library it does not import. Reversing it costs
  one line of `reviewing.md`; it stays cheap. This entry leaves with
  the first review of the certificates.

- 2026-11-20: decided under the reversible-decision rule; the owner
  may overturn it. The backlog's line of 2026-11-15: whether
  `scripts/check_standards.py` should fail on a plan bullet whose label
  a commit subject names as landed ("part (x) of"). Options: (a) yes,
  from every subject naming the part; (b) yes, only from a subject
  that says the part is finished ("the last", "its last piece"), with
  a new convention for subjects; (c) no, the check stays as it is.
  Chosen: (c). Subjects name a part both when they land it whole and
  when they land a piece of it: 79 subjects name part (p6) of
  `../plans/cubical-reuse.md`, which stays open, and (u5) and (i5b)
  were named by each of their pieces, so (a) fails on open parts. The
  subject that left (n5d4a) behind named "C5's Norm", not the plan
  file, so (b) would not have caught the one case seen, and a subject
  convention written for one occurrence is the rule
  [README.md](README.md), "How the guidelines change", advises
  against. Reversing it costs a script change and a fixture; it stays
  cheap. This entry leaves when a second plan bullet is found left
  behind by the batch that landed its part, which reopens the
  question.
