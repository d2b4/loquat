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

- (p5) of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md):
  the convention for new library code and the route for the cubical
  rungs' normalization and gluing copies, decided on the evidence of
  (p4) and of the experiment "Generic files on the D-ladder". The plan
  states the two rules recorded for it and what holds until then.

- 2026-11-20, the budget of (p4) of
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md): after six
  batches (the baseline, the syntax layer in three, the substitution of
  terms, the operations the typing rules read), its open parts take
  five more, one beyond its ten, and the typing layer may take more,
  as it split once already. Options: (a) raise the budget to twelve;
  (b) keep ten, writing the note in the batch of sums and building sums
  in (iii) and one of (i) and (ii); (c) stop after the typing layer and
  record the pilot as inconclusive at the shared case. Recommended:
  (a), since the shared case and sums are where the versions are meant
  to separate, and (b)'s sums in fewer versions weaken the comparison
  (p5) rests on. Until the owner answers, the pilot goes on through its
  ten batches. Since (p4e3), whose renaming takes two facts of
  contexts as hypotheses, a part (p4e4) discharges them; and sums,
  (p4g), split in three, of which the first is the tenth batch. The
  open parts, (p4g2), (p4g3), (p4e4) and (p4h), take four batches
  beyond the ten, so (a) would need fourteen.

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

Each plan states the choice. The reasons are the entries of these
dates in [decisions-archive.md](decisions-archive.md).

- [`../plans/d4-d5-cons.md`](../plans/d4-d5-cons.md): 2026-11-20, the
  route of part (u4), the contractibility of the type of equivalences
  in C5; 2026-11-20, the route of part (u5b), the image of D5's `UA l`
  in C5.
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
- 2026-11-20: decided under the reversible-decision rule; the owner
  may overturn it. Which of C5's files are part (p4)'s baseline, the
  restated fragment of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md),
  whose words "the shared files of C5's Norm that the pilot's features
  restate" cannot be read before the pilot is built. Options: (a) the
  files stating a fragment's former, alone or beside others, and every
  shared file of normalization, with the universe's own composition
  (`com_u`, built from Glue and equivalences) listed apart; (b) the
  same with `com_u` in; (c) only the files stating a fragment's former.
  Chosen: (a). The pilot restates the shared machinery for any
  fragment, so (c) would undercount it and stop the pilot early; the
  fragment has no Glue, so `com_u` cannot be restated as C5 states it,
  and listing it apart lets a pilot that builds a composition in its
  universe compare like with like. Files were read by their headers,
  by three agents with one criterion and spot checks. Reversing it
  costs a recount of the list; it stops being cheap once the pilot
  reports a measure against the baseline. This entry leaves with
  (p4).

- 2026-11-20: decided under the reversible-decision rule; the owner
  may overturn it. Where part (p4)'s files go, which the plan does not
  say. Options: (a) each version's shared files in a subdirectory of
  `theories/LibCubical/` and its products in a directory
  `theories/FeaturePilot_<version>/` with no map row; (b) one new
  directory for all of the pilot, a system with a map row; (c) a new
  library `LibFeatures` beside a products directory. Chosen: (a).
  `Parameter Inline` fields are allowed only in module types under
  `theories/LibCubical/` (AGENTS.md), and the features are library
  code that two products share; a map row's absent cells would be gaps
  that the order of work takes before (p5); and separate product
  directories keep each version's measures apart and its names from
  clashing. Reversing it costs moving files and their ledger rows; it
  stops being cheap at (p5), when the adopted version's files become
  the library's. This entry leaves with (p4).

- 2026-11-20: decided under the reversible-decision rule; the owner
  may overturn it. The guard form of part (p4)'s version (iii), which
  the plan leaves to the pilot: (a) a boolean equation `b = true` in
  `Prop`; (b) a proposition in `SProp`, definitionally irrelevant.
  Chosen: (a). A scratch build of the syntax laws with (b) left every
  guarded case open, since `f_equal` cannot state an equation of
  `SProp` proofs, while with (a) C5's proofs build unchanged; (a)'s
  cost, that two proofs of one guard are equal only propositionally
  (by `Eqdep_dec` on `bool`, with no axiom), falls on a later layer
  that compares terms built at different proofs, and none does yet.
  Reversing it costs changing one definition (`On`) and the products'
  `eq_refl`s, and a tactic for the guarded cases; it stops being cheap
  once a later layer of version (iii) builds on the guards' proofs.
  This entry leaves with (p4).

- 2026-11-20: decided under the reversible-decision rule; the owner
  may overturn it. How part (p4e3) of
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), the
  pilot's stability under renaming, meets the two facts of
  well-formed contexts that C5's renaming takes from its stability
  under cofibrations and dimension substitutions: a context stays well
  formed under one more cofibration and past a dimension binder; only
  Kan composition's cases and composition at the booleans need them.
  Options: (a) first build the pilot's stability under cofibrations
  and dimension substitutions in three versions, two batches more
  before renaming; (b) state renaming with the two facts as
  hypotheses, which a later part discharges; (c) a combined statement
  of stability under renaming, cofibrations and dimension substitutions
  at once, which C5 does not have. Chosen: (b). The pilot compares how
  each version states and assembles a former's cases, which renaming
  shows as well as the other two stabilities would, with their shape;
  (a) spends two of the pilot's batches before (p4f) and (p4g), where
  the versions are meant to separate, and (c) departs from C5, so its
  measures would not compare. The products' theorems say what they
  prove: each takes the two facts as hypotheses. Reversing it costs
  the plan's part (p4e4), whose two stabilities discharge the
  hypotheses; it stops being cheap once a later layer uses renaming
  under the hypotheses. This entry leaves with (p4).

- 2026-11-20: decided under the reversible-decision rule; the owner
  may overturn it. Which of (i) and (ii) the pilot goes on in for
  sums, part (p4g) of
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), whose tie
  rule takes (ii) when the measures do not separate the two, and
  counts no small margin won by the version built second. Options:
  (a) (ii); (b) (i). The measures of (p4a) to (p4f): (i), built
  second, generated from (ii) by a script, takes 2 to 12 % fewer lines
  a layer (1,045 against 1,133 at the syntax, 699 against 781 at the
  typing, 662 against 686 at renaming), with as many or more compile
  failures in its library from the third layer on. Chosen: (a), read
  as a small margin. Reversing it costs sums' files in (i), generated
  from (ii)'s as before, about one batch; it stops being cheap at
  (p5), which decides on the evidence. This entry leaves with (p4).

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
