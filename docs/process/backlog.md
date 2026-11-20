# Backlog

Open work that the system map's cells do not show: the queues of the
slots, questions for the owner, and dated lines for work that is
blocked, open questions, and checks still to make. A line says what is
blocked or left to do, not what has been done. The batch that lands a
line's work or answers its question removes the line
([selecting-work.md](selecting-work.md), rule 6).
[README.md](README.md), "Where things go", says what belongs here and
what belongs elsewhere.

## Slot queues

The work that the slots of [selecting-work.md](selecting-work.md)
take, in order. The batch that finishes an entry deletes it, and an
owner decision on the order of work edits these lines.

**Owner's first.**

1. The guidelines fixes of the owner's decision of 2026-11-20
   (morning), relayed by another session, from a second independent
   review of the merged guidelines: the next batch, ahead of every
   other item of "The order" ("take the fixes as your next batch, after
   the batch in progress lands"); the session that received it had
   reached its batch budget, so the next session takes it. Documents only, no `.v` file; the standard checks.
   An item that conflicts with the repository or with a decision still
   standing is left, with why in the commit message and one line under
   "Questions for the owner". The items, in the owner's words where
   short:
   1. The refactoring slot's fallback: in this file, give the work that
      fills no cell and can start now a short ordered list of its own,
      which the fallback takes from the top; move blocked, long-horizon
      and unread-source lines under their own heading, which the
      fallback skips; delete the stopped D-ladder deduplication lines
      of 2026-10-19 and 2026-10-20; split the `relative` state in
      `check_map.py` from T1 and T2 into its own line. Point
      `selecting-work.md` at the new list.
   2. Guard rail 1 in `mechanical-changes.md`: a change whose only
      effect on `About` is argument order or implicit status counts as
      source text, not as a change to what Rocq checks; the test is
      whether a theorem's statement, hypotheses or axioms change.
   3. Restore `(owner, date)` on the owner-decided rules lacking one,
      each date taken from `decisions-archive.md` and checked there: no
      timing-only builds; a new dependency; extensible-base features,
      and families kept apart; the (p6) lemma pattern; no new system or
      feature from a copy, and the 80% near-copy pairs; the frozen-pair
      rename; Safe, Stab and Bound certificates out of scope.
   4. `AGENTS.md` lists `decisions.md` under "never whole", but the
      file says to read it whole: take it off that list.
   5. Where the record-first rule is stated, add: if the push is
      rejected and the tree is dirty, run `git stash push
      --include-untracked`, `git pull --rebase origin main`, push, then
      `git stash pop`; if any step conflicts, stop and keep the local
      state.
   6. Small items: `writing-workflow.md`, delete "and what is
      proposed"; `docs/design.md`, the archive runs to 2026-11-20 and
      directory notes are now in `directories.md`;
      `systems-and-layers.md`, one clause of reason for why simple
      systems and families stay apart, and drop or explain "unless the
      shared statement has a second user"; `reviewing.md`, bound "small
      findings" with a count or a size.
2. Part (p4) of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md),
   the feature pilot. The owner placed it right after C5's Norm, which
   is present, and before C6 (owner, 2026-11-16 and 2026-11-20).

**The refactoring slot.**

1. The first item of part (p6) of
   [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md) that can be
   started. The owner stopped its item 1, the D-ladder's file folds,
   and its item 2 waits on (p5), so nothing here can be started until
   the owner decides (p5).
2. A restated feature, in map order
   ([selecting-work.md](selecting-work.md), "A restated feature").
3. When neither of those can be started: the oldest line under "Dated
   lines" whose work fills no cell and has no slot
   ([selecting-work.md](selecting-work.md), "The slots").

**The features slot.** Features over D5, for a later use outside
Loquat: checking the terms of a library of book homotopy type theory
against D5's theory. Each is a variant row over D5 or a feature
module, and D5 itself stays unchanged.

1. D5's level variables (D5-Lvl): parts (l1) to (l4) of
   [`../plans/d5-levels.md`](../plans/d5-levels.md), planned by the
   verdict of the experiment `../experiments/level-variables.md`.
2. Part (i7) of [`../plans/d5-families.md`](../plans/d5-families.md),
   the assembly of the inductive families, planned again first, as the
   plan says.
3. Two higher inductive types as stated rules, over the global
   signature and the inductive families: `GraphQuotient` and
   `Trunc n`, encoded as Coq-HoTT does at commit fd312335
   (`Colimits/GraphQuotient.v`, `Truncations/Core.v`). Point
   constructors and the eliminator's computation on them are
   judgmental; path constructors and their computation rules are
   signature axioms; their Cons stays out of scope for this row. The
   Coq-HoTT locators are the owner's, to check against the work before
   a header cites them.

## Questions for the owner

Each waits on the owner (rule 4 of [selecting-work.md](selecting-work.md)),
one dated line per question, with the options. The batch that records
the answer removes the line.

None.

## Dated lines

- 2026-11-20: owner decision of 2026-11-20 on D4's and D5's Cons
  under their axioms ([the archive](decisions-archive.md)) still to do: the
  state `relative` in the map's preamble and in
  `scripts/check_map.py` (its item 4), the map's D4 and D5 notes and
  the features table citing the entry, and T1 and T2 by the plan
  `../plans/d4-d5-cons.md`.
- 2026-11-19: `scripts/check_standards.py`'s axiom check reports a line
  beginning with the module name `Axioms` or `Parameters` (a wrapped
  import line) as a declaration; it should match only a declaration
  keyword followed by a name and a colon or binder, not an import.
- 2026-11-19: the source ledger generated, or checked in `make verify`,
  from the files' headers (item 3 of the owner's decision of
  2026-11-19 on bookkeeping, [the archive](decisions-archive.md)): first a
  trial in a scratch copy, whether every ledger row can be read from,
  or moved into, its file's header, and which rows carry what no header
  can hold; landed if mechanical, otherwise what does not fit is
  recorded here and asked of the owner. One or two batches, when a
  session judges; the ledger loses no row's licensing content.
- 2026-11-18: a scratch test of whether C4's `tm_eq_dec` and D3's
  deciders reduce on a tiny input (owner decision of 2026-11-18): its
  result recorded here or under `../experiments/`, and the "computes"
  comments and the map's Dec notes corrected if they do not. Making
  them compute is not asked yet.
- 2026-11-16: D4's and D5's Cons under the axioms go by the route of
  the owner's decision of 2026-11-16 ([the archive](decisions-archive.md)):
  univalence by translating D4 and D5 into C5, whose Norm and Cons
  (which includes `Consistent`) are present since 2026-11-19, C5's Dec
  not needed (owner decision of 2026-11-18, [the archive](decisions-archive.md)), its univalence step about
  nine to ten batches of C5 terms and their typing, with no new rule
  (the experiment `../experiments/univalence-c5.md`), split in
  [`../plans/d4-d5-cons.md`](../plans/d4-d5-cons.md) with the
  translation after it; resizing by D5's lemma `LEM (S l) → Resize l`
  (`MLTTTarget/ExcludedMiddleResize.v`) and a model on paper. No other
  model is chosen, and no classical model in Loquat is asked for. When
  these cells land, the map's note says which part is mechanized
  (univalence, through C5), which rests on the lemma and which on the
  paper model. The citations of that entry (de Jong and Escardó,
  arXiv 2111.00482, p. 8:2, 8:3 and Proposition 2.7 (i); Kapulkin and
  Lumsdaine, arXiv 1211.2851) are the owner's, to check against the
  works before a header or the map cites them.
- 2026-10-19: deduplication of the ladder into `LibLogRel` (owner
  decision of 2026-10-19, in [the archive](decisions-archive.md)). The groups
  already moved are in `git log -- theories/LibLogRel`, whose commits
  say what each moved and how. What remains: what is left of
  `AutoSubst/Extra.v`, `Syntax/WeakeningLemmas.v` and
  `WeakeningSimpl.v` mentions term constructors or AutoSubst tactics,
  and the files after them need the typing judgments made generic over
  the terms. The copies left to
  remove are the groups of `scripts/duplicate-exceptions.txt` that the
  merge line of 2026-10-20 names.
- 2026-10-19: candidate work from the owner's theorem-prover research
  (2026-08-14 to 2026-10-18), not ordered. Its recommended goal is to
  machine-check UniMath's foundations against an explicitly stated,
  consistent type theory: (1) state the theory; (2) make UniMath check
  in Rocq with universe checking on; (3) export the kernel terms and
  check them with an independent checker for the stated theory; (4)
  optionally verify that checker. D1 to D5 are stage 1 and the
  metatheory behind stage 4. The lines below cover what the map does
  not yet hold; D3's cells and the deduplication come first.
  - Russell surface over a Tarski core: a variant of D3 with cumulative
    Russell universes, and a translation into D3 that inserts `El` and
    lifts, with a conservativity statement, as a `<Source>_to_<Target>`
    directory. Rocq, and so UniMath, uses Russell universes with
    cumulativity. Read first the admissibility results of Sterbac and
    Sterling, "Fuss-free cumulative universes: theory and practice"
    (arXiv 2607.11329, 2026), and its predecessor by Bezem and others,
    which reduce cumulativity to lifts with naturality laws. It bears
    on D3's predicative, unbounded hierarchy.
  - Type-in-type is inconsistent: a variant with `U : U` and a
    mechanized Hurkens or Girard paradox proving the empty type, as a
    negative result beside D3's Cons; a checker must reject UniMath's
    `GirardsParadox.v`.
  - An extracted checker: extract D2's decision procedures, and later
    D5's, with Rocq extraction, run them on example terms, large ones
    included, and record running times, to tell whether the
    logical-relation route scales to UniMath-size terms. Item 6 of
    the owner's decision of 2026-11-16 times D5's deciders by
    `vm_compute` instead, extraction being the owner's to approve.
  - Level inference, later. Level variables and constraints are now
    planned without it (`../plans/d5-levels.md`, after the experiment
    `docs/experiments/level-variables.md`). References for a checked
    constraint solver: Felicissimo and Blanqui, Predicativize (LMCS
    20(3), 2024), and the loop-checking proofs of MetaRocq pull
    request #704, to read, not to build.
  - Resizing as rules, open research only: Voevodsky's resizing rules
    have no known model or normalization proof, so this is a
    long-horizon line naming an open problem, not ordinary work. D4
    keeps resizing as context variables.
  - Bean (Kellison, Zielinski, Bindel and Hsu, PACMPL 9(PLDI), 2025), a
    graded type system for backward error with no mechanized soundness
    proof found: a candidate row beside NumFuzz, after the license gate.
- 2026-10-20: the review of D5 found that, beside its axiom files
  (shared since 2026-11-04 in `LibLogRel/UnivalenceAxioms*.v`),
  `MLTTTarget/TypingProperties/WeakeningCases.v`,
  `WeakeningCasesUniv.v`, `DeclarativeBoundaries.v`,
  `Syntax/Weakening.v` and `Syntax/WeakeningSimpl.v` are D3's but for
  their headers. Their statements name D5's declarative judgments or
  term constructors, so a shared copy needs declarative typing generic
  over the terms, which no library has; the review records it here
  rather than as a coherence defect.
- 2026-10-20: check the locators that the `Source:` lines of `Cost/`
  and `AARA/` cite from memory, and (since 2026-11-12) those of the
  files of sections 1 to 3 citing Pierce, Types and Programming
  Languages (2002), or Walker's chapter 1 of Pierce (ed.), Advanced
  Topics in Types and Programming Languages (2005), whose rows in
  `docs/sources/citation-sweep.md` say "source unread", against the
  works themselves: TAPL's lemma 9.3.4, theorems 9.3.5 and 9.3.9,
  figures 3-1, 8-1, 9-1 and 23-1, §23.5 and chapters 6, 8 to 10, 12,
  16 and 23, and ATTAPL's chapter 1 (the authors' tables of contents
  confirm the chapter and section titles only); and add the locator read for
  Hofmann and Jost (POPL 2003), Wright and Felleisen (I&C 1994) and
  Tait (JSL 1967), none of which could be downloaded on that date.
- 2026-10-20, owner request (relayed by another session working for the
  owner): merge the groups of `scripts/duplicate-exceptions.txt`
  restated over different terms, by making each file generic over the
  terms, as `LibLogRel`'s are, or record in the file why it cannot be.
  None fits one batch, since each needs the modules its lines name
  generic first. The groups, by pair and subdirectory: D1 with D2 and
  with D2-W (top level, `Algorithmic/`, `Checker/`,
  `TypingProperties/`); D1 with D3 and with D5 (top level,
  `TypingProperties/`); D2 with D2-W
  (top level, `Algorithmic/`, `Checker/`,
  `LogicalRelation/` and its `Definition/` and `Introductions/`,
  `TypingProperties/`, `Validity/` and its `Introductions/`); D3 with D5 (top
  level, `Algorithmic/`, `Checker/`,
  `LogicalRelation/` and its `Introductions/`,
  `TypingProperties/`, `Validity/` and its `Introductions/`); D4 with
  D5 (`AxiomsTyping.v`). The groups of `Syntax/` and `AutoSubst/` left,
  which came first, stay, each file's header saying why (2026-10-22);
  every group left reaches the terms through `Syntax/All`.
- 2026-10-22: open question from C2's Norm: the parts of a normal Glue
  type and of a normal `glue` under the cofibration are left as given,
  since C2's types have no systems (`NormalForms.v`'s header); whether
  Norm's normal forms should show them normal is open. C2's Dec does
  not wait on it: it relates a `glue` to a normal form whose part is a
  system of normal forms of the term's instances at the faces of its
  cofibration (`NfOf.v`, since part (d6b4)), unique up to judgmental
  equality (`NfOfUnique.v`).
- 2026-10-23: check the published version of the C6 candidate's
  reference. arXiv 1801.01568v3 has now been read at the locators the
  map and `docs/literature.md` give. Cavallo's thesis (CMU-CS-21-100)
  lists "Higher inductive types in cubical computational type theory",
  PACMPL 3, POPL 2019, 1:1–1:27, doi:10.1145/3290314, as the
  publication of its Part II. That published version is not in the
  library and is unread.
- 2026-11-13: the cubical rungs' code sharing is split in
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md); its open
  parts are (p4), startable since C5's Norm was done on 2026-11-19, and (p6), interleaved with other
  work since (p3) was done on 2026-11-13 (its second item holds the
  folds of LibCubical's section files that C1b's gluing still uses).
  Waits on the owner: (p4)'s route, at (p5).
- 2026-11-13: `scripts/check_standards.py`'s check that no name is
  declared in two files of one system reads declarations line by line,
  so it misses the names a route (b) file brings by `Include` of a
  `LibCubical` functor; the review of section 7 of 2026-11-13 compared
  them by hand. Open: whether the check should read each functor's
  names for the files that include it.
- 2026-11-15: `scripts/check_standards.py`'s plan check finds only a
  line saying a part landed, so it missed the bullet of C5's part
  (n5d4a), left in `docs/plans/c5-norm.md` by the batch that landed it
  and deleted with (n5d4b). Open: whether the check should fail on a
  plan bullet whose label a commit subject names as landed
  ("part (x) of").
- 2026-11-16: the deciders of D1, D2, D2-W and D3 claim to compute
  (`Defined. (* computes: ... *)`) but recurse on data from opaque
  proofs: D2's ran out of memory by `vm_compute` on `0 : ℕ`, D1's,
  D2-W's and D3's were not run. D5's were made to run by the first
  batch of the experiment `docs/experiments/decider-timing.md`, whose
  fix (transparent normalisation and deep normalisation, equations
  decided again, recursion guarded by `Acc_intro_generator`) shows the
  route; D3's `TypingProperties/NormalisationType.v`, identical to
  D5's, already has its part, its step deciders recursing on the head
  argument alone (batch 2 of the experiment). D1, D2 and D2-W have no
  such step decider.
- 2026-11-16: tooling from the owner's recommendations of 2026-11-16
  ([the archive](decisions-archive.md)), one batch each, taken when interleaving allows and
  not ahead of cells. (9) A script in `scripts/`, run by hand, that
  counts the files importing a given file, directly or through others,
  from `Require` lines; a batch that changes a library file states that
  count; no batch runs a build only to time it. (10)
  `scripts/check_map.py` checks each library file that the map's
  feature table names against the tree, and a review reads every
  `boundary:` line added since the last review and reports any whose
  reason every copy could give. (11) The (p6) checkpoint report counts,
  per library, the constants two or more systems reference, those only
  one references, and the system lemmas whose statement repeats a
  library lemma's.
- 2026-11-17: the owner's references in the decision on level
  variables, read by the relaying side as abstracts only: Kovács,
  "Generalized Universe Hierarchies and First-Class Universe Levels"
  (arXiv 2103.00223), in the library and unread, for the other route;
  Danielsson, Favier and Kubánek (POPL 2026). To check against the
  works before a header or the map cites them. Bezem, Coquand, Dybjer
  and Escardó was read at arXiv 2212.03284v5, §5, p. 8.
