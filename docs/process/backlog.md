# Backlog

Dated lines for open work: work that is blocked, open questions, and
checks still to make, including work that fills no cell of the map
(the deduplication, and copies a review recorded here). A line says
what is blocked or left to do, not what has been done; remove it when
the work it names lands or its question is answered. Not here:

- landed work, which `git log` records (owner request of 2026-10-20);
- decisions, made under rule 3 of `selecting-work.md`'s "Evidence
  first, and decide what can be undone" or relayed from the owner,
  which go in [decisions.md](decisions.md); a decision still waiting
  on the owner leaves one line here, pointing to its entry (owner
  decision of 2026-10-23);
- plans with more than a few parts, which live in their own files
  under [`../plans/`](../plans/) or, for an experiment, in its file
  under [`../experiments/`](../experiments/), with one line here
  pointing to each; a plan's file is deleted in the batch that lands
  its last part (owner decision of 2026-10-23);
- pitfalls met in proofs or tools, which go in
  [pitfalls.md](pitfalls.md) (owner decision of 2026-10-21).

- 2026-11-20: owner decision, relayed by another session: the next
  batch merges the revised guidelines of branch `guidelines`
  (`origin/guidelines`, commit `6038c86a` on `b85cbc54`) into `main`,
  keeping main's decisions and rules recorded after `b85cbc54` and
  folding them into the new structure, dropping neither side; then the
  standard checks, push, and `git push origin --delete guidelines`;
  later batches start from the reading order in `AGENTS.md`. If a
  conflict cannot be resolved without dropping a decision, or the
  checks fail for a reason in the merge: `git merge --abort`, push
  nothing of it, and leave one line here saying what blocked it. Not
  taken by the session that received it, whose batch budget had run out.
- 2026-11-20: owner decision of 2026-11-20 on D4's and D5's Cons
  under their axioms ([decisions.md](decisions.md)) still to do: the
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
  2026-11-19 on bookkeeping, [decisions.md](decisions.md)): first a
  trial in a scratch copy, whether every ledger row can be read from,
  or moved into, its file's header, and which rows carry what no header
  can hold; landed if mechanical, otherwise what does not fit is
  recorded here and asked of the owner. One or two batches, when a
  session judges; the ledger loses no row's licensing content.
- 2026-11-18: owner decisions of 2026-11-18 (decisions.md) still to
  do: the features slot takes parts (l1) to
  (l4) of [`../plans/d5-levels.md`](../plans/d5-levels.md), then (i7) of
  [`../plans/d5-families.md`](../plans/d5-families.md); and a scratch test of whether C4's `tm_eq_dec` and
  D3's deciders reduce on a tiny input, its result recorded and the
  "computes" comments and the map's Dec notes corrected if they do not.
- 2026-11-17: universe-polymorphic declarations over D5-Sig (D5-Lvl),
  planned by the verdict of the experiment on level variables
  (`../experiments/level-variables.md`), are split in
  [`../plans/d5-levels.md`](../plans/d5-levels.md); its parts are
  open, and (l1) to (l4) take the features slot after part (i6) of
  [`../plans/d5-families.md`](../plans/d5-families.md) and D5's
  `LEM l -> Resize l` (owner decision of 2026-11-18, decisions.md).
- 2026-11-16: inductive families (item 8 of the owner's decision of
  2026-11-16): D5's variant with schema (A) (owner decision of
  2026-11-17, decisions.md) is split in
  [`../plans/d5-families.md`](../plans/d5-families.md); its parts are
  open, and item 9 (two higher inductive types) waits on it.
- 2026-11-16: D4's and D5's Cons under the axioms go by the route of
  the owner's decision of 2026-11-16 ([decisions.md](decisions.md)):
  univalence by translating D4 and D5 into C5, whose Norm and Cons
  (which includes `Consistent`) are present since 2026-11-19, C5's Dec
  not needed (owner decision of 2026-11-18, decisions.md), its univalence step about
  nine to ten batches of C5 terms and their typing, with no new rule
  (the experiment `../experiments/univalence-c5.md`), split in
  [`../plans/d4-d5-cons.md`](../plans/d4-d5-cons.md) with the
  translation after it; resizing by D5's lemma `LEM (S l) → Resize l`
  (`MLTTTarget/ExcludedMiddleResize.v`) and a model on paper. The citations of that entry (de Jong and Escardó,
  arXiv 2111.00482, p. 8:2, 8:3 and Proposition 2.7 (i); Kapulkin and
  Lumsdaine, arXiv 1211.2851) are the owner's, to check against the
  works before a header or the map cites them.
- 2026-10-19: deduplication of the ladder into `LibLogRel` (owner
  decision of 2026-10-19, in [decisions.md](decisions.md)). The groups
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
- 2026-11-06: `reviewing.md`'s units are the map's sections, the systems of section 6 and `LibLogRel`, and they name no
  directory of `Certificates` or `LibCert`, so no review counts their commits or looks at them (13 and 5 commits since
  2026-10-20). Open: which unit takes them.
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
  (decisions.md), one batch each, taken when interleaving allows and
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
