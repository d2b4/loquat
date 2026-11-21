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

- 2026-11-21, [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md),
  (p6)'s item 2: the trial's report, and whether the conversion of
  C2's to C5's normalization and gluing copies to classes goes on. The
  trial the owner chose on 2026-11-20 (option (c)) converted the ten
  C4 and C5 identical pairs of the `NbeKan` cluster, 20 files and
  2,392 non-blank lines, in nine batches (`844ff560` to `96255434`),
  and the fix `67782459`.
  - Copies removed: six pairs moved whole into `LibCubical` (`NbeKan`,
    `NbeKanRel`, `NbeKanBool`, `NbeKanU`, `NbeKanExt`, `NbeKanMove`),
    so the item's `identical` lines went from 251 to 245 (C4 and C5:
    157 to 151) and its files from 1,605 to 1,595. Four pairs stay
    identical but for imports: `NbeKanGlueOn` and `NbeKanCof` lost
    their lemmas over the model (now 72 and 59, 54 and 47 non-blank
    lines) and keep those that read the rung's syntax; `NbeKanSb` and
    `NbeKanSim` (170 and 168, 137 and 136) read the rung's
    substitution and similarity, and moving them would add fields to
    save about a dozen lines per rung.
  - Lines: over `theories/`, 1,539 non-blank lines written and 1,407
    removed, 132 more than before (the fix removed 9). The subject now
    takes seven library files of 1,205 non-blank lines (`NbeModel.v`,
    the classes, 308), two instance files of 244 and the eight copies
    left, 843: 2,536 against 2,392. `NbeModel.v` (330 lines) and each
    `NbeModelInstance.v` (275) are over the line guideline, and would
    be split by class if the conversion goes on.
  - Fields: 130 in eight classes (`NbeInterval` 17, `NbeBase` 40,
    `NbePi`, `NbeSigma` and `NbePath` 3 each, `NbeGlue` 5, `NbeBool`
    49, `NbeU` 10), against the bound of 258 names counted before.
  - Edits: 73 import lines of importers, and no proof of an importer;
    statements restated: none left after the fix.
  - Build time, by compiles of copies against the built tree, as
    (2a1) measured the baseline: the 20 files took 9.3 s before; the
    17 that hold the subject now (seven library files, two instances,
    eight copies) take 8.9 s, with other sessions compiling meanwhile,
    so no change shows. An edit to `NbeModel.v`'s classes rebuilds
    about 1,260 files (`96255434`).
  - Rate: six pairs retired in nine batches, about 0.7 a batch.

  Options: (a) the sweep, all 1,595 files of the item; (b) the 245
  identical pairs only; (c) stop: the trial's library files and
  instances stay, the other pairs stay restated with their reasons,
  and classes serve new library code and the files a batch touches for
  another reason (`../standards/systems-and-layers.md`, "One mechanism
  per file"). Recommendation: (c). The measure the owner named is
  copies removed: the trial removed six pairs of ten but wrote more
  lines than it removed, since the classes and instances cost about
  what the copies did, and at its rate (b) would take about 370
  batches, which fill no cell of the map, and (a) more; one cluster
  is a small sample, but its largest costs (the fields a pair reads of
  the rung's syntax, the rebuilds behind `NbeModel.v`) grow with the
  sweep.

## Owner decisions that no rule or plan states yet

None.

## Reversible decisions on open work

Each plan states the choice. The reasons are the entries below, or,
for a line naming only dates, the entries of those dates in
[decisions-archive.md](decisions-archive.md).
- 2026-11-20, [`../plans/d5-families.md`](../plans/d5-families.md),
  part (i7b2): how D5-Ind's judgments read the global signature, which
  the ι-step of its reduction looks its constructor up in. Options:
  (a) a section variable `Σ` of each file, each judgment taking it as
  an argument and each notation restated per section; (b) a class
  `Signature`, its value the list of declarations, which each file
  takes as `Context {Σ : Signature}`, so that D5's text and notations
  stay as they are and the instances of `LibLogRel`'s judgment classes
  can be found under it; (c) a module functor over the signature,
  which needs a `Parameter` outside `LibCubical`. Chosen: (b). The
  generic files of `Families/` take the signature as an explicit
  argument, which the class's value is. Reversing it adds `Σ` to every
  D5-Ind judgment and notation; it stops being cheap once (i7c)'s
  judgments build on it. Decided under the reversible-decision rule;
  the owner may overturn it.


- 2026-11-20, [`../plans/d5-families.md`](../plans/d5-families.md),
  part (i7b1): whether a family's former is a positive type
  (`isPosType`, D5-Ind's `Syntax/NormalForms.v`), the types whose
  elements algorithmic conversion compares by their weak-head normal
  forms, without η-expansion. Options: (a) positive, as D5's natural
  numbers, booleans, sums and identity types are; (b) not, as Π, Σ and
  unit, which have η-laws, are not. Chosen: (a), since the families'
  rules (`Families/Rules.v`'s `FamilyRules`: formation, constructors,
  eliminator and ι) give no η-law. Reversing it deletes the
  constructor `IndPos` and its cases; it stops being cheap once
  (i7g)'s algorithmic conversion reads it. Decided under the
  reversible-decision rule; the owner may overturn it.

- 2026-11-20, [`../plans/d5-families.md`](../plans/d5-families.md),
  part (i7): where D5-Ind's assembly lives. Options: (a)
  `theories/MLTTTarget/Inductive/`, as the plan said, beside D5-Sig's
  `Signature/` and D5-Lvl's `Levels/`; (b) a system directory of its
  own, `theories/MLTTTarget_Ind/`, importing `MLTTTarget`. Chosen: (b).
  D5-Ind's closed syntax restates D5's names for its own term type,
  which D5-Sig and D5-Lvl do not, and `scripts/check_standards.py`
  fails a name declared in two files of one system and a statement
  stated twice in one system: under (a) the first files failed 65
  statement checks and the name checks of their instances. The standard
  "Variants are systems" (`../standards/systems-and-layers.md`) also
  gives a variant its own directory. Reversing it moves the directory
  and its import paths, and stops being cheap as (i7b) onward build on
  it. Decided under the reversible-decision rule; the owner may
  overturn it.

- 2026-11-20, [`../plans/d5-families.md`](../plans/d5-families.md),
  part (i7b5): what makes D5-Ind's ι-reduct commute with a renaming,
  which `oredalg_wk` and `oredalg_str` need. It commutes only at a
  constructor scoped over its family's parameters, with as many
  parameters as the family declares, a branch for the constructor and
  as many arguments as it takes. Options: (a) all four as premises of
  the ι-step (`UntypedReduction.v`'s `elimCon`); (b) the scoping as a
  hypothesis of the lemmas, that every declaration of the signature is
  scoped, with the three lengths still premises of the step, since no
  property of the signature gives them. Chosen: (a): the lemmas keep
  D5's statements, and every eliminator a well-typed term reduces meets
  the four, the scoping by `Schema.v`'s check of the signature and the
  lengths by the eliminator's typing. Reversing it moves one premise to
  the lemmas' hypotheses; it stops being cheap once (i7c)'s judgments
  read the step. Decided under the reversible-decision rule; the owner
  may overturn it.

- 2026-11-21, [`../plans/d5-families.md`](../plans/d5-families.md),
  part (i7c): how D5-Ind's declarative judgments state the typing of a
  family's parameters, indices and arguments against a telescope.
  `Families/Rules.v`'s `tele_ty` is a fixpoint over the judgments'
  classes, which a premise of the inductive being defined cannot use.
  Options: (a) two judgments mutual with D5's five, the typing and the
  conversion of a list against a telescope, as the experiment's `tys`
  and `eqs` were; (b) one inductive of lists generic over a relation,
  in `Families/`, the judgments nested in it, whose scheme Rocq does
  not generate for nested occurrences. Chosen: (a): `Scheme` gives the
  mutual induction with the telescope cases, which part (i7c)'s
  dispatcher needs, and the instances of `FamilyRules` and
  `FamilyCongruence` read the two judgments as `tele_ty` and
  `tele_conv` by induction on the list. With it, the judgments take any
  signature from the context, as the reduction does, and include the
  three congruences of `FamilyCongruence` beside the four rules.
  Reversing it rewrites `MLTTTarget_Ind/DeclarativeTyping.v`'s
  telescope premises; it stops being cheap once (i7c)'s induction and
  instances build on them. Decided under the reversible-decision rule;
  the owner may overturn it.

- 2026-11-21, [`../plans/d4-d5-cons.md`](../plans/d4-d5-cons.md),
  part (t6): how D4's Cons reaches C5. Options: (a) D3's syntax, which
  D4's judgments are over, embedded into D5's, each constructor sent to
  its namesake, with every D3 rule sent to D5's rule of the same name,
  so that D4's T1 and T2 are D5's carried back; (b) D3 translated into
  C5 alone, beside D5's translation. Chosen: (a): D3's term
  constructors are a subset of D5's and D5's judgments restate D3's,
  so the embedding is a short translation in the form of D2-W's into
  D2, and its T2 is D5's `no_empty_axioms_of_lem_axioms` at once; (b)
  restates `MLTTTarget_to_CartesianTarget/`'s translation and its
  typing, case by case, at D3's terms, and still leaves D4's T2 to be
  proved anew. Reversing it deletes `MLTTUnivalence_to_MLTTTarget/`
  and writes (b); it stops being cheap once (t7) builds D4's T1 on
  the embedding. Decided under the reversible-decision rule; the owner
  may overturn it.

- 2026-11-21, [`../plans/d4-d5-cons.md`](../plans/d4-d5-cons.md),
  part (t5c): how C5's proof of univalence is read at identity types
  with their ends exchanged, the fibre, `isEquiv`, the extension of
  partial proofs and the contraction. Options: (a) restate the kept
  files (`UaFiberId.v`, `UaFiberMaps.v`, `UaFiberRound.v`,
  `UaEquivId.v`, then `UaIdExt.v` and `UaEquivIdContr.v`) at
  `TId B b (f x)`, with `UaPathRid.v`'s maps in place of
  `UaPathId.v`'s; (b) make the kept files generic over the maps
  between paths and identity types, both instances read from one
  proof; (c) obtain each reversed contraction from the kept one as a
  retract along `id_sym` (`UaRetract.v`'s `contr_retract_typed`, with
  `id_sym_sym` in the second component). Chosen: (a): a scratch
  restatement of the fibre and `isEquiv` compiled at the first
  attempt, each proof the kept one with the identity types' arguments
  swapped and `rid_to_path` taking the varying left end; (b) changes
  the statements of the files `ua_id_typed` rests on, and (c) needs a
  congruence of Σ's identity types under `id_sym` at every level of
  the nesting (fibre, `isEquiv`, `Equiv`, its Σ). The restated files
  differ from the kept ones in every line naming an identity type, so
  no near-copy pair arises. Reversing it deletes `UaFiberRid.v`,
  `UaFiberRidRound.v` and `UaEquivRid.v` and writes the other route;
  it stops being cheap once (t5d)'s contraction builds on them.
  Decided under the reversible-decision rule; the owner may overturn
  it.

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

- 2026-11-20, [`../plans/d4-d5-cons.md`](../plans/d4-d5-cons.md),
  part (t5): how the image of D5's `UA l` is inhabited in C5. C5's
  `ua_id l` (part (u5b5)) has `UA l`'s type with the ends of its
  identity types kept, but the entry above sends D5's `Id A x y` to
  C5's `TId A y x`, so `tr_ty (UA l)` is that type with every
  identity's ends exchanged (checked on the normal forms of both: they
  agree once the ends are swapped). Options: (a) C5's layer of
  univalence by identity types (`contr_id`, `hfiber_id` and the files
  above them, about 1,500 lines) restated in place with the ends
  exchanged, which replaces `ua_id_typed` and the other audited
  statements of those files, 16 in all; (b) that layer kept, and a reversed one built beside it
  through a symmetry of C5's identity types by J (`UaIdSym.v`), whose
  round trip is joined to the identity by a path, reading the path
  core unchanged; (c) maps between the two orientations at
  `Σ (X : U l), Equiv A X`, which need `isEquiv f` to be a proposition
  by identity types, a proof the core avoided (the archive's
  entry of 2026-11-20 on the route of (u5b)). Chosen: (b). Why: (a)
  removes audited headline theorems, which rule 4 of
  `selecting-work.md` leaves to the owner; (c) needs the most new
  proof; (b) adds files and changes no landed statement. The headers
  of the layer kept now say "its ends kept" where they said
  "translated". Reversing it costs the parts (t5a) onward; it stops
  being cheap once (t5d) lands. Decided under the reversible-decision
  rule; the owner may overturn it.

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

- 2026-11-21, [`../plans/d5-families.md`](../plans/d5-families.md),
  part (i7c2c): whether `redtmwf_det` and `isWfPair_isPair` move to
  `LibLogRel/LevelRedProperties.v` with the classes, as the part named
  them. Options: (a) move them, the audit then naming `LibLogRel`'s
  lemma for D3's and D5's `redtmwf_det`; (b) keep them in each
  system's `GenericDeterminism.v`, as `LibLogRel/GenericDeterminism.v`
  kept D1's, D2's and D2-W's. Chosen: (b): `redtmwf_det` is a headline
  theorem audited at D3's and D5's names, which the part was to keep,
  and `isWfPair_isPair` names each system's own `isWfPair` and
  `isPair`; only `redtywf_el` moved. Reversing it moves two lemmas and
  edits the audit's two lines; it stays cheap while nothing but the
  logical relation's pair cases reads them. Decided under the
  reversible-decision rule; the owner may overturn it.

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
