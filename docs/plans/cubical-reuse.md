# Plan: reuse across the cubical rungs

Proposed 2026-11-13; the decision is the owner's (decisions.md,
2026-11-13, "waits on the owner: how the cubical rungs share code"). Its pilot,
part (p1), informed it and is done: all three routes it tried qualify,
and its outcomes select (b) (`docs/experiments/cubical-reuse.md`). The
owner decided (p2) in part on 2026-11-13 (decisions.md): route (b) for
files identical across the rungs, outside normalization and gluing.
Files that differ between rungs stay restated, as near-copies under
option (d): route (g), tried by the second pilot (p1b)
(`docs/experiments/cubical-reuse-route-g.md`), is not adopted (owner
decision of 2026-11-13). Option (d) was adopted
the same day. Part (p3), the conversion of identical files, was done
on 2026-11-13: what it could not convert keeps a reason in its
exception line. Delete this file in the batch that
lands its last part, or when the owner declines it.

## The problem

Each rung of section 7 that extends another (C1c, C2, C3, C4, C5)
starts as a copy of the files of the rung below, edited for the new
type formers. Code that several rungs share moves into `LibCubical`
afterwards, when a review records the copies as a coherence defect.
This plan proposes keeping one source for each file that does not
change between rungs, so that a rung's own files are what it adds.

Copying costs the collection in three ways:

1. A fix is made once per copy. The commit `29e3dd60`, "Coherence:
   C4's route's lemmas with no reader and no audit line removed in C4,
   C5 and C2-Plain" (2026-11-11), repeats one change in three
   directories. Copies that drift apart stop being identical, and the
   duplicate check, which compares whole files, then no longer sees
   them.
2. What a rung adds is hard to see. C3's content is what the circle
   changes in typing and normalization, but it sits among 256 files
   that share their names with C2's.
3. The cost repeats with each rung. The map lists a C6 (higher
   inductive types beyond the circle); on the current pattern it would
   begin as a copy of C5's files.

Restating stays right for variants built for an experiment (C1b-SNe,
C2-Plain, C4-SNe and the like): comparing techniques is what the
vision's "Discovery over uniformity" asks of them. This plan concerns
rungs that extend a system, not variants.

## Where the branch stands

Measured on 2026-11-12 at `57e50c7e`.

Size, by `cat theories/<dir>/*.v | wc -l`:

| Directory | Files | Lines |
| --- | --- | --- |
| `CartesianPiSigma` (C1c) | 178 | 29,436 |
| `CartesianGlue` (C2) | 270 | 45,308 |
| `CartesianCircle` (C3) | 348 | 59,433 |
| `CartesianUniverses` (C4) | 633 | 110,484 |
| `CartesianTarget` (C5, in progress) | 127 | 29,630 |
| `LibCubical` | 42 | 11,763 |

Each step's files with the same name in both rungs. "Unchanged" is
the share of the later rung's lines, in those files, that `diff`
does not mark as added; it is a rough measure, and it leaves out the
later rung's files with no same-named file below.

| Step | Same-named files | Unchanged lines | Files with no partner |
| --- | --- | --- | --- |
| C1c to C2 (Glue) | 156 | about 71% | 114 of 270 |
| C2 to C3 (the circle) | 256 | about 89% | 92 of 348 |
| C3 to C4 (universes) | 244 | about 56% | 389 of 633 |
| C4 to C5, so far | 110 | about 71% | 17 of 127 |

`scripts/duplicate-exceptions.txt` lists 444 pairs of files identical
apart from their headers and imports. 235 pairs name a cubical
directory; they cover 408 distinct files, and the first file of each
pair, counted once, has 25,717 lines. Five of the pairs involve a
variant (C2-Plain, C1b-SNe, C4-SNe). 136 of the 235 pairs are files of
normalization (`Nbe*`, `Eval*`) or of the gluing relation (`Gluing*`).

The standard already forbids this: "A new variant, or a new rung, …
never copies a sibling's file" (systems-and-layers.md, owner request
of 2026-10-20), and its `LibCubical` paragraph (owner request of
2026-10-22) asks for what the rows restate to be made generic. Copies
get through because the exceptions file accepts, as the reason a file
cannot import its sibling, that it imports its own rung's modules.
Each cubical rung has its own terms, so every copy has that reason.
The D-ladder went the same way: its copies of LogRel-Coq took about 83
commits to make and then move into `LibLogRel`, and the rest of that
deduplication has been in the backlog since 2026-10-19.

## Why copying is the cheaper choice today

- A rung's terms and judgments are closed inductive types. A file about
  them is shared only if it is made generic over them
  (systems-and-layers.md, "Statements hold unchanged").
- A copied tactic script works unchanged over each rung's own
  inductive types: `inversion`, `induction`, `constructor`, `cbn` and
  `simpl` compute on that rung's constructors. A generic file gives
  this up, and needs lemmas in place of each computation.
- `LibCubical` makes files generic one at a time, with no shared
  interface. `LibCubical/IsEquivTyping.v` (207 lines, folded into
  `IsEquivTypingRow.v` on 2026-11-13) declared 25 `Variables` and 32
  `Hypotheses`, the operations, rules and lemmas its
  own proofs use, and each rung keeps a file (106 lines in C5) that
  passes those 57 arguments through a `gen` notation and restates every
  lemma with a one-line proof. Those files are identical across rungs,
  so they add exceptions of their own.
- Plans are written as ports of the rung below (`c5-norm.md`, part
  (n4), item 3: "`rbs1`, `rbs1_nf`, `tube_le`: C4's text"), and sharing
  happens afterwards, through reviews.

## Options

- (a) Keep the current practice: copy, then extract after reviews.
- (b) An interface of module types in `LibCubical` that each rung
  implements once, in a `Row.v`; a shared file becomes a functor, and a
  rung takes it with `Include`.
- (c) The same interface as a record that each rung builds once and
  passes explicitly; a class only if instance inference proves needed.
  `LibLogRel/GenericJudgments.v` uses classes because LogRel-Coq does,
  but each rung has one implementation, so nothing is left to infer.
- (d) The rule changes alone: stop accepting "imports its own rung's
  modules" as a reason for a new copy, and warn on near-copies.
- (e) One source per identical file, from which a dune rule generates
  each rung's copy with that rung's imports. The proofs keep computing
  on each rung's own inductive types, and the names stay in the rung;
  but the rung's file is no longer in the source tree, so a reader,
  coq-lsp and `check_standards.py` see it only under `_build/`, and its
  header and ledger row live with the template.
- (f) One syntax holding every type former of C5, with each rung a set
  of flags its typing judgment checks, as MetaRocq's checker flags do.
  It removes the copies by closing the world: a new former edits the
  shared syntax and adds a case to every shared proof, so every
  existing rung changes and rebuilds with it. In return Rocq checks
  each case analysis for coverage in one place, and large developments
  such as MetaRocq and LogRel-Coq keep one closed syntax. The vision's "Extension and
  variation" starts exploration from open designs, so (f) comes later:
  since 2026-11-16, as (p4)'s fallback, run only if (p4)'s feature
  pilot stopped; it ran to its budget without stopping, so the fallback
  was not run (`docs/experiments/feature-pilot.md`).
- (g) Product Lines of Theorems' recipe (Delaware, Cook and Batory,
  OOPSLA 2011; `product-line-review.md`, "Reading: Product Lines of
  Theorems"), in plain Rocq: each type former a feature whose syntax and
  typing rules keep their recursion open, over parameters standing for
  the final syntax and judgments; each rung a new inductive type tying
  the knot; and each proof by induction a set of cases per feature,
  proved against stated assumptions, which a skeleton proof per rung
  dispatches to. It is the only route that reaches files proving by
  induction over the syntax or the derivations, which (p1) left out.

(d) goes with any of the others. (b) and (c) make the shared
structure explicit but need lemmas wherever a proof computes, and (e)
covers every identical file, normalization included, but shares no
structure and keeps near-copies as they are. The pilot (p1) built all
three on two files; its note sets out what each cost. The pilot (p1b)
tried (g) on files that (p1) left out; its note sets out what (g)
cost.

## Extensibility, a first-rank measure

The aim, following the vision's "Extension and variation": adding a
type former, or a rung that extends another, adds files (the new
former's own modules, and in the new rung the file that puts its parts
together), edits no file of an existing rung and no shared file that
existing rungs use, and leaves their headline theorems as they are, so
nothing already present is rebuilt or rechecked for it. Each route
reports how close it comes: the files of existing rungs an extension
had to edit, and the theorems rebuilt for it. Routes are compared on
it together with their lines, before build time and compile attempts.
A route that needs such edits is not ruled out, and its plan names
them.

## Choosing the mechanism

The default is the least powerful mechanism that captures the reuse:
explicit binders, then one short `Section`, then a record (a class
only when inference or overloaded notation is part of the interface),
then a `Module Type` with functors only when a whole theory is reused
over several static implementations, or the module boundary is itself
what is needed. The Rocq 9.1.1 reference manual gives the semantics
these rest on: a section generalizes each declaration over the
variables it uses at `End`; classes are records found by proof search
(Sozeau and Oury, "First-Class Type Classes", TPHOLs 2008); and
modules are a second, path-based language whose signatures check
structure and, under `:`, hide definitions.

Today's mechanism has outgrown the first two steps: a call site that
rebuilds the same 57 arguments in every rung, as each `gen` notation
does, is the sign that the arguments belong in one record or
signature. A functor clears the bar for the files the pilot (p1) tried: each is
a whole theory reused over four static implementations, C2 to C5. A
record would be the smaller step and the default on even evidence, but
the pilot's outcomes preferred (b) on a tie for a reason particular to Loquat:
`Include` keeps each lemma's name in the rung's own module, where the
audit files and downstream imports find it, while a record's lemmas
live in `LibCubical` unless each rung restates them, which is the
pattern of the per-rung `gen` files that this plan removes.

## The interface, under (b)

As built (owner decision of 2026-11-13, decisions.md): one module type
per shared file or small group, chained by `Include` (`Row` to
`RowContexts` to `RowLaws`; `RowContexts` to `RowTyping` to the typing
rows), each rung implementing each one in a `Row*.v` file, and fields
moved down to `RowContexts` where the duplicate-name check requires.
The layers by type former below were the first design; the map's
experiment "Rows by layer" re-cut the rows towards them and found
that a file converted on the layers still needs a new row and fields
moved down, so the per-file rows stay (concluded 2026-11-13,
`../experiments/rows-by-layer.md`). The rows of two
rungs are near-copies but for the rung's name, which the checks do not
see; a new rung starts by writing its own.

The first design:

- `CubSyntax`: cofibrations, types, terms, renaming, substitution and
  their laws.
- `CubJudgments`: the judgments and their structural rules, over a
  `CubSyntax`.
- One extension per type former (`HasPiSigma`, `HasGlue`, `HasCircle`,
  `HasUniverses`, `HasTargetTypes`), composed with `<+` or as
  parameterized module types, so that a rung's terms appear once.

Each rung's `Row.v` declares its module with `<:`, not `:`, so the
rung's own definitions stay visible and `Print Assumptions` on an
instantiated lemma names no interface field. A shared file becomes a
functor over the smallest interface it needs, and a rung uses it in
one line:

```coq
(* CartesianTarget/ComGlueLaws.v *)
Include LibCubical.ComGlueLaws.Make (Loquat.CartesianTarget.Row).
```

Naming the rung's `Row` in full keeps the rungs' files from being
identical to each other, which the duplicate check would report.
`Include` puts the lemmas in the rung's own module, so the names that
downstream files and the audit use stay as they are: 83 of the 408
files are modules the audit files name. Under (c) the lemmas live in
`LibCubical` and those names change.

Open points under (b); the pilot settled how fields are inlined, the
build time and the `.vo` size (`docs/experiments/cubical-reuse.md`):

- Inversion lemmas enumerate a rung's constructors, so a field
  `CubJudgments` holds for C4 does not hold for C5. They go in the
  rung's extension, not the shared interface.
- Equations: `simp` and `funelim` on a rung's functions need their
  unfolding lemmas as fields.

## Changes to the standards, after the decision

- `systems-and-layers.md`: a rung restates its syntax, its judgments,
  its `Row.v` under (b), and the files whose proofs change. "Restates
  C4's syntax and judgments in the same way" goes. Variants built for
  an experiment keep the right to restate.
- `scripts/duplicate-exceptions.txt`: "imports its own rung's modules"
  stops being a reason for a new copy of a file outside normalization.
  Lines already there stay until their files are converted; lines for
  normalization and gluing files stay allowed up to C5's Norm and no
  further (owner decision of 2026-11-16): a new cubical near-copy after
  it follows the no-copy rule of `systems-and-layers.md`, naming the
  library file it waits on (`waits on`) or recording a boundary
  (`boundary:`), not the warning path through `scripts/near-copies.txt`.
- `scripts/check_standards.py`: a near-copy check, same-named files of
  two rungs of one extension chain with most lines identical, at the
  threshold of 80% unchanged lines, as a warning (decided by the owner
  on 2026-11-13 with option (d); made in (p3)'s first batch). Under
  (b), `Parameter Inline` allowed inside a `Module Type` under
  `theories/LibCubical/` (not `Axiom`); `AGENTS.md` and
  `standards/proofs.md` change with it. Decided by the owner on
  2026-11-13 with route (b) for identical files; made in (p3)'s first
  batch.
- `review-checklist.md`: a batch that adds a file over the near-copy
  threshold says in its plan what in the proof changes.

## Parts, in order

- (p2) The owner decides on the pilots' evidence: the route, and the
  standard and check changes above. Decided in part on 2026-11-13
  (decisions.md): route (b) for files identical across the rungs,
  outside normalization and gluing, with `Parameter Inline` allowed in
  `LibCubical`'s module types; and option (d), with a near-copy
  threshold of 80% unchanged lines. Files that differ stay restated,
  as near-copies under option (d); route (g) is not adopted (owner
  decision of 2026-11-13, on (p1b)'s evidence and an independent
  review of it). (p2) is decided.
- (p6) The refactoring of existing developments, interleaved with
  other work: once (p3) is done, one (p6) batch between every two other
  batches, by the refactoring slot of `selecting-work.md`, until its
  items are done
  (owner decision of 2026-11-13). Its items, in order, each taken when
  what it waits on is decided:
  1. The D-ladder's deduplication into `LibLogRel` (the backlog's line
     of 2026-10-19). Stopped by the owner on 2026-11-19
     (`docs/process/decisions.md`): no further fold that merges one
     file of an identical pair into another file of a pair within each
     system, since such folds lower the count of pairs without removing
     a copy. At stopping: 127 `identical` lines of the D-ladder in
     `scripts/duplicate-exceptions.txt` (`caf92cce`), after 122 (p6)
     batches. The remaining pairs stay in the exception lists with
     their reasons; the slot does not take this item.
  2. Normalization and gluing copies, C2 to C5, converted to version
     (i) of (p4), classes, the convention the owner adopted on
     2026-11-20 (`../standards/systems-and-layers.md`, "Classes for
     new library code"). The conversion is planned before its first
     batch, with a count of the files and pairs it touches, and where
     it is a mechanical change it follows
     `../process/mechanical-changes.md` (owner, 2026-11-20). With them, `KanTyping.v` and `KanSystems.v` are
     folded into their functors once C1b no longer uses them, as its
     gluing does today (owner decision of 2026-11-13, item (2) of the
     entry on the review of (p3)'s first thirteen batches). So is
     `ComPathTyping.v`'s section, which C1b alone uses and whose local
     `ty_dsubst1_fill` restates `FillTypingRow.v`'s (review of section
     7, 2026-11-13).
     Counted on 2026-11-20, before the first batch
     (`../process/mechanical-changes.md`, rule 2): 1,605 files named
     `Nbe*`, `Eval*` or `Gluing*` in C2 to C5 (C2 154, C3 238, C4 505,
     C5 708), 283,821 lines; 251 `identical` lines of
     `scripts/duplicate-exceptions.txt` with both files among them (C2
     and C3 92, C3 and C4 2, C4 and C5 157), and 32 more with one file
     in C1c (28) or C2-Plain (4); 341 `near` lines of
     `scripts/near-copies.txt` with both files among them; 750 of the
     files are in no pair. With
     `D='theories/(CartesianGlue|CartesianCircle|CartesianUniverses|CartesianTarget)/(Nbe|Eval|Gluing)[^/
     ]*\.v'`: `git ls-files theories | grep -cE "^$D$"`, `grep -cE
     "^identical $D $D( |$)" scripts/duplicate-exceptions.txt`, `grep
     -cE "^near $D +of $D" scripts/near-copies.txt`. The conversion
     changes source text if each rung keeps its statements, and its
     measure is copies removed. The owner's answer to the count
     (2026-11-20, option (c), a trial first): convert at most 20
     files, "ten C4 and C5 identical pairs of one subject"; report
     lines, edits and build time against the copies; put the result to
     the owner, with options (a) the sweep, (b) the identical pairs
     only, or stop. The rest of the conversion waits for that answer.
     The trial's pairs (decision of 2026-11-20 under the
     reversible-decision rule, `../process/decisions.md`): C4's and
     C5's `NbeKan`, `NbeKanBool`, `NbeKanGlueOn`, `NbeKanU`,
     `NbeKanRel`, `NbeKanExt`, `NbeKanCof`, `NbeKanMove`, `NbeKanSb`
     and `NbeKanSim`, Kan composition in the normalization model: 20
     files, 2,392 non-blank lines. Among identical pairs the ten are
     closed under imports, but for `NbeKanExt`'s import of
     `NbeKanIcomPrem`, a near-copy pair. Baseline: the ten C5 files
     use 258 names declared in C5's other files (identifiers of each
     file matching a `Lemma`, `Theorem`, `Corollary`, `Definition`,
     `Fixpoint`, `Inductive`, `Record`, `Notation`, `Let` or `Fact`
     of another C5 file outside the ten), an upper bound on the fields
     the trial's classes state; C5's other files import `NbeKan` 24
     times. Its parts:
     - (2a) The interface and the first pairs: the classes, one per
       former where a field belongs to one, with C4's and C5's
       instances, and `NbeKan` and `NbeKanRel` as library files over
       them, each rung's copies deleted and their importers pointed at
       the library; the build time of the 20 files measured before
       the first conversion, from `dune build --trace-file` over a
       build that recompiles them, and again after each part.
     - (2b) The other eight pairs, in import order.
     - (2c) The report: lines of the library files and instances
       against the copies' 2,392, the importers edited, the build
       times, the fields per class; then the question to the owner,
       with options (a) the sweep, (b) the identical pairs only, or
       stop, in `../process/decisions.md` and the backlog.
  Identical files that route (b) could not take in (p3), and files that
  differ between rungs, stay restated with their reasons: route (g) is
  not adopted (owner decision of 2026-11-13).
  Checkpoint report of 2026-11-17 (owner decision of 2026-11-16,
  decisions.md, item 3), over the 20 (p6) batches after `75e91ecc`,
  `38a61e65` to `d4e57931`. The first item continues: its rate is above
  the threshold of about 80.
  - Identical pairs retired: 3, D2's and D2-W's `SubstConsequences.v`
    and `Stability.v` and D3's and D5's `SubstitutionBasics.v`
    (`5be204eb`, `05a8570b`, `f63aa33f`); the D-ladder's `identical`
    lines went from 191 to 188.
  - Rung lines (the directories of D1 to D5 and D2-W, by
    `git show --numstat`): 5,315 removed and 3,004 added, 266 removed
    per batch (116 net), against about 160 (109 net) for the 65 batches
    until `75e91ecc`; `LibLogRel` lost 814 and gained 2,514. Removed per
    batch, in order: 302, 422, 254, 87, 352, 175, 106, 369, 701, 746,
    220, 250, 92, 421, 143, 26, 301, 198, 34, 116. The rate falls: the
    last ten removed 180 per batch (82 net), the last five 135 (48
    net), the batches that turn the Prop-valued relation's laws into
    classes adding nearly as many lines as they remove.
  - A fix to a moved lemma: a change inside the library lands there
    alone (`4e2331e5` restated a substitution law once, in four library
    files, and touched no rung); a change to its hypotheses does not
    (`69f39ca2`, splitting `SubstStability.v`'s hypothesis groups, also
    changed 8 rung files, since each rung instantiates the library's
    sections in its own `Stability.v` and `SubstConsequences.v`). The
    property classes of the pattern below are what makes such a change
    one file.
  - References by name, from dune's `.glob` files, which
    `scripts/library_refs.py` now counts (uses through a
    notation or a tactic are not counted; systems are the directories
    of `theories/` other than the libraries, `Certificates/` and the
    translation `MLTTSigmaId_WeakJ_to_MLTTSigmaId/`). Constants
    referenced by two or more systems, by one, by none: `LibLogRel`
    1,086, 101 and 1,018 of 2,205, most of the last its fields,
    constructors and schemes (its lemmas 525, 42 and 358 of 925, the
    last used only inside the library or by no name); `LibGrades` 35,
    10 and 0 of 45; `LibRen` 6 of 6 and `LibSteps` 4 of 4 by two or
    more; `LibCubical` 69, 24 and 476 of 569, its functors being reached
    through each row's `Include`, which the count does not follow;
    `LibCert` only from `Certificates/`.
  - Rung lemmas named as a `LibLogRel` lemma is, the bound on those
    whose statement repeats a library lemma's: 418 (D1 277, D2 50,
    D2-W 50, D3 10, D4 9, D5 22). 136 of them refer to the library
    lemma in their own file, the restatements and instantiations of the
    pattern below; the others refer to no library lemma of their name,
    most of them D1's own logical relation and validity, which the
    map's feature table records as restated.
  Pattern (owner's note of 2026-11-16, `docs/process/decisions.md`):
  a library lemma takes only the hypothesis groups its proof uses;
  a recurring group is a `LibLogRel` property class with one instance
  per system; only audit-listed statements are restated, other callers
  using the library's lemma, and a wrapper file of one-line proofs is
  deleted with its `identical` line; each batch's commit message
  reports the identical pairs it retired and the statements it
  restated.
  A (p6) batch's commit message begins "Reuse (p6):", by which sessions
  count the batches since the last one. Delete (p6), and with it its
  entry in the backlog's refactoring queue, when its last item is
  done or recorded as a boundary.

## Measures

- The files of existing rungs, and the shared files they use, that
  adding a type former or a rung edits, counted in its plan; the aim is
  none.
- After the decision, no new rung adds a file identical to one of the
  rung below apart from header and imports, and none over the
  near-copy threshold without a reason in its plan.
- The cubical exception pairs outside variants and normalization go to
  zero by the end of (p6).
- A fix to a shared file is one change to one file.
- Build time per rung is no worse than at `57e50c7e`. Not checked by
  dedicated timing builds since the owner's request of 2026-11-13
  (`docs/process/decisions.md`); a build time seen in a build run
  anyway may be noted.

## Risks

- Generic proofs are harder to read than concrete ones; under (b), a
  rung's `Row.v` becomes where a reader learns what the rung is.
- Under (e), the rung's files leave the source tree, which the
  standards and tools assume they are in.
- Converting files while C5's Norm is in progress conflicts with it;
  (p3) converted only C5's files outside normalization, and (p6)'s
  second item waits until C5's Norm is done.
