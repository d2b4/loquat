# Plan: reuse across the cubical rungs

Proposed 2026-11-13; the decision is the owner's (decisions.md,
2026-11-13, "waits on the owner: how the cubical rungs share code"). Its pilot,
part (p1), informed it and is done: all three routes it tried qualify,
and its outcomes select (b) (`docs/experiments/cubical-reuse.md`). The
owner decided (p2) in part on 2026-11-13 (decisions.md): route (b) for
files identical across the rungs, outside normalization and gluing.
The route for files that differ waits for (p1b). Option (d) was
adopted the same day, and (p3) runs right after (p1b), before C5's
remaining Norm parts. Delete this file in the batch that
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
  interface. `LibCubical/IsEquivTyping.v` (207 lines) declares 25
  `Variables` and 32 `Hypotheses`, the operations, rules and lemmas its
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
  variation" starts exploration from open designs, so (f) comes later,
  as the closed baseline the open routes are compared against in (p4).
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
three on two files; its note sets out what each cost. (g) is untried;
part (p1b) would try it on files that (p1) left out.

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
  normalization and gluing files stay allowed until (p5) decides.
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

- (p1b) Pilot of route (g), proposed 2026-11-13 and scheduled by the
  owner the same day (decisions.md): it runs next, before C5's
  remaining Norm parts, and is listed in the map's "Experiments" section
  as "Route (g) on C2 and C3". Budget five batches. Like (p1), it
  works on scratch copies outside the repository and changes no file
  under `theories/` and no check.
  - Question: can route (g) build C2's and C3's syntax, substitutions
    and typing judgments, and a proof by induction over each, so that
    adding the circle to C2 adds the circle's files and edits none of
    C2's, at a cost no higher than today's copies?
  - Slice: `Syntax.v` (the mutual `ty` and `tm`, and dimension
    substitution, renaming and substitution as mutual fixpoints),
    `SyntaxLaws.v` and `SubstLaws.v` (laws by `Combined Scheme`
    induction over `ty` and `tm`), `Typing.v` (the five mutual
    judgments) and `Renaming.v`, whose `judg_ren` proves renaming by
    `judg_mut` over all five, listing about 90 rules in one order. In
    C3 the circle's rules (`W_s1`, `T_base`, `T_loop`, `T_s1ind`,
    `E_loop` and others) sit inside that list. The same `apply judg_mut`
    shape recurs in `CofStability.v`, `DimStability.v`, `DimConv.v`,
    `Functionality.v` and `GluingFundamental.v`. Today's copies of the
    five files: 1,080 lines in C2 and 1,187 in C3, counted with `wc -l`
    at `d4068dd1`.
  - Features: a base (C2's formers: booleans, Π, Σ, paths and Glue,
    with `com`, `abort` and `tsplit`, over C1a's cofibrations) and the
    circle (`TS1`, `tbase`,
    `tloop`, `s1ind`, their substitution cases, typing rules and
    equations). Products: C2 as base alone, C3 as base and circle. A
    third product, base without Glue plus the circle, is a stretch goal
    that tests composing features in an order no rung has.
  - Batch 2: the three substitutions per feature, and the laws of
    `SyntaxLaws.v` and `SubstLaws.v` as per-feature cases dispatched by
    one skeleton per product, in the closure the probe chose, (g2): flat
    products, features' clauses as equations over the constructors,
    and a lemma per constructor found by hints
    (`docs/experiments/cubical-reuse-route-g.md`). A script generating a
    product's inductive types and fixpoints from the features'
    constructors and equations is written if it costs less than the
    product text it replaces. To keep a law's cost from growing with
    the constructors, try first stating a feature's cases once, as a
    definition over a law's motives (`P TBool /\ (forall A B, P A ->
    P B -> P (TPi A B)) /\ ...`), so that each law is one lemma per
    feature, as (g1)'s `_all` predicates did.
  - Batch 3: the five judgments with the rules per feature, and
    `judg_ren` as per-feature cases against stated assumptions (the
    renaming of each feature's syntax, the weakening lemmas `ren`
    uses), dispatched by a skeleton per product.
  - Batch 4, the extensibility test: build the C2 product with the base
    alone, then add the circle as a feature. Count the files of the
    base edited to take it (the aim is none), the variation points the
    base needed in advance, and any module for the base's interaction
    with the circle. The circle's rules apply the base's `com` at `TS1`
    (`E_s1ind_com`); whether they need anything of the base beyond its
    stated interface is the interaction to check.
    Then, as far as budget allows, prove the C3 product's syntax and
    judgments equivalent to today's C3 (functions both ways and their
    round trips) and transport `judg_ren`'s statement along it, which
    shows how a rung could move to (g) without editing its downstream
    files.
  - Batch 5: the note under `docs/experiments/`, with the measures of
    (p1) (lines per feature and per product, build time, attempts and
    failures with their causes, files edited to add the circle) and
    those `product-line-review.md` suggests (statement sizes, whether
    generated code is counted, the analysis strategy: feature-product-
    based). If batch 4's equivalence is unfinished it says how far it
    got.
  - Outcomes: if (g) builds both products, adds the circle without
    editing a base file, and costs no more lines than today's copies
    of the slice, it is put to the owner at (p2) as the route for files
    that prove by induction over syntax or derivations, beside the
    route (p1) selects for the rest. If it works for the syntax but not
    the judgments, it is put forward for the syntax only. If closing
    the knot (nested inductive types, hand-written induction
    principles) costs more than restating, in lines or attempts, the
    note records where, and such files stay restated or generated
    (route (e)).
  - Leaves out normalization (part (p4)), universes and C4's and C5's
    formers, the other files that use `judg_mut`, and moving any rung
    to (g); the result shows none of these.
- (p2) The owner decides on the pilots' evidence: the route, and the
  standard and check changes above. Decided in part on 2026-11-13
  (decisions.md): route (b) for files identical across the rungs,
  outside normalization and gluing, with `Parameter Inline` allowed in
  `LibCubical`'s module types; and option (d), with a near-copy
  threshold of 80% unchanged lines. Open: the route for files that
  differ, after (p1b).
- (p3) Identical files converted to route (b), with their exception
  lines removed, starting with those C5 holds. Each file is converted in
  every rung that holds an identical copy, C2 to C5 alike, since one
  functor serves them all (owner decision of 2026-11-13). Its first batch makes the
  standards change the decision allows: `check_standards.py` accepts
  `Parameter Inline` inside a `Module Type` under `theories/LibCubical/`
  and nowhere else, with a regression case, and `AGENTS.md` and
  `standards/proofs.md` say so. Each rung's `Row.v` names its aliases'
  targets in full. A file that proves by induction or inversion is
  converted only where the interface can carry what it uses as lemmas;
  otherwise it stays, with that reason in its exception line. The same
  first batch enforces option (d) in `check_standards.py` (decisions.md,
  2026-11-13): a warning on near-copies at 80% unchanged lines, and a
  failure on a new exception line for a cubical pair outside
  normalization and gluing not in the list as of the decision, each
  with a regression case. (p3) runs right after (p1b), before C5's
  remaining Norm parts (owner decision of 2026-11-13); C5's Norm then
  goes on copying C4's normalization as today.
- (p4) Experiment, budget six batches, on a small fragment (C1b-SNe's
  booleans and paths, then the circle): can normalization be built from
  parts per type former, each in its own modules over an interface (its
  clauses of evaluation and readback, its case of the gluing relation
  and of the fundamental lemma), which a rung puts together?
  - The test of extensibility: build the fragment without the circle,
    then add the circle last. Count the files outside the circle's own
    and the rung's assembly that had to change, and the existing
    theorems rebuilt or rechecked for it; the aim is zero for both.
  - The closed baseline, (f): the same fragment as one syntax under
    flags, with the circle added last in the same way, so the note can
    say what openness costs and what it saves. The open route comes
    first; the baseline takes what remains of the six batches, and if
    none remains it is the next experiment, before any decision on
    C6's normalization.
  - Outcomes: if adding the circle changes nothing outside its own
    files and the assembly, and the parts cost no more than the
    fragment restated (lines, batches, compile attempts), the open
    route is proposed to the owner for C6's normalization. If the circle forces
    edits to shared parts (a relation defined by recursion over every
    type, say), the note records which interaction forced them, and
    compares the open route's edits with the baseline's and with
    restating per rung, so the choice for C6 rests on the three.
  - Before writing it, read how the literature makes such proofs
    modular: Delaware, Oliveira and Schrijvers, "Meta-Theory à la
    Carte" (POPL 2013), and Sterling and Angiuli's gluing argument
    (arXiv 2101.11479v2), which proceeds connective by connective;
    `literature.md` gets what bears on the design. The latter was read
    in full on 2026-11-13: `product-line-review.md`, "Reading: Sterling
    and Angiuli's normalization proof", says which of its parts are per
    former and which are closed over all formers.
  - Leaves out Kan composition at the circle's interaction with Glue and
    universes, and the decision procedure.
  - 136 of the 235 cubical pairs are normalization or gluing files, so
    this decides where most of the copies go. It runs right after
    C5's Norm is done, before C6 (owner decision of 2026-11-13).
- (p5) The owner decides on (p4)'s evidence whether its route is
  adopted. If it is, the existing rungs' normalization and gluing
  copies, C2 to C5, are converted to it, not only C6's built on it,
  through (p6). If it is not, those copies are recorded as a boundary,
  with their exception reason rewritten to say so (owner decision of
  2026-11-13).
- (p6) The refactoring of existing developments, interleaved with
  other work: once (p3) is done, one (p6) batch between every two other
  batches, by `selecting-work.md`'s "Interleaved refactoring", until its
  items are done
  (owner decision of 2026-11-13). Its items, in order, each taken when
  what it waits on is decided:
  1. The D-ladder's deduplication into `LibLogRel` (the backlog's line
     of 2026-10-19).
  2. Identical cubical files that route (b) could not take in (p3),
     by the route (p1b) informs, if the owner adopts one for them.
  3. Files that differ between rungs, outside normalization and gluing:
     once the owner decides their route after (p1b), the existing ones
     in C2 to C5 are converted to it, not only new ones (owner decision
     of 2026-11-13).
  4. Normalization and gluing copies, C2 to C5, once (p5) adopts a
     route for them.
  A (p6) batch's commit message begins "Reuse (p6):", by which sessions
  count the batches since the last one. Delete (p6), and with it
  `selecting-work.md`'s "Interleaved refactoring", when its last item is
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
- Build time per rung is no worse than at `57e50c7e`.

## Risks

- Generic proofs are harder to read than concrete ones; under (b), a
  rung's `Row.v` becomes where a reader learns what the rung is.
- Under (e), the rung's files leave the source tree, which the
  standards and tools assume they are in.
- Converting files while C5's Norm is in progress conflicts with it;
  (p3) converts only C5's files outside normalization, and (p6) waits
  until C5's Norm is done.
