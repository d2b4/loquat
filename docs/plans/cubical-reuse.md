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
  pilot stops, with one flag over C5's newer rules rather than C4
  proved a fragment of C5 (decisions.md).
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
- (p4) A feature pilot that starts with the universe, budget fourteen
  batches (six, raised by two by the owner's correction of 2026-11-16
  to the follow-up's item B, by two more for version (iii) by the
  owner decision of 2026-11-19 on C5's Norm and (p4), and by four more
  for its four open parts, (p4g2), (p4g3), (p4e4) and (p4h), in that
  order, by the owner decision of 2026-11-20, option (a)), run after C5's Norm and before C6 (owner
  decision of 2026-11-16, decisions.md, item 4, replacing the fragment
  of C1b-SNe's booleans and paths and the circle that the decision of
  2026-11-13 gave it). Loquat favours library-based reuse over copying, and
  builds a collection of features that systems compose, not a strict
  ladder of rungs (same decision). The question: can normalization be
  built from features, each with its own modules over an interface (its
  clauses, its case of the gluing relation and of the fundamental
  lemma, and its own induction and inversion principles), which a
  system puts together?
  - The fragment: booleans and Π with their universe codes first; then
    sums, last, with their code and their Kan case.
  - Features, not a ladder: at least one product is not a prefix of
    the others. The first stage builds one, Π and its universe code
    without booleans, beside booleans and Π, so that the comparison
    below measures its assembly before the convention is chosen; the
    earlier example, booleans and sums without Π, cannot be built before
    sums, and is assembled after them, in the version the pilot goes on
    in (owner's note of 2026-11-16, item 2).
  - It stops when either of these happens, and its note says which:
    adding sums edits a file of the universe, of Π or of the booleans,
    or the definition of the relation; or the hand-written text exceeds
    the restated fragment by more than a quarter. Only the version the
    pilot continues in counts toward that quarter, not the second
    interface built for the comparison below (follow-up of 2026-11-16,
    item 7).
    The restated fragment, the quarter's baseline (owner's note of
    2026-11-16, item 2), is a list of C5's files under
    `theories/CartesianTarget/`, at the commit the pilot starts from:
    those that state the fragment's formers (booleans, Π, the universe
    and its codes for them, sums with their code and Kan case) in the
    syntax, typing, completeness model, gluing, normal forms, readback
    and fundamental lemma, and the shared files of C5's Norm that the
    pilot's features restate. The pilot's first batch writes the list
    and its count into this plan before writing any code, and the list
    does not change afterwards (it is the next bullet). Both sides are
    measured alike, over whole files, comments included: non-blank
    lines, `grep -cv '^[[:space:]]*$'`, and words, `wc -w`, summed over
    the files. The hand-written side is the pilot's files under
    `theories/`, instances, functor applications and interaction modules
    included, and no generated text. The pilot stops when its
    non-blank lines exceed 1.25 times the baseline's; the note reports
    the words too.
    "The definition of the relation" means a relation that several
    products share: writing a new product's own closed relation, as D3
    and D5 each have one, is not an edit (owner recommendations of
    2026-11-16, item 2). Nor is editing or adding an interaction module
    that names sums (next bullet) an edit to a file of the universe, of
    Π or of the booleans.
  - The baseline, written by the pilot's first batch at `703b4e5b`
    (2026-11-20) from each file's header: the 397 files of
    `theories/CartesianTarget/` below, 68,316 non-blank lines and
    804,182 words, summed over the files. A file is in when it states
    one of the fragment's formers, alone or beside others, or shared
    normalization that no former owns: contexts, renaming and
    substitution, evaluation, fuel and stages, the model's and the
    gluing relation's definitions and general laws, Kan operations in
    general, normal forms, readback, induction and the final theorems.
    Out: 390 files about the other formers only (Σ, ℕ, the empty type,
    unit, paths, Glue and equivalences, identity types and J, the
    circle); 31 of consistency, examples and the univalence
    constructions of D4's and D5's Cons; and the universe's own
    composition, `com_u`, built from Glue types and equivalences, which
    the fragment does not have. Its 29 files, 3,895 non-blank lines and
    48,057 words, are listed apart, so that a pilot that builds a
    composition in its universe compares it with them. Reading under the
    reversible-decision rule, 2026-11-20 (`docs/process/decisions.md`).
    In (`.v` omitted): Abstraction, CodeInversion, CodeOrder,
    CofStability, ComLaws, ComPiSigmaSteps, ComPiSigmaTyping,
    Computations, ConstSystems, ContextLaws, CtxConv, Determinism,
    DimConv, DimStability, Domain, DomainCom, ElimEqTyping, EvalRen,
    EvalSimilar, EvalStage, EvalStageExt, EvalSubstOrder, EvalSubstSup,
    Evaluation, FaceNormalization, FillTyping, Fuel, FuelLaws,
    FuelOrder, Functionality, Gluing, GluingAgree, GluingAgreeFamily,
    GluingAgreePair, GluingAgreeParts, GluingAgreeSum, GluingBindAt,
    GluingBoolParts, GluingBranch, GluingClauses, GluingClausesRen,
    GluingCodeBind, GluingCodeLift, GluingCodeLine, GluingCof,
    GluingComBool, GluingComRule, GluingComSumEq, GluingComSumNe,
    GluingConv, GluingConvParts, GluingEnv, GluingEnvExtend,
    GluingEnvModel, GluingEnvStage, GluingEquivPair, GluingExt,
    GluingFamilyMove, GluingFamilyRen, GluingFillAt, GluingFormTy,
    GluingFundamental, GluingIf, GluingInversion, GluingKan,
    GluingKanAll, GluingKanAt, GluingKanBound, GluingKanCode,
    GluingKanEl, GluingKanFill, GluingKanLeaves, GluingKanMotive,
    GluingKanMotiveEl, GluingKanMotiveHeads, GluingKanMotiveInd,
    GluingKanMotiveLeaves, GluingKanMotiveValid, GluingKanMotiveValidPi,
    GluingKanMotiveValidSumId, GluingKanOff, GluingKanPi,
    GluingKanPiApp, GluingKanPiFam, GluingKanPiLine, GluingKanPiModel,
    GluingKanPiPoint, GluingKanStage, GluingKanSum, GluingKanTie,
    GluingKanTieValid, GluingLevels, GluingMove, GluingPairExt,
    GluingPairRen, GluingParts, GluingPartsElim, GluingPartsStage,
    GluingPiParts, GluingPiRules, GluingPiSigma, GluingReflect,
    GluingReflectBase, GluingReflectEl, GluingReflectPi,
    GluingReflectSum, GluingReflectVar, GluingRenaming, GluingSemantic,
    GluingStageCtx, GluingSumIdExt, GluingSumIdRen, GluingSumOut,
    GluingSumPart, GluingSumPrem, GluingSumRules, GluingSumrecBranch,
    GluingSumrecHead, GluingSumrecInj, GluingSumrecMotive,
    GluingSumrecNe, GluingSumrecNeVar, GluingSumrecRule, GluingTeq,
    GluingTie, GluingTieEval, GluingTieLaws, GluingTieMove, GluingTotal,
    GluingTyRel, GluingUniv, GluingWeaken, GluingWeakenUp, Induction,
    Inversion, KanEquations, KanTyping, LiftFuel, LiftOrder,
    LiftReadback, NbeAbsCong, NbeAbsCongSumId, NbeAbsKripke, NbeAbsMove,
    NbeAbsSlots, NbeAgree, NbeBeta, NbeCanon, NbeCofLevels,
    NbeCofReadings, NbeCofSumId, NbeComBool, NbeComEl, NbeComElNe,
    NbeComRead, NbeComStage, NbeComSum, NbeComSumNe, NbeCompleteness,
    NbeCperStat, NbeCsemSubst, NbeCtx, NbeDecode, NbeDistinct, NbeElAbs,
    NbeElAbsRen, NbeElCof, NbeElPoints, NbeElPrem, NbeElUniv,
    NbeExtReadings, NbeExtSumId, NbeFundCodes, NbeFundEl, NbeFundLift,
    NbeFundMotive, NbeFundSum, NbeFundSumId, NbeFundTyEq,
    NbeFundamental, NbeFundamentalEnv, NbeHeadAt, NbeKan, NbeKanBool,
    NbeKanClause, NbeKanCodeLift, NbeKanCodePi, NbeKanCodeSumId,
    NbeKanCof, NbeKanCon, NbeKanEl, NbeKanElAny, NbeKanElLeft,
    NbeKanElNe, NbeKanElNeRR, NbeKanExt, NbeKanFill, NbeKanInst,
    NbeKanLeftSubst, NbeKanLine, NbeKanLineAll, NbeKanLineCong,
    NbeKanLineConst, NbeKanLineEl, NbeKanLineEq, NbeKanLinePi,
    NbeKanLineUniv, NbeKanMove, NbeKanPair, NbeKanPi, NbeKanPiAny,
    NbeKanPiBody, NbeKanPiLaws, NbeKanPremRb, NbeKanRel,
    NbeKanRightLayers, NbeKanRightRead, NbeKanRightStages, NbeKanSame,
    NbeKanSb, NbeKanSelf, NbeKanSim, NbeKanStages, NbeKanSum,
    NbeKanSumAny, NbeKanSumEnds, NbeKanSumInj, NbeKanSumLaws,
    NbeKanSumNe, NbeKanValid, NbeKanValidAny, NbeKanValidDsubst,
    NbeKanValidParts, NbeKanValidWf, NbeLiftReadings, NbeLineInstance,
    NbeLineStage, NbeLower, NbeNeApp, NbeNeIf, NbeNeIfStuck,
    NbeNeLayers, NbeNeSumrec, NbePer, NbePerCof, NbePerExt, NbePerHead,
    NbePerIrrel, NbePerLaws, NbePerLeft, NbePerLevels, NbePerLift,
    NbePerLiftLaws, NbePerLower, NbePerMove, NbePerRen, NbePerSb,
    NbePerSelf, NbePerShift, NbePerSim, NbePerSym, NbePerTrans,
    NbePerTransitivity, NbePerUnfold, NbeRbEl, NbeRbPi, NbeRbSum,
    NbeReach, NbeReflect, NbeReflectBool, NbeReflectNe, NbeReflectPi,
    NbeReflectSum, NbeReflectU, NbeReflectUnfold, NbeRegular,
    NbeRegularRead, NbeRelations, NbeRenLaws, NbeSat, NbeSbClo,
    NbeSbComp, NbeSbDir, NbeSbLevels, NbeSbRead, NbeSbSumId,
    NbeSemClift, NbeSemCodes, NbeSemCodesPi, NbeSemCodesSum, NbeSemCom,
    NbeSemComBool, NbeSemComPrem, NbeSemComSum, NbeSemComTypes,
    NbeSemComplete, NbeSemDsubst, NbeSemEl, NbeSemElCodes, NbeSemElLift,
    NbeSemFill, NbeSemForm, NbeSemIf, NbeSemIfStage, NbeSemJudg,
    NbeSemLiftCodes, NbeSemLiftCon, NbeSemMotive, NbeSemPi, NbeSemSplit,
    NbeSemSum, NbeSemSumrec, NbeSemSumrecBranch, NbeSemSumrecInj,
    NbeSemSumrecNe, NbeShiftCodes, NbeShiftLaws, NbeShiftNat,
    NbeShiftSumId, NbeSimClo, NbeSimDir, NbeSimLevels, NbeSimNe,
    NbeSimS1, NbeSimSumId, NbeSlotCof, NbeSplit, NbeStageCases, NbeStat,
    NbeStatGlue, NbeStatPi, NbeStatSum, NbeStatTeq, NbeSubst,
    NbeSubstWk, NbeSumComInj, NbeSumGlue, NbeSumHead, NbeSumIdLaws,
    NbeSumOut, NbeSumOutPart, NbeSumPart, NbeSumPartLater, NbeSumPrem,
    NbeSumRel, NbeSumStab, NbeSumVar, NbeUnatOfTeq, NbeUnatStages,
    NbeUrbCodes, NbeValidDeep, NbeValidForm, NbeValidSubst, NfOf,
    NfOfClauses, NfOfCtx, NfOfInv, NfOfInvNe, NfOfLift, NfOfNbe,
    NfOfRen, NfOfUnique, NfOfUniqueLaws, NormalForms, Presupposition,
    ReadingLaws, ReadingOrder, ReadingReq, Reduction, RenLaws, Renaming,
    Row, RowComPiSigmaSteps, RowComPiSigmaTyping, RowComputations,
    RowContexts, RowCtxConv, RowFillTyping, RowKanTyping, RowLaws,
    RowTyping, Shapes, Similarity, Soundness, StageLaws,
    SubjectReduction, SubstLaws, SubstOrder, SubstOrderLaws,
    SubstOrderSup, Substitution, SumTyping, Syntax, SyntaxLaws, Typing,
    TypingInversion, TypingLaws.
    The universe's composition, apart: ComU, ComUTyping, GluingCoeEquiv,
    GluingCoeFun, GluingCoeFunTy, GluingCoeIsEquiv, GluingComUGiven,
    GluingComUParts, GluingEquivCodes, GluingIsEquivLine,
    GluingIsEquivPoint, GluingKanUniv, NbeKanCoeEquivPair,
    NbeKanCoeEquivRefl, NbeKanCoeEquivSnd, NbeKanCoeFun,
    NbeKanCoeIsEquiv, NbeKanIsEquiv, NbeKanIsEquivFun,
    NbeKanIsEquivLine, NbeKanU, NbeKanUCong, NbeKanUEquiv, NbeKanUFun,
    NbeKanUGlueOff, NbeKanUHyps, NbeKanUReduce, NbeKanUniv,
    NbeKanValidEquiv.
  - A third version (owner decision of 2026-11-19 on C5's Norm and
    (p4), in `decisions.md`): the first deliverable builds, beside (i)
    classes and (ii) per-former module types, (iii) one syntax indexed
    by a feature record, each optional former's constructors and rules
    guarded by its feature and every lemma proved once for all feature
    sets, each product a feature set whose audited names are defined at
    it. (iii) goes as far as (i) and (ii), then through sums; the stop
    criterion above does not apply to it. Its note counts the edits
    that adding sums makes to its shared files, the guard form chosen
    (boolean equations or `SProp`), the lines spent on guards, the cost
    of the product that is not a prefix, and the measures of item 3 of
    the mechanism decision. The pilot continues in (i) or (ii) by its
    tie rule; (iii) is evidence for (p5).
  - Interaction modules (same recommendations, item 3): a file that
    needs the constructors of two features belongs to neither; it is an
    interaction module, named for both. The note counts the interaction
    modules each added former required.
  - Cofibrations are a parameter (same recommendations, item 4): the
    pilot's features take their dimension terms, cofibrations and
    entailment as a parameter, and import neither `CartesianInterval`
    nor `CartesianInterval_Conj`. The note says whether the features
    instantiate at both cofibration languages, or why one was enough.
  - The note reports in three layers, each saying what adding a former
    edited in it (same recommendations, item 1): the interface and
    typing; the per-former cases of the gluing relation and of the
    fundamental lemma; and the closed parts, normal forms, readback and
    the final induction.
  - The note compares the result with C5's Norm, where 70 commits were
    copying and 107 were new mathematics (the relaying session's count
    at `75e91ecc`).
  - Before writing it, read how the literature makes such proofs
    modular: Delaware, Oliveira and Schrijvers, "Meta-Theory à la
    Carte" (POPL 2013), and Sterling and Angiuli's gluing argument
    (arXiv 2101.11479v2), which proceeds connective by connective;
    `literature.md` gets what bears on the design. The latter was read
    in full on 2026-11-13: `product-line-review.md`, "Reading: Sterling
    and Angiuli's normalization proof", says which of its parts are per
    former and which are closed over all formers.
  - The universe part follows Sterling's thesis, *First Steps in
    Synthetic Tait Computability* (CMU-CS-21-142, 2021), chapter 7,
    which extends Sterling and Angiuli's proof to a cumulative hierarchy
    of univalent universes ((7.0∗1), PDF p. 159; owner's note of
    2026-11-16, item 1). Universes bring neutral types, and the thesis's
    predicate `isPi`, by which it proves Π's normal type constructor
    injective, has a boundary case at the lifted neutral type,
    `isPi(up⋄ₙ[φ](A, A_φ)) = ∃_ : φ. isPi(A_φ)`, as at Glue (§7.2.2, PDF
    pp. 166–167). So the pilot's fragment, with universes and no Glue,
    meets a boundary case in its closed layer: Glue's is not the only
    one. C4 meets the boundary otherwise. Its injectivity under no
    cofibration hypotheses compares normal forms as raw syntax, where a
    neutral type and a Π type have different heads
    (`CartesianUniverses/Injectivity.v`), and under hypotheses it moves
    to the unifier of each face, where none remain
    (`InjectivityFaces.v`); the boundary is met once there, for every
    former, not as a case of each former's predicate. The pilot's
    closed layer should expect the case in one of the two forms, and
    the note says which it took.
  - Leaves out the decision procedure.
  - 136 of the 235 cubical pairs are normalization or gluing files, so
    this decides where most of the copies go.
  - Its first deliverable, within its batches, is its interface
    convention, decided on evidence (owner decision of 2026-11-16,
    item B of the follow-up as corrected the same day, decisions.md):
    the same per-former interface is built twice on the first stage,
    booleans and Π with their universe codes, and both versions are
    carried through the per-former laws and one shared case (the
    gluing relation's case for Π, or the fundamental lemma's).
    (i) Classes: one class per type former for its names, computation
    equations and laws, consumed in sections, after `LibLogRel`
    (`TermFormers.v`'s `Has*` classes and per-former law classes such
    as `BaseFormerLaws`). (ii) Module types: one module type per type
    former, with functors for the shared files, after `LibCubical`'s
    route (b), but each field declared once, in its former's module
    type, not again in each shared file's module type as `LibCubical`
    does today (its 50 module types declare 2,989 `Parameter Inline`
    fields, 839 of them distinct; `ty` alone is declared 36 times).
    Route (b) stays decided for the files it covers; which mechanism
    new library code uses is what this deliverable decides. For each
    version the note gives: its place in the build order, first or
    second, since the first serves the second as an example, and where
    the second-built version wins on hand-written lines, compile
    attempts or errors by a small margin, the note says so and does not
    count that as separating the two (owner request of 2026-11-16); the
    fields per former and how often each
    is declared; the hand-written lines and words, instances or functor
    applications included; the equations needed where `cbn` stopped,
    and the proofs that changed because of them; compile attempts and
    compile time per file, as seen in the batches' own builds, with no
    dedicated timing builds; what an error looks like when an instance
    or a field is missing, one example each; and what assembling a
    product that is not a prefix (Π and its universe code without
    booleans, above) requires. Three things to watch in the comparison (same
    recommendations, item 5): shared definitions, counted as the product
    files that unfold a definition from a shared file, since under
    module types `Include` gives the product its own copy of the body
    while under classes it sees the library's; the instance form, since
    under classes a shared lemma applies the instance variable as the
    function, where a goal stated through the method's name defeats
    `setoid_rewrite` and goals mix the two forms; and a shared base
    under module types, where the per-former module types take the base
    syntax as a parameter, since including it in each makes them
    impossible to combine. The pilot then goes on, with sums and their
    Kan case, in the version the measures favour, and the note records
    why; the owner may overturn the choice at (p5). If the measures do not
    separate the two, it goes on with (ii), which extends the route
    already chosen. Induction and inversion principles take away
    inversion uses but not computation-rule fields (equations such as
    `ty_dsubst (TPi A B) = …`), so they do not bound the fields.
    Converting `LibCubical` to either convention is not part of the
    pilot. Per-former law classes take no superclasses, since the known
    cost of classes at scale comes from inheritance lattices; and if the
    product that is not a prefix shares a carrier type with another
    product, the note says how their instances were kept apart, since
    Rocq does not enforce one instance per type (follow-up of
    2026-11-16, items 8 and 9).
  - The first deliverable's open parts, one batch each, in order (split
    of 2026-11-20). The stage's formers are the booleans, Π, the
    universes (`TU`, `TEl`, `cU`, `clift`), the codes `cbool` and `cpi`
    as interaction modules, and Kan composition (`com`, `abort`,
    `tsplit`) as a former of the base; its products are booleans and Π
    with their codes, over C1a-Conj's interval, and Π with its code
    without booleans, over C1a's. Version (ii) is built first, at the
    syntax layer: its module types and each former's cases of the laws
    of C5's `SyntaxLaws.v` in `theories/LibCubical/Features/`, its
    products in `theories/FeaturePilot_Modules/`.
    - The parts after the syntax layer, each in the three versions in
      one batch, version (i) generated from (ii) by a script and fixed
      by hand (split of 2026-11-20, second and third passes), sums in
      two. The four open parts below take the last four of the
      pilot's fourteen batches (owner decision of 2026-11-20).
      - (p4g) Sums, with their code and Kan case, through the same
        layers, in (ii), which the measures favour by the tie rule
        above ((i), built second, takes 2 to 12 % fewer lines a
        layer), and in (iii); split in three (2026-11-20), the products
        being booleans and sums with their codes, without Π, in both:
        - (p4g2) Sums' typing rules, their code's and their Kan case's
          (C5's `E_com_inl` and `E_com_inr`) included, in
          files of their own, and their cases of the stability under
          renaming; the products' typing and renaming.
        - (p4g3) Sums' case of the fundamental lemma over the model as
          a parameter, as Π's.
      - (p4e4) Each former's cases of the judgments' stability under
        cofibrations and dimension substitutions (C5's
        `CofStability.v` and `DimStability.v`), which discharge the two
        hypotheses that the products' renaming takes, that a context
        stays well formed under one more cofibration and past a
        dimension binder (`docs/process/decisions.md`, entry of
        2026-11-20 on (p4e3)). After (p4g), which does not need
        it.
      - (p4h) The pilot's note under `docs/experiments/`, with each
        layer's measures from the commit messages of its batches.
    Each version's shared files are under `theories/LibCubical/`, where
    a module type's `Parameter Inline` fields are allowed, and its
    products in a directory of their own with no map row (reading of
    2026-11-20 under the reversible-decision rule,
    `docs/process/decisions.md`).
  - Route (g2), flat products whose features state their clauses as
    equations (`docs/experiments/cubical-reuse-route-g.md`), is a
    candidate way to close the pilot's products, not a reversal of the
    decision of 2026-11-13 not to adopt route (g) (same follow-up, item
    C). Its pilot code was never committed; a copy kept outside the
    repository, under the user's cache directory and named for route
    (g)'s pilot and 2026-11-13, was built against `7caf3031` and may
    not build against today's tree. Its measured cost at the two products built, against
    today's copies: 3% more lines by hand for the syntax and 8% more
    words for the judgments, or 36% more lines and 86% more words with
    the generated text counted (the note's "Verdict"). "Cheaper from the
    third product" is that note's projection, and holds only if the
    build generates the products. Of that decision's reasons, the third
    (C4's universe rules untested) is what this pilot now tests; the
    fourth (committed products state every rule twice, and generated
    ones leave the source tree) stands at any number of systems. If the
    pilot uses (g2), its note says which of the two it chose and what
    that cost, for the owner's decision at (p5).
  - The fallback, flags (f), with its own budget of six batches, run
    only if the pilot stops (same decision, item 5, rescoped by the
    follow-up's item A): option (f) as described below, one syntax with
    each system a set of flags. C5's 53 newer typing rules are gated
    behind one flag, and the flag-off system's Safe and Norm are
    derived from C5's, with `cand` allowed in its cofibrations. It
    stops if the flag-off system's Norm needs cases reproved with the
    flag off. It proves nothing about C4's existing files: C4 and C5
    differ in their terms (`ty`, `tm`) as well as their cofibrations
    (C4's from `CartesianInterval`, C5's from `CartesianInterval_Conj`,
    whose `ccanon` writes `cand` even for a cofibration without one),
    so proving C4 a fragment of C5 needs translations of terms,
    cofibrations and normal forms, about 3 to 5 of the six batches.
    Linking C4's files is a separate later item, not part of the
    fallback; its cheap first step is entailment's conservativity on
    cofibrations without `cand`, through the two libraries'
    `entails_sound` and `entails_complete`. The fallback replaces the
    closed baseline's taking what remained of the pilot's batches;
    it is not run if the pilot succeeds, since a collection of features
    is the aim.
  - The note also records, for each version, the four measures of
    item 3 of the owner's decision of 2026-11-19
    (`docs/process/decisions.md`): (p4) reports and continues, and the
    owner adopts the convention at (p5).
- (p5) The owner decides on (p4)'s evidence whether its route is
  adopted. If it is, the existing rungs' normalization and gluing
  copies, C2 to C5, are converted to it, not only C6's built on it,
  through (p6). If it is not, those copies are recorded as a boundary,
  with their exception reason rewritten to say so (owner decision of
  2026-11-13). Two rules wait for the owner's decision here, recorded
  and not yet adopted (owner recommendations of 2026-11-16, R2 and R7):
  an interface states each type former's fields once, in that former's
  own class or module type; and new library code follows the
  convention the owner adopts at (p5), existing `LibCubical` module
  types being converted only when a batch touches them for another
  reason. Until (p5) no file under `theories/` changes mechanism; at
  (p5) the owner adopts one convention for new library code in
  `LibLogRel`, `LibCubical` and any later library, on the evidence of
  (p4) and of the experiment "Generic files on the D-ladder", and the
  second rule's clause on existing module types extends to `LibLogRel`
  (owner decision of 2026-11-19, items 1, 2, 4 and 7).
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
  2. Normalization and gluing copies, C2 to C5, once (p5) adopts a
     route for them. With them, `KanTyping.v` and `KanSystems.v` are
     folded into their functors once C1b no longer uses them, as its
     gluing does today (owner decision of 2026-11-13, item (2) of the
     entry on the review of (p3)'s first thirteen batches). So is
     `ComPathTyping.v`'s section, which C1b alone uses and whose local
     `ty_dsubst1_fill` restates `FillTypingRow.v`'s (review of section
     7, 2026-11-13).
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
  - References by name, from dune's `.glob` files (uses through a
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
