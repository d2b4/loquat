# Directories

What each directory under `theories/` holds and why it imports what it
does. This is reference: read the entry for the directory you work in.
The rules are in [systems-and-layers.md](systems-and-layers.md), whose
import table the entries explain.

`LibCert` holds the certificates of the map's columns, a `Decider`
for Dec (owner, 2026-10-22), the records `Consistent`,
`NonDegenerate` and `Canonical` for Cons and the record `Normalizing`
for Norm (owner, 2026-11-16). No certificate exists for Safe, Stab or Bound, whose
cells fit no common shape (owner, 2026-10-22), and none bundles several columns; adding
one, or renaming these, is the owner's to ask. `Certificates` gives one
certificate for each `present` cell they cover, from the cell's
theorems, so it imports the systems it certifies, and nothing imports
it but the audit.

`STLC_NbE` extends `STLC`: its terms, typing and reduction are STLC's,
so it imports STLC's files and adds conversion, normal forms and
normalization by evaluation.

`LibSteps` holds the facts about reduction sequences that hold for any
reduction relation, transitivity and closure under an evaluation
context; Session uses them for its cut elimination.

`LibGrades` holds the preordered semirings of grades and the grade
vectors over them, which Graded and Fuzz share for their
grades and sensitivities, and the vectors at an index that
Graded's usage substitution and NumFuzz's substitution share.

`NumFuzz` imports Fuzz's sensitivities, `Fuzz/Grade.v` and their
semiring instance in `Fuzz/Sensitivity.v`, the weighted sums of
distances in `Fuzz/Metric.v`, and the decider of their order in
`Fuzz/SensInference.v` and of their equality in `Fuzz/Checker.v`,
rather than restating them.

`LibRen` holds the lifting of a renaming of de Bruijn indices under a
binder, and its extensionality, for systems with unscoped terms.

`MLTTSigmaId` is D2, the second rung of the ladder. Its terms have
constructors that D1's lack, so a file that mentions terms is restated
in it unless `LibLogRel` holds it generic over the terms; the files
that do not mention terms come from `LibLogRel` too.

`MLTTUniverses` is D3, the third rung, built from D2's files in the
same way. `MLTTUnivalence` is D4, the fourth rung. Its terms
and judgments are D3's, so it imports `MLTTUniverses` whole, as an
extension, and adds only the axioms it assumes in the context, which
it takes from `LibLogRel` at D3's terms, as D5 does at its own.

`MLTTTarget` is D5, the target. Its terms add unit, booleans and sums
to D3's, so it is built from D3's files as D3 was built from D2's.

`MLTTSigmaId_WeakJ` is D2-W, the variant of D2 with weak J. Its terms
add J's propositional computation rule to D2's, so it is built from
D2's files in the same way. `LibLogRel` holds the files of LogRel-Coq
that do not mention terms (`Utils`, `Tactics`, `PackedPER`, the PER
tactics, `AutoSubst/core`, `AutoSubst/unscoped` and
`Syntax/BasicAst`), the parts of its syntax files that mention neither
terms nor contexts, and parts made generic over the terms
(`Syntax/ContextAccess`, the relation `in_ctx`, and
`Syntax/WellWeakening` and `Syntax/WellWeakeningLemmas`, the
well-formed weakenings, over the renaming laws of
`Syntax/RenamingLaws`); D1 to D5 and D2-W
import them from it, D3 and D5 all but `Syntax/BasicAst`, which they
restate. `MLTTSigmaId_WeakJ_to_MLTTSigmaId`
translates D2-W into D2, to prove D2-W's consistency from D2's. `MLTTTarget_to_CartesianTarget`
translates D5 into C5, toward D4's and D5's consistency under
univalence from C5's.

`CartesianInterval` is C1a, the Cartesian interval and its
cofibrations, the first sub-row of the cubical branch; the later rows
state their rules over its entailment.

`CartesianInterval_Conj` is C1a-Conj, the variant that runs the
experiment "Swan's identity type in Cartesian cubical type theory":
C1a's cofibrations with conjunction and the equality of interprovable
cofibrations, over C1a's dimension terms, whose names for cofibrations
it shadows.

`LibCubical` holds what the cubical rows restate from each other, made
generic over the terms and the judgments, which each row takes at its
own operations, judgments and rules (owner, 2026-10-22): the
laws of substitution, renaming and contexts that the rows derive from
their inductions over their syntax; the judgments at an instance by a
unifier; the premises of Kan composition and the typing of systems,
filling and coercion and of the right sides of the Kan equations of
the type formers; the typing of equivalences and their fibers; and,
generic over each row's computability too, the parts of open
computability that the rows restate, such as computable substitutions.
Each row takes the parts its syntax has, from C1b on. Since a library
imports no system, it is generic over C1a's dimension terms and
cofibrations too.

`CartesianPaths` is C1b, which extends C1a with path types and Kan
composition over booleans; its judgments use C1a's cofibrations and
entailment, so it imports them as an extension.

`CartesianPaths_SNe` is C1b-SNe, the variant of C1b that runs the
experiment "Cubical normalization": a fragment of C1b's terms with its
own judgments, without cofibrations, so it imports C1b's syntax and
its laws but not C1b's judgments.

`CartesianPiSigma` is C1c, which extends C1b with Π and Σ types. Its
terms are C1b's with more constructors, so it restates C1b's syntax
and judgments over its own terms and imports C1a, as C1b does.

`CartesianGlue` is C2, which extends C1c with Glue types; for the
same reason it restates C1c's syntax and judgments over its own terms
and imports C1a. `CartesianCircle` is C3, which extends C2 with the
circle, and restates C2's syntax and judgments in the same way.

`CartesianUniverses` is C4, which extends C3 with universes, and
restates C3's syntax and judgments in the same way.

`CartesianUniverses_SNe` is C4-SNe, the variant that runs the
experiment "Injectivity under a cubical universe": C1b-SNe's fragment
with one universe of codes, over C4's terms with its own judgments, so
it imports C4's syntax and its laws but not C4's judgments.

`CartesianTarget` is C5, which extends C4 with natural numbers, the
empty type, unit, binary sums and an identity type, and restates C4's
syntax and judgments in the same way, over C1a-Conj's cofibrations,
whose conjunction the identity type needs; it imports C1a for the
dimension terms' laws that C1a-Conj does not restate.

`FeaturePilot_Modules` holds the products of the feature pilot, part
(p4) of `docs/plans/cubical-reuse.md`, in its version of one module
type per former: each product's closed syntax, its rows of the module
types in `LibCubical/Features/`, and the proofs that assemble their
cases. Its products fill no cell of the map and it has no map row:
they are the pilot's evidence (`docs/experiments/feature-pilot.md`), on
which the owner adopted classes on 2026-11-20, and a row's cells would
be gaps that the order of work takes.

`FeaturePilot_Classes` holds the same pilot's products in its version
of one class per former: each product's closed syntax, its instances
of the classes in `LibCubical/FeatureClasses/`, and the proofs that
assemble their cases. It has no map row, for the same reason.

`FeaturePilot_Indexed` holds the same pilot's products in its version
of one syntax indexed by a feature record: the interval's values,
and each product's feature set with its names defined at it, over the
syntax and laws in `LibCubical/FeatureIndexed/`. It has no map row,
for the same reason.

`CartesianGlue_Plain` is C2-Plain, the variant that runs the
experiment "Lifting plainness from C2's Dec": C2's fragment of
booleans, `if` and Glue types, over C2's terms with its own judgments,
so it imports C2's syntax and its laws but not C2's judgments, and
C2's normalization function only to compare it with its own.
