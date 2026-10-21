# Decision of equality for cubical normalization

## Question

C1b's Norm (`CartesianPaths/`) shows that every term equals a normal
form, by computability predicates. It does not show that the normal
form is unique, and C1b's Dec waits on that. The experiment asks how
to get uniqueness, and with it decision of equality, on the smallest
fragment where the cubical difficulty shows: C1b-SNe, whose neutral
paths reach their endpoints at `0` and `1`. The decision it informs is
how C1b's Dec is proved.

Sterling and Angiuli (arXiv 2101.11479v2, p. 12) get uniqueness for
free: their normalization function is defined on terms up to
judgmental equality (Theorem 41), it fixes normal forms (Lemma 44), so
equality is decidable (Corollary 47). A development over raw terms
must define the function on raw terms and prove that equal terms go to
the same normal form.

## Variant

C1b-SNe, `theories/CartesianPaths_SNe/`, gains a normalization
function by evaluation (`Evaluation.v`), after Hu, Jang and Pientka
(JFP 33, 2023, §§5–6), with three departures:

- A value is Kripke over substitutions of dimensions: a function from
  a stage to a reading there, a normal form at `bool` and a Coq
  function of a dimension term at a path type. A neutral path is read
  again at each stage, so that it is its endpoint wherever its
  dimension has become `0` or `1`. This is how the domain carries the
  stabilized neutrals that C1b-SNe's Tait proof reflects stage by
  stage.
- Readings hold Coq functions and no function extensionality is
  assumed, so readings and stages are compared pointwise
  (`ReadingLaws.v`, `StageLaws.v`), and every law of evaluation holds
  up to that (`EvalLaws.v`).
- Completeness (`Completeness.v`) needs no partial equivalence: C1b-SNe
  binds no term variable, so one environment, of reflected variables,
  serves every judgment, and two values are related when their
  readings are equal at every stage. The model (`Model.v`) only says
  which readings are well typed: those of a path type are functions
  whose values at `0` and `1` are its endpoints. Soundness needs no
  gluing model: C1b-SNe's Tait proof gives each term an equal normal
  form, and the function fixes well-shaped normal forms
  (`Idempotence.v`), so the normal form it computes is that one
  (`Decision.v`).

## Results

Done 2026-10-20. Every theorem is closed and listed in
`audit/Cubical.v`: completeness for terms and types, soundness,
equality iff equal normal forms, and decision procedures for equality
of terms and of types. The new files are about 1,630 lines, three
times the 540 of C1b-SNe's Tait normalization (`Computability.v`,
`Reflection.v`, `Normalization.v`), which they use rather than replace.

What carried over without trouble:

- Boundaries cost nothing: the reflection of a neutral path returns
  its type's endpoints at `0` and `1`, and the model's only condition
  on paths is that equation.
- Evaluation is structural on the syntax into Coq's function space, so
  termination needs no argument, which a normalizer by hereditary
  substitution of dimensions would (an endpoint read from a variable's
  type may hold larger neutrals than the term).
- Raw normal forms are fixed only when well shaped, which a shape
  presupposition of the judgments (`WellShaped.v`) gives without
  inversion of typing.

## Decision

C1b's Dec takes this route: a normalization function by evaluation
into values Kripke over stages, completeness by a model of well-typed
readings, and soundness from C1b's Norm and idempotence. What C1b adds
is open:

- judgments under cofibration hypotheses, whose normal forms are the
  normal trees of C1b's Norm, so reification must split over the
  hypotheses; Sterling and Angiuli remove such hypotheses by left
  inversion (Remark 48, p. 12);
- `com`, whose reading at `bool` with a stuck tube is a neutral
  carrying a system of normal forms, so normal forms of tubes must be
  made unique too (C1b's `NormalForms.v` does not require a branch to
  be stable under its equation's unifier);
- C1b's computation rule for `com` at path types.

C1b-SNe's Dec is partial: it decides equality, not yet typing.
Typing was decided later (2026-10-21) by a bidirectional checker after
C1b's, which compares types by these normal forms; it recurses on fuel,
since the motive of C1b-SNe's non-dependent `if` is recovered by a
substitution and is not a subterm.

C1b's Dec later took its soundness from a gluing model instead of from
Norm and idempotence (the reason is in `CartesianPaths/Gluing.v`'s
header), which needs no uniqueness of the normal forms of tubes. With
it, C1b decides equality under no cofibration hypotheses, and under
hypotheses by deciding it on each face that unification solves
(2026-10-21), without the normal trees of C1b's Norm.
