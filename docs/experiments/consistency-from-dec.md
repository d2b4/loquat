# Consistency from Dec, on C1c

## Question

C2's Cons waits on a design question (backlog, 2026-10-22): the model
of closed terms that proves C1c's consistency does not extend to Glue
types as it stands. One option the backlog lists, route (ii), derives
consistency from a completeness model of C2's Dec instead, once that
Dec exists. The experiment asks what that derivation costs and what
it needs, on C1c (`CartesianPiSigma/`), where both proofs can sit side
by side: consistency from the model of closed terms
(`Consistency.v`, present since C1c's Cons) and from the completeness
of normalization by evaluation (`NbeCompleteness.v`, part of C1c's
Dec). It informs route (ii) of C2's Cons question, and C4's, before
either relies on it. Owner request of 2026-10-22, relayed by another
session.

## Variants

Both prove `~ tm_eq [] [] ttrue tfalse TBool`, in the same directory.

- `Consistency.v`'s `consistency`: by the soundness of the judgments in
  the model of closed terms (`judg_sound`), at the empty substitution,
  where `true` and `false` are not related at `bool`.
- `ConsistencyNbe.v`'s `consistency_nbe`, added by this experiment: by
  `nbe_complete`, equal terms read back, at some fuel each, to one
  normal form; `norm` computes on `ttrue` and `tfalse` at every fuel,
  giving `None` at 0 and the constant itself above it, so `cbn` and
  `congruence` close every case.

## Measures

- `ConsistencyNbe.v`: 30 lines, of which the proof is three; it adds
  nothing to C1c's Dec, which it uses as it is.
- `Consistency.v`: 297 lines, of which `consistency` is five and
  `judg_sound`, with its lemmas, the rest; over the model of closed
  terms, the 15 files `Model*.v` (2291 lines).
- The model is not there for consistency alone: `NormalForms.v`
  re-exports `Model.v`, `GluingCom.v` and `NbeKanLineAll.v` import
  it, and canonicity (`Canonicity.v`, through `ClosedComputability.v`)
  builds on `Consistency.v`. In C1c, so, the new route saves no file.
- The completeness it rests on is the fundamental lemma of C1c's
  evaluation model, the `Nbe*.v` files and `Evaluation.v`, about 11700
  lines, written for Dec.
- Effort: one batch; the proof went through at the first attempt.

## What broke or surprised

Nothing broke. Two facts carried the proof, and route (ii) needs both
for C2:

- the normalization function computes by `cbn` on closed constants,
  at any fuel, so the fuel that completeness hides costs one case
  split per side;
- the readback of `true` and of `false` are distinct constructors,
  which `congruence` sees; this holds whenever readback returns the
  constant itself.

Completeness gives consistency but not canonicity: that every closed
boolean equals `true` or `false` needs the soundness of the
normalization function (C1c's gluing, `Gluing*.v`) and a
classification of closed normal booleans, neither attempted here.

## Verdict

Consistency follows from the completeness of normalization by
evaluation in a few lines, so route (ii) of C2's Cons costs exactly
C2's completeness model, which is part of C2's Dec, and nothing more.
That model waits on the design question for C2's Dec (backlog,
2026-10-22: how readback treats Glue types), so route (ii) does not
unblock C2's Cons ahead of C2's Dec; it removes the need to extend
the closed model to Glue types for consistency alone. Canonicity, the
other half of C1c's Cons cell, still needs a model or a soundness
argument. Confidence is high for consistency, since the proof is
complete on C1c; evidence that would change the verdict is a C2
readback that does not compute on closed constants, such as one that
leaves Glue types' parts unevaluated at type `bool`.
