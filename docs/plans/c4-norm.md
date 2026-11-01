# Plan: C4's Norm

The parts left of C4's Norm (`CartesianUniverses/`), moved from the
backlog on 2026-10-23 with the owner's decision of that date
([decisions.md](../process/decisions.md)). Delete this file in the
batch that lands its last part. Each part leaves `make verify` green
and may split further; the parts landed, (n1) to (n3b), are in
`git log -- theories/CartesianUniverses`.

## Route

By the decision of 2026-10-22 on the design question for (n3b),
McTT's route: normalization by evaluation after C2's Dec, parts (d1)
to (d6) (`git show bd7aa07:docs/plans/c2-dec.md` keeps that plan), and
C4-SNe's domain, in which a code reads as the type it decodes to, with
soundness by gluing. The experiment "Injectivity under a cubical universe"
(`docs/experiments/cubical-universe-injectivity.md`) found this route
gives the no-confusion and injectivity of type formers on C4-SNe's
fragment, which has no Kan composition and no Glue types.

## Parts left

- (n3b) The domain, with the readings of codes and of Glue types, and
  evaluation and readback by fuel, landed: a code reads as the closure
  of its decoding, reflection at `TEl c` evaluates `c`, and a
  composition at `TEl c` reads the code line and composes at its
  decoding, its term variables valued by paths along the line
  (`Evaluation.v`'s `vcom_el`), or is neutral at a neutral code.
- (n3c) The laws of evaluation, after C3's (d2), with reflection and
  the projections by fuel, and `vcom_el`'s change of environment.
  Split after C3's (d2a) to (d2d):
  - (n3c1) the order of readings and monotonicity in the fuel
    (`FuelOrder.v`, `Fuel.v`);
  - (n3c2) the laws of readings and evaluation under renaming
    (`ReadingLaws.v`, `RenLaws.v`, `EvalRen.v`);
  - (n3c3) under stages (`StageLaws.v`, `EvalStage.v`,
    `EvalStageExt.v`);
  - (n3c4) similarity (`Similarity.v`, `EvalSimilar.v`).
- (n3d) The completeness model, with clauses at `TU l` and `TEl a`,
  and its fundamental lemma.
- (n4) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree,
  as C2's `NormalTrees.v`.

C4's Dec then follows as C2's does. Each part restates C2's files of
the same part with the circle as C3's Dec restates them
(`git show 951fa66:docs/plans/c3-dec.md` keeps that plan), so each
starts once C3's part of the same number has landed (decision of
2026-10-23 on the order): (n3b) after C3's (d1), (n3c) after its (d2), (n3d) after its (d3) and (d4), and
(n4) after its (d6).

## Open

- Untested, from the decision of 2026-10-22: that gluing needs no
  inversion of type equality at `TEl`. The experiment did not show
  whether codes of Glue types, whose decodings compute only at their
  faces, keep injectivity free of an argument over codes.
- C2's (d6) and (d7) are stated for plain terms, whose `if` motives
  have no Glue type (decision of 2026-10-23 on plain terms); (n4),
  restating C2's (d6), meets the same `if` motives. The experiment on
  lifting plainness (map, "Experiments") ended 2026-10-31 without
  planning the lift, and C3's Dec continues for plain terms
  (decisions.md, 2026-10-31), so (n4) is stated for plain terms too,
  and says what plainness means for codes of Glue types under `TEl`.
