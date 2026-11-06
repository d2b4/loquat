# Plan: C4's Norm

The parts left of C4's Norm (`CartesianUniverses/`), moved from the
backlog on 2026-10-23 with the owner's decision of that date
([decisions.md](../process/decisions.md)). Delete this file in the
batch that lands its last part. Each part leaves `make verify` green
and may split further.
Landed parts are in `git log -- theories/CartesianUniverses`.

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

- (n4) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree,
  as C2's `NormalTrees.v`. By the decision of 2026-11-05 on its form, a
  relation by levels, indexed by the type's reading, its equations at
  the normal type, as C4-SNe's `Computability.v`. Split, each part may
  split further:
  - (n4b) the relation: its clauses, extensionality in the readings,
    and closure under substitutions of dimensions and renamings, after
    C4-SNe's `Computability.v` and C3's `Gluing.v`, `GluingS1.v` and
    `NfOf.v`;
  - (n4c) closure under equal types and reflection, after C4-SNe's
    `ComputabilityLaws.v`, `ReflectionLines.v` and `Reflection.v`, and
    C3's `GluingConv.v` and `GluingReflection.v`;
  - (n4d) the semantic rules of the type formers and the codes, after
    C4-SNe's `CompRules.v` and `CompCodes.v`, and C3's `GluingPiSigma.v`,
    `GluingPaths.v`, `GluingGlue.v`, `GluingIf.v` and `GluingS1Rules.v`;
  - (n4e) composition, after C3's `GluingCom*.v`;
  - (n4f) the fundamental lemma and soundness, after C3's
    `GluingFundamental.v` and C4-SNe's `CompFundamental.v` and
    `Soundness.v`, and normal trees, after C2's `NormalTrees.v`.

## Open

- Untested, from the decision of 2026-10-22: that gluing needs no
  inversion of type equality at `TEl`. The experiment did not show
  whether codes of Glue types, whose decodings compute only at their
  faces, keep injectivity free of an argument over codes.
- C2's (d6) and (d7) were stated for plain terms, whose `if` motives
  have no Glue type (decision of 2026-10-23 on plain terms), and (n4),
  restating C2's (d6), meets the same `if` motives. C2 has since
  lifted plainness by (a′), and so has C3 (on 2026-11-01;
  `git log -- docs/plans/c3-plainness.md` finds that plan), so (n4)
  is stated for all terms, and C4's readback and model take (a′) as C2's parts (l1) to
  (l4b) do, codes of Glue types under `TEl` included; it is re-split
  when planned, now that (n3d8g7c4a2a) reads a Glue code on its
  cofibration as its part's.
