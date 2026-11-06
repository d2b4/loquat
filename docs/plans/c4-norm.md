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
  under no cofibration hypotheses is related to the readback of its
  value, a normal form of `NormalForms.v` (`NfOf.v`), and under
  hypotheses to a normal tree, as C2's `NormalTrees.v`; terms related to
  one normal form are equal (`NfOfUnique.v`). Its form, by two
  decisions of 2026-11-05 in [decisions.md](../process/decisions.md): an
  inductive family over a type closure with the relations it defines as
  indices (`Gluing.v`), after McTT's `glu_univ_elem_core` and the
  completeness model's `teq_`, replacing a step-indexed form, which
  cannot carry reflection; and C3's relation to normal forms for its
  equations, since a normal Glue type is not well typed.
  Split, each part may split further:
  - (n4b) the inductive family `glu_` of `Gluing.v` stands, with its laws,
    extensionality, substitution of dimensions and cumulativity
    (`GluingExt.v`, `GluingFamilyMove.v`, `GluingLevels.v`). Open: closure of `gl` and `gty` under
    renaming, by induction on a derivation with `gs1_ren`, `gnf_ren` and
    `tyof_ren`, between the derivations at an environment and at its
    renaming; and existence from `teq_`'s derivations, as total relations
    `fun Gamma T => exists P E, glu_ ... /\ P Gamma T`, closed under the
    family's `gty_same` and `gtm_same` by `glu_irrel`;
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
  inversion of type equality at `TEl`. `nf_of_unique_all` needs none,
  given a reading in each clause reading a type's parts (decision of
  2026-11-05 revising the relation's form), and `Gluing.v`'s clauses
  hold such a reading in `tyof` at every stage. What is left to show is
  that gluing supplies it. Expected route, untested: a glued environment
  also holds that the substitution, under the environment of the
  context, is related in the completeness model to the closure's
  environment (`csub_per`), as C1b's `glue_env` holds `nbe_env`, so that
  the fundamental lemma of that model reads `T` and the closure alike.
  (n4c)'s reflection and reification are the first to read the clauses
  as stated.
- C2's (d6) and (d7) were stated for plain terms, whose `if` motives
  have no Glue type (decision of 2026-10-23 on plain terms), and (n4),
  restating C2's (d6), meets the same `if` motives. C2 has since
  lifted plainness by (a′), and so has C3 (on 2026-11-01;
  `git log -- docs/plans/c3-plainness.md` finds that plan), so (n4)
  is stated for all terms. C4's readback takes (a′) since (n4a2), codes
  of Glue types included, its model having no need of C3's (l1), since
  `teq_glue` already holds a derivation at `equiv T B`; so (n4b)'s
  normal Glue types keep their parts as C3's `nt_glue` does (a chain at
  the faces of the cofibration and a system at `equiv T B`), normal Glue
  codes keep them as systems, and (n4c) to (n4f) follow C3's (l3) to
  (l4c).
