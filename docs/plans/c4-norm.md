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
  - (n4d) the semantic rules of the type formers and the codes, after
    C4-SNe's `CompRules.v` and `CompCodes.v`, and C3's `GluingPiSigma.v`,
    `GluingPaths.v`, `GluingGlue.v`, `GluingIf.v` and `GluingS1Rules.v`,
    by the decision of 2026-11-05 in
    [decisions.md](../process/decisions.md) on how gluing supplies a
    type's reading, split:
    - (n4d2) the clauses read `gtie` (`GluingTie.v`), by the decision of
      2026-11-05 on what a Glue type's parts hold, split:
      - (n4d2b) what moving the clauses along `glu_agree` asks, in a new
        file with no clause changed (untested): a type related to a closure
        at every stage and renaming (`gty_rel`); `gtie` moved along it to a
        computation related to the first at every stage and renaming; and a
        Π type's relation closed under renaming, after `cper_pi_iff`;
      - (n4d2c) the clauses: `gfam` holds `gty_rel` of its domain; `gfam`,
        `gpi_tm` and `gsigma_tm` ask `gtie` of their arguments;
        `gglue_parts` holds, at each stage where its cofibration holds,
        `gty_rel` of the function type and `gtie` of the function; `greif`,
        `gl_unglue` and `gl_equiv_app` take `gtie` of the term, and
        reification passes it down by `GluingTieLaws.v` and, at a Glue
        type's `unglue`, by `GluingTieGlue.v`'s `gtie_unglue`;
    - (n4d3) glued substitutions and the semantic judgments, after C3's
      `GluingEnv.v` and `GluingSemantic.v`, a glued substitution holding
      `csub_per` from the context's environment to the closure's at every
      stage and renaming; with variables, booleans and conversion;
    - (n4d4) Π and Σ; (n4d5) paths; (n4d6) Glue types; (n4d7) `if` and the
      circle; (n4d8) the universes and the codes.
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
  that gluing supplies it, by (n4d)'s route, of which `GluingTie.v` and
  `GluingTieLaws.v` are in. Reflection and reification (`GluingReflect.v`)
  read the clauses as stated and take `tyof` from them, so they do not
  test this; (n4d3) is the first that must supply it.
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
  codes keep them as systems, and what is left of (n4) follows C3's (l3)
  to (l4c).
