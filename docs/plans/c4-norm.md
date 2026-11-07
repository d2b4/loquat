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
  - (n4e) composition, after C3's `GluingComAt*.v`, by induction on the
    line's derivation in `glu_`, since a code's decoding has no bound in the
    line's size (decision of 2026-11-06 in
    [decisions.md](../process/decisions.md), which gives the motive). Split,
    each part may split further:
    - (n4e7) the induction, and with it the rule `T_com`, by `GluingComRule.v`'s `gsem_com_of_kan`.
      The cases at Π, Σ and path lines take their parts' predicates as
      `gpi_parts_kan`, `gsig_parts_kan` and `gpath_parts_kan`, at the swapped or
      lifted line, at every later stage of the environment, so the induction has to
      read a part at those stages.
      `gkan_el_code`'s `unat` of the code line from the universe's `urel`, untested.
      `GluingKanUniv.v`'s `gkan_univ` asks the predicate at the level below at every closure, which the
      induction holds by an outer induction on the level, untested.
      At a Glue line, `gkan_glue_on` where `∀z.α` holds, and `gkan_glue_off` elsewhere, whose
      `gglue_parts_kan` the induction supplies at the parts.
      Its motive is `GluingKanMotive.v`'s `gkan_mot`; `gkan_mot_pi_parts`,
      `gkan_mot_sigma_parts` and `gkan_mot_path_parts` give `gpi_parts_kan`,
      `gsig_parts_kan` and `gpath_parts_kan` from it, and `GluingKanMotiveGlue.v`'s
      `gkan_mot_glue_parts` gives `gglue_parts_kan` at a Glue line and a Glue closure both off
      their cofibrations. Split, each part may split further:
      - (n4e7e5) lines whose head is not their derivation's. `GluingKanMotiveHeads.v` unfolds a
        derivation at a decoding or at a Glue type on its cofibration (`gkan_mot_el_code`,
        `gkan_mot_glue_on`), and a Glue line on its cofibration by induction on the line
        (`gkan_mot_glue_unfold`). Split, each part may split further:
        - (n4e7e5b) a decoding line of a code, through `gkan_el_code`, at the abstraction of the
          code's decoding; a code reads a type at its head (`cheads`), neither a decoding nor a
          Glue type on its cofibration, so the unfoldings of a line end if the abstraction keeps
          that head, untested;
        - (n4e7e5c) the leaves at bool, the circle, a universe and a neutral decoding;
      - (n4e7e6) the induction on the line's derivation, and the rule `T_com`;
  - (n4d7b3) `s1ind` at a stuck composition and the rule `T_s1ind`, after C3's
    `GluingS1ind*.v`, which reads composition at every line;
  - (n4f) the fundamental lemma and soundness, after C3's
    `GluingFundamental.v` and C4-SNe's `CompFundamental.v` and
    `Soundness.v`, and normal trees, after C2's `NormalTrees.v`. Its
    motive at `wf_ty` holds, at a Glue type, its parts' judgments too, which
    `gsem_T_glue` and `gsem_T_unglue` read.

## Open

- Untested, from the decision of 2026-10-22: that gluing needs no
  inversion of type equality at `TEl`. `nf_of_unique_all` needs none,
  given a reading in each clause reading a type's parts (decision of
  2026-11-05 revising the relation's form), and `Gluing.v`'s clauses
  hold such a reading in `tyof` at every stage. `GluingEnv.v`'s `genv_ty_rel`
  relates an instance of a type to its closure, which gives `nbety`
  (`GluingPiParts.v`'s `genv_nbety`), and the semantic rules of the type
  formers and the codes supply `tyof` so. What is left to show is that the
  fundamental lemma of (n4f) can read them, composition's rule of (n4e)
  included.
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
