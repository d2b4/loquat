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
      `gkan_el_code`'s `unat` of the code line from the line's equality in the model at every
      renaming and stage of its environment, by `NbeUnatOfTeq.v`'s `unat_of_teq` (decision of
      2026-11-07 in [decisions.md](../process/decisions.md)).
      `GluingKanUniv.v`'s `gkan_univ` asks the predicate at the level below at every closure, which the
      induction holds by an outer induction on the level, untested.
      At a Glue line, `gkan_glue_on` where `∀z.α` holds, and `gkan_glue_off` elsewhere, whose
      `gglue_parts_kan` the induction supplies at the parts.
      Its motive is `GluingKanMotive.v`'s `gkan_mot`; `gkan_mot_pi_parts`,
      `gkan_mot_sigma_parts` and `gkan_mot_path_parts` give `gpi_parts_kan`,
      `gsig_parts_kan` and `gpath_parts_kan` from it, and `GluingKanMotiveGlue.v`'s
      `gkan_mot_glue_parts` gives `gglue_parts_kan` at a Glue line and a Glue closure both off
      their cofibrations. `GluingKanMotiveHeads.v` unfolds a derivation at a decoding or at a
      Glue type on its cofibration (`gkan_mot_el_code`, `gkan_mot_glue_on`), and
      `GluingKanMotiveEl.v`'s `gkan_mot_head_unfold` gives the motive from the predicate at lines
      at their head and at decoding lines reading no natural code. `GluingKanMotiveLeaves.v`
      gives the motive given the naturality of the codes that decoding lines equal to the closure
      read (`gkan_mot_code_nat`), and at a neutral decoding with no hypothesis (`gkan_mot_ne`);
      `GluingKanMotiveValid.v` gives the motive over valid lines at all the leaves with no
      hypothesis. Left:
      - (n4e7e6) the induction on the line's derivation, and the rule `T_com`, over valid lines,
        by the decision of 2026-11-07 in [decisions.md](../process/decisions.md):
        `GluingKanMotiveValid.v`'s `gkan_motv` asks `gkan` at lines equal to themselves at every
        renaming and stage (`kvalid`), and holds at the leaves with no naturality hypothesis.
        `gkan_motv_pi_parts` (`GluingKanMotiveValidPi.v`), `gkan_motv_sigma_parts` and
        `gkan_motv_path_parts` (`GluingKanMotiveValidSigma.v`) and `gkan_motv_glue_parts`
        (`GluingKanMotiveValidGlue.v`) give the parts' predicates from the motive over valid
        lines, the parts' lines valid from the line's validity, or at Π by the Π clauses with no
        hypothesis on it. `GluingKanMotiveInd.v`'s `glu_kan_motv` gives `gkan_motv` at the
        closure of every derivation in `glu_`, by induction on it, given `gkan` at every closure
        at each level below, which `gkan_univ` asks. Left:
        - (n4e7e6c2) the levels and the rule `T_com`: `gkan` at every closure at each level, by
          induction on the level, from `glu_kan_motv` at the derivation `gp_line` gives of the
          line. Untested: the line's validity there, which `gkan_motv` asks; `gp_self` gives the
          line equal to itself at every stage but under no renaming, and `gp_rel` relates it at
          the renamings into well-formed contexts only, at some level. If neither suffices,
          `gkan_univ` might ask `gkan` only at valid lines.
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
