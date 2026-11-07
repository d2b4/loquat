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
  - (n4d7b3) `s1ind` at a stuck composition and the rule `T_s1ind`, after C3's
    `GluingS1ind*.v`, which reads composition at every line. A term glued
    and tied to a stuck composition has its tube and base glued and tied
    to the reading's (`GluingS1Stuck.v`), and so the premises at the
    circle in `s1ind_comt`'s environment and its filler glued and tied
    at every point (`GluingS1indFill.v`); the motive is glued and valid
    along `s1ind_comt`'s line (`GluingS1indLine.v`), and its composition's
    premises hold in the model (`NbeS1indComPrem.v`), so that, given the
    `s1ind`s of its tube and base glued and tied, the composition is glued
    by `gkan_all` (`GluingS1indCom.v`). Split:
    - (n4d7b3d) the induction on `gs1` and the rule `T_s1ind`. Its motive
      reads the rule at the context extended by the scrutinee
      (`GluingS1indIh.v`'s `s1ind_ih`, with its case at a normal form).
      Split:
      - (n4d7b3d3) the motive at a stuck composition, and so the induction on
        `gs1`. `NbeHcomS1ind.v`'s `rcof_s1ind_hcom` relates the `s1ind` of the
        variable to `s1ind_comt`'s reading at the scrutinee's stage only, where
        the composition is stuck, and moving `gl_s1ind_comt` to the motive
        asks the relation of the model at every later stage. Split:
        - (n4d7b3d3b) `s1ind_comt`'s reading under its environment related, at
          the motive at the environment extended by the scrutinee, to the
          `s1ind` of the variable there. Untested route: `NbeS1indGlue.v`'s
          `cper_s1ind_hcom` at the extended context, as `NbeS1indSide.v`
          applies it, and the reading there moved to the reading at the
          context by a renaming past `s1ind_comt`'s four entries
          (`csim_eval`) and the scrutinee read through its variable
          (`ccof_var`, `cle_eval`); may split further;
        - (n4d7b3d3c) the motive at a stuck composition: `gl_s1ind_comt` moved
          by `gl_one_model` along `GluingS1indEnd.v`'s `s1com_teq_end` and
          (n4d7b3d3b) to the motive's closure, and to the `s1ind` of the
          scrutinee by `E_s1ind_com` and the scrutinee's equation, given its
          premises at the base (`GluingS1indBase.v`) and along the tube
          (`GluingS1indTube.v`);
        - (n4d7b3d3d) the induction on `gs1`, its case `gs1_hcom` read at the
          reading's cofibration as `GluingS1Stuck.v`'s `gs1_stuck_parts` reads
          it;
      - (n4d7b3d4) the rule `T_s1ind` in the gluing family, from the
        induction at the scrutinee's glued computation.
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
  fundamental lemma of (n4f) can read them, composition's rule
  `gsem_T_com` (`GluingKanAll.v`) included.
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
