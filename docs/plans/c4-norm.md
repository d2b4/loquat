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
    - (n4e5) Glue lines, after C3's `GluingComAtGlue.v` and what it reads. A line's instance
      is glued to its closure, so off the cofibration its parts are the clause's at the
      generic stage, read through `gglue_parts_dsubst` at every other stage; `gglue_tm`
      asks only the `unglue`, in `B`, and at a stage where the cofibration holds, `T`.
      The composition is moved along the model to `com_glue`, as `NbeKanGlue.v`'s
      `gk_left_l`, so C3's split by stage in `GluingComAtGlue.v` is not needed, untested.
      Where `∀z.α` holds, `GluingKanGlueOn.v`'s `gkan_glue_on`; off it, the line's parts are
      `GluingKanGlueLine.v`'s and the premises of the composition of the `unglue`s
      `GluingKanGlueUnglue.v`'s. Split, off it, each part may split further:
      - (n4e5c) the fiber, after C3's `GluingIcomFiberAt.v`:
        - (n4e5c4b) the contraction of the equivalence at the composition glued and tied, the fiber
          and its contractibility glued as types, after C3's `GluingFiberAt.v`,
          `glued_equiv_contr_eval`: `gl_contr_extend` asks `gtie` of the contraction, read from
          `gglue_parts`' `gequiv_tie` by `gtie_snd` and `gtie_app`;
        - (n4e5c4c) `glue_to_fiber` glued, after C3's `rglued_glue_to_fiber_eval`;
        - (n4e5c5) the extension of the fiber where the cofibration holds at the target, after
          C3's `rglued_icom_fiber_at`;
      - (n4e5d) `icom_glue`'s tube at the target and `wglue`, after C3's `GluingIcomTubeAt.v`
        and `GluingWglueAt.v`;
      - (n4e5e) `icom_glue` glued to its value, after C3's `GluingIcomAt.v`;
      - (n4e5f) `com_glue`'s tube and the case, after C3's `GluingComGlueAt.v`;
    - (n4e6) universes, at `com_u`, which C3 has no case for;
    - (n4e8) `gkan_tie` (`GluingKanStage.v`), by the decision of 2026-11-06 on an argument's
      tie: from the closure's Kan predicate against any right side (`ckan_at_el_any`,
      `ckan_at_con_any` and the case at each former, generalising `NbeKanPiAny.v` beyond
      parts that are decodings), at the instance's line, which `gcom_prem`'s `gp_rel` relates to the
      closure;
    - (n4e7) the induction, and the rule `T_com`. `GluingKan.v`'s `gcom_prem` asks
      the model's relations of a composition's parts and of the composition, which
      `NbeSemCom.v`'s `csem_com_prem` and `csem_com_at` give at the rule's line; at a
      part of a line they should come from the line's `ckv` (`NbeKanLineAll.v`),
      untested. The cases at Π, Σ and path lines take their parts' predicates as
      `gpi_parts_kan`, `gsig_parts_kan` and `gpath_parts_kan`, at the swapped or
      lifted line, at every later stage of the environment, so the induction has to
      read a part at those stages.
      `gp_rel` comes from the rule's `genv_line` and `genv_ty_rel`,
      `gkan_el_code`'s `unat` of the code line from the universe's `urel`, untested;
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
