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

- (n3d) The completeness model, with clauses at `TU l` and `TEl a`,
  and its fundamental lemma. By the decision of 2026-10-31 on its
  relations, an inductive relation indexed by the relation of its
  elements, as McTT's `per_univ_elem`, so the parts after (n3d1) do
  not restate C3's files one by one. Split:
  - (n3d8) the semantic judgments and their rules, composition and the
    Kan predicate, and the fundamental lemma. Split (decision of
    2026-11-01 on the split of (n3d8)):
    - (n3d8d) the rules of formation, `bool`, the circle, Π, Σ, paths,
      `if` and splits, after C3's (d3e1) and (d3e2), a family related
      at its judgment's level at every argument. Split (decision of
      2026-11-01 on the split of (n3d8d)):
      - (n3d8d4) the rules of the circle and its eliminator, after
        C3's `NbeSemS1.v` and its `NbeSemS1ind` files. Split (decision
        of 2026-11-01 on the split of (n3d8d4)):
        - (n3d8d4b) the rules of `s1ind`, after C3's `NbeSemS1ind`
          files and the readings of `s1ind` they rest on, after
          (n3d8d5) by the decision of 2026-11-01 on their order.
          Split (decision of 2026-11-01 on the split of (n3d8d4b)):
          - (n3d8d4b4) the congruence of `s1ind` and the rule
            `E_s1ind_com`, after C3's `NbeSemS1indNf.v`,
            `NbeSemS1indCong.v`, `NbeSemS1indRhs.v`,
            `NbeSemS1indComRule.v` and the `NbeS1ind` files they rest
            on, with the reading at a stuck composition, after
            (n3d8g), since C3's take motives Kan at every
            substitution of dimensions; split when reached;
    - (n3d8h) the fundamental lemma, after C3's `NbeFundamental.v` and
      the files it imports. Split (decision of 2026-11-05 on the split
      of (n3d8h)), the Kan clauses first:
      - (n3d8h2) the clause at `com_u`'s codes (`cuhyps_kan`), split
        (decision of 2026-11-05 on the split of (n3d8h2)), in the order
        (h2a), (h2c1) to (h2c3), (h2b):
        - (n3d8h2c) where it fails, against a right side that is a
          Glue type off its cofibration, split (decision of 2026-11-05
          revising the content of (n3d8g7c4b2)): `teq_glue` relates
          two equivalences only by their functions, and composition at
          a Glue type reads their contractions, so the clause cannot
          hold at a Glue code against every right side until it asks
          more:
          - (n3d8h2c1) `teq_glue` asks the two equivalences related at
            `equiv T B` where the cofibration holds, at every later
            stage; the laws of `teq` carry the clause, the producers
            from the syntax give it, and the others take it as a
            hypothesis; split (decision of 2026-11-05 on the split of
            (n3d8h2c1)):
            - (n3d8h2c1b) split when reached: the clause asks a
              derivation from `equiv T B` to `equiv T' B'` at the Glue
              type's level, the larger of `T`'s and `B`'s, so that its
              laws follow from the premises' by induction, while the
              typing gives `equiv T B` equal to itself, on the left
              only, at a level of its own. `NbeEquivLower.v`
              ((n3d8h2c1b1)) lowers it and gives the right side:
              - (n3d8h2c1b2) the clause, its relation an argument of
                the constructor and its two premises appended last,
                the derivation from `equiv T B` to `equiv T' B'` and
                the relation of `f` and `f'`; the laws with it,
                `teq_abs` by (h2c1a2), `cabs`'s Glue clause asking its
                parts under every renaming and shift as its Π clause
                does (`NbeAbsSlots.v` gives them by
                `slots_cof_kripke`), and `cglue_stage_at`
                (NbeGlueStages.v) with the clause, given by
                NbeSemGlueTy.v from the typing through
                `tself_equiv_lower` and `cteq_equiv_parts` and taken
                by NbeKanUCong.v's `cuhyps_stage` as a hypothesis
                carried as `cuhyps_kan` is, until (n3d8h2c2);
          - (n3d8h2c2) the clause at `com_u`'s equivalences, from the
            bundle: `coe_fun` as `NbeKanUFun.v` relates it, and
            `coe_is_equiv` at its type, given the bundle's Kan
            predicate at the tube's decodings;
          - (n3d8h2c3) `ckan_at_glue_glue` at the abstraction of the
            code's Glue type, with the bundle's hypotheses moved to
            the abstraction and the equivalences' relation read off
            the right side's derivation;
        - (n3d8h2b) against the other right sides: their layers over
          a Glue type off its cofibration (Glue types whose
          cofibrations hold, decodings of codes), read off the
          derivation as `NbeNeLayers.v` reads them over a neutral
          decoding, and the predicate by induction on them;
      - (n3d8h3) the clause at each code former (`csem_kan`), from the
        predicate at its decoding's lines;
      - (n3d8h4) deep validity and the motives, after C3's
        `NbeValidDeep.v` and `NbeFundMotive.v`;
      - (n3d8h5) the congruence of the Kan predicate along lines at the
        universes and the decodings, after C3's `NbeKanLineCong.v`
        (decision of 2026-11-05 on the order of (n3d8h5)); C4's
        `NbeKanLineCong.v` has it at the formers C4 shares with C3; at
        the universes and the decodings it takes the clause at the
        decodings and comes with (n3d8h7);
      - (n3d8h6) the rules left, `E_com_glue`, `E_s1ind_com` and
        `E_com_U`, after C3's `NbeSemComGlue.v` and
        `NbeSemS1indComRule.v`;
      - (n3d8h7) the fundamental lemma, after C3's `NbeFundTyEq.v`,
        `NbeFundGlue.v`, `NbeFundS1.v` and `NbeFundamental.v`, with the
        universes' rules.
- (n4) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree,
  as C2's `NormalTrees.v`.

## Open

- From (n3d8g7c4a2a), for (n3d8g7c4a2b) and (n3d8g7c4b): the
  semantic case of `E_cglue_face` relates at `TU l` a Glue code whose
  cofibration holds, which evaluates to a code at every stage, with
  its part, which may read a neutral code, such as a variable of type
  `TU l`; `univ_rel` relates at each stage two neutral codes or two
  codes, so the case fails in the model as it stands. The predicate
  at `TU j` meets the same pair at its clause at the tube, `com_u`
  against a tube that may be neutral. Evaluating such a code as its
  part's value at the stages where its cofibration holds, as a
  composition at a Glue type evaluates (`Evaluation.v`), was tried
  in (n3d8g7c4a2a): the evaluation laws (`Fuel.v`, `LiftFuel.v`,
  `EvalRen.v`, `EvalSimilar.v`, `EvalStage.v`, `EvalStageExt.v`) took
  one case each, but a term then reads a code at one stage and a
  neutral code at a later one (`cglue (ceq (dvar 0) d0) x f b` at the
  stage `0`), which `unat` and the clauses of `teq_` at `TEl`, asking a
  term that reads a code to read one at every later stage, exclude.
  Options: (i) that evaluation, with `unat` and the clauses at `TEl`
  allowing a code to turn neutral at a later stage, as a neutral code
  may already turn into a code; (ii) the present evaluation, with
  `univ_rel` also relating, at a stage, a code and a neutral code
  whose decodings are equal, the neutral's as `TEl (var 0)` under an
  environment holding it. Option (i) chosen (decision of 2026-11-04
  on how the model takes the rule). The stability of `teq_` under
  stages, at a stage where a code read at the identity stage turns
  neutral, needs a premise relating the decoding there to the shifted
  decoding, which (n3d8g7c4a2b1) adds; (n3d8g7c4a2b1c1) found that
  symmetry and transitivity carry it at `teq_el_l` and `teq_el_r`, and
  that the law under stages composes it there with the shifted
  decoding (`NbeShiftNat.v`'s `teq_ne_shift`), and (n3d8g7c4a2b1c2a)
  the same at `teq_ne`; (n3d8g7c4a2b1c2b1) found that a decoding
  moves along computations related at the universe by the same
  induction as `teq_el_cof`'s, and (n3d8g7c4a2b1c2b2) that `unat`'s
  laws carry its clause at a neutral stage by the same lemmas, the
  decodings' relation `cnat_rel` becoming that of the shifted decoding
  alone, and that `NbeElUniv.v` then had to leave `NbePerLeft.v`'s
  imports (`teq_releq` moved to `NbePerTrans.v`), since gluing at a
  universe, below it, uses it; (n3d8g7c4a2b2) that the evaluation
  laws take the new case of a Glue code as `glue`'s, and that the
  code's relation at the universe follows from its part's from each
  stage where its cofibration holds, by cofinality there (`urel_cof`);
  untested is that the fundamental lemma gives `unat`'s
  clause at a Glue code through `teq_glue_l`'s inversion, as
  `csem_ty_glue_face` uses it.

- From (n3d8g7c4b2): `NbeKanUFun.v` takes as a hypothesis the Kan
  predicate at the lines of the tube's decodings, at level `j`. But
  `ckan_at` at `TU j` quantifies over tubes that are any terms whose
  values are related at `TU j`, and `urel` records of a code only the
  equality of its decodings, not that their compositions, or the
  equivalences of their Glue types, behave: (n3d8g7c5)'s induction on
  valid lines reaches the decodings of syntactic codes under related
  environments. Untested is that every use of the predicate at `TU j`
  supplies the hypothesis, or else whether `urel` must carry the
  predicate at the decodings' lines, which would make it a clause of
  the relation at the universe. `NbeKanUniv.v`'s `ckan_at_univ`
  ((n3d8g7c4b3c)) takes it as `cuniv_lines`, for every tube related at
  `TU j` where its cofibration holds, and `NbeKanLineUniv.v`'s
  `ckan_line_univ` ((n3d8g7c5a)) as `cuniv_all`, at every environment
  and stage, so (n3d8g7c5b) must give that. The decision of 2026-11-05
  on how it does makes the predicate a clause of `urel`
  ((n3d8g7c5b2)), unary by the decision of that date on its form;
  (n3d8g7c5b2a) proved the clause's laws and `cuniv_all` from it.
  Untested in Rocq is the fundamental lemma giving it at `com_u`
  codes and at neutral codes, which must show the Kan predicate at a
  line invariant under `csame` of its generic point. The decision of
  2026-11-05 on how gluing at a universe gets the clause states it
  stage by stage at the decodings of the codes read instead
  ((n3d8h1b)), so that invariance becomes one under cofinal code
  environments.
- From the decision of 2026-11-01 on what `cagree` asks (in
  `decisions.md`, with the analysis that rejects uniform cofinality
  and agreement through other related computations): `crefl_sigma`
  gives the new conjunct at Σ ((n3d7b3c4c2b1)), and gluing at Σ gives
  it from one-stage agreement ((n3d7b3c4c2b2b)), and the rules of Σ
  terms give it for pairs by their second components
  ((n3d8d2c), `NbeSemSigma.v`); untested in Rocq is that the
  fundamental lemma gives it for neutral readings by reflection.
- From the decision of 2026-10-31 on the law under renamings: the
  fundamental lemma at a universe must relate the decodings of codes
  under every renaming of their environments, as `univ_rel` now asks;
  and a derivation at renamed closures is not built from one at the
  closures (`teq_glue`'s clauses are not Kripke in renamings), so its
  users take it from the semantic judgments at renamed environments.

- From the decision of 2026-10-31 on the clauses at `TEl`: the
  fundamental lemma at `TEl t` must show that the codes `t` reads are
  natural in the stage, and, by the decision of 2026-10-31 on
  `teq_ne`, natural from every stage at which a neutral code reads a
  code, which `univ_rel` does not ask. By the decision of 2026-11-01
  on the split of (n3d8e), `urel` asks it (`unat`, (n3d8e2)), which
  suffices (`NbeDecode.v`'s `teq_decode`, (n3d8e1)); the fundamental
  lemma at a term of type `TU l` must give it.

- From the decision of 2026-10-31 on the split of (n3d7b): the
  decoding of `clift a` is `ty_lift` of `a`'s, so the fundamental
  lemma at `TE_El_lift` relates a decoding with its `ty_lift`, by
  `teq_el_l` at each lifted part.
- From the decision of 2026-10-31 on the relation at the universes:
  the fundamental lemma at a code must show that equal codes read back
  alike at their universe's level, at every stage and renaming, from
  their parts' readback and from reflection at their domains.
- Untested, from the decision of 2026-10-31 on symmetry at Σ: that the
  fundamental lemma can give `teq_sigma`'s premise, by reflection at
  the family, at every Σ type it relates.
- From (n3d8g3a): the predicate at Σ (`NbeKanSigma.v`'s
  `ckan_at_sigma`) asks the family's instance at a term also under
  renamings of the left environment, since C4's relation at Σ relates
  second projections under every renaming; the fundamental lemma at
  `T_com` must give it from the family's validity, as it gives the
  instance under shifts.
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
