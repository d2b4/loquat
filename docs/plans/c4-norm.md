# Plan: C4's Norm

The parts left of C4's Norm (`CartesianUniverses/`), moved from the
backlog on 2026-10-23 with the owner's decision of that date
([decisions.md](../process/decisions.md)). Delete this file in the
batch that lands its last part. Each part leaves `make verify` green
and may split further; the parts landed, (n1) to (n3d7b3c4c1),
(n3d7b3d1), (n3d7b3d2a) and (n3d7b3d2b1), are in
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

- (n3d) The completeness model, with clauses at `TU l` and `TEl a`,
  and its fundamental lemma. By the decision of 2026-10-31 on its
  relations, an inductive relation indexed by the relation of its
  elements, as McTT's `per_univ_elem`, so the parts after (n3d1) do
  not restate C3's files one by one. Split:
  - (n3d1) computations (`Computations.v`), landed;
  - (n3d2) the relations (`NbePerS1.v`, `NbePer.v`), landed, with
    C3's clause at Σ stated through reflections (decision of
    2026-10-31 on the clause at Σ);
  - (n3d3) the laws of the levels (`NbePerLevels.v`), landed;
  - (n3d4) the PER laws, by induction on `teq_`, after C3's
    `NbePerLaws.v` and `NbePerLawsGlue.v`, at environments monotone in
    the fuel, since the shape of a derivation at `TEl t` depends on
    what `t` reads. Split:
    - (n3d4a) irrelevance (`NbePerIrrel.v`), landed: the relation of a
      derivation is determined, up to `releq`, by its left closure;
    - (n3d4b) the premise at Σ (decision of 2026-10-31 on symmetry
      at Σ) and unfolding (`NbePerUnfold.v`), landed: inversion at an
      unfolded left closure, and a right closure folded back into a
      Glue type on its cofibration or a decoding at any left closure;
    - (n3d4c) symmetry (`NbeS1Laws.v`, `NbePerSym.v`), landed: a
      derivation swaps into one with the same relation, which is a
      PER, proved together, given that the relations at the
      universes below the level are regular PERs;
    - (n3d4d) transitivity of `teq_`, with the first derivation's
      relation. Split:
      - (n3d4d1) left and cross irrelevance, and the folding of a
        right closure back from its head (`NbePerTrans.v`), landed;
      - (n3d4d2) the theorem (`NbePerTransitivity.v`), landed, by
        induction on the first derivation, with `teq_fold_r` at a
        head;
    - (n3d4e) the laws of `teq` at every level (`NbePerLaws.v`),
      landed, by induction on the level, with `uels`'s. The transitivity of `univ_rel` meets two
      codes that the middle computation reads at two fuels, equal only
      up to pointwise equal stages (`rle` at `RCode`, FuelOrder.v), so
      it needs `teq_` to respect pointwise equal stages: it comes
      after (n3d5b), by the decision of 2026-10-31 on the order of
      (n3d4e) and (n3d5);
  - (n3d5) regularity, extensionality in pointwise equal closures,
    and the laws under stages and renamings. Split:
    - (n3d5a) pointwise equality and regularity of computations and
      environments (`NbeRegular.v`), landed;
    - (n3d5b) extensionality: `teq_` and its relations respect
      environments equal pointwise (`ceenv`) and pointwise equal
      stages, after C3's `NbePerExt.v`, directly along `comp_eq`
      (decision of 2026-10-31 on the technique of (n3d5b)). Split:
      - (n3d5b1) the readings, the relations at `bool` and the circle,
        reflection and `lhead` (`NbeExtReadings.v`), landed;
      - (n3d5b2) `teq_` and its relations (`NbePerExt.v`), landed,
        by induction on `teq_`: a derivation moved to equal closures,
        with the same relation, and that relation closed under
        `comp_eq` of regular computations, given the same of the
        relations at the universes below the level;
      then (n3d4e);
    - (n3d5c) the laws under stages and renamings, after C3's
      `NbePerShift.v` and `NbePerRen.v`. Split (decision of 2026-10-31
      on the split and technique of (n3d5c)):
      - (n3d5c1) the laws of computations (evaluation, ungluing) and
        of the relations at `bool`, the circle and the universes under
        stages (`NbeShiftLaws.v`), landed;
      - (n3d5c2) `teq_` under stages. Split (decision of 2026-10-31
        on the clauses at `TEl`):
        - (n3d5c2a) the clauses at `TEl` ask that the term read a code
          at every stage, related to the shift of its code at the
          identity stage (`NbePer.v` and its laws), landed;
        - (n3d5c2b) the law, by induction on `teq_`: a derivation at
          closures shifted by a stage, whose relation holds of the
          shifts of related computations, given the same of the
          relations at the universes below the level, with the Kripke
          premises of its clauses moved by `teq_ext`, and at `TEl` the
          shifted derivation of the codes composed with their
          naturality by `teq_trans` (`NbeShiftCodes.v`,
          `NbePerShift.v`), landed, with `teq_ne` asking the same
          naturality of each neutral code from every stage at which it
          reads a code (decision of 2026-10-31 on `teq_ne`);
      - (n3d5c3) the law under renamings (`NbeRenLaws.v`,
        `NbePerRen.v`), landed, concluding (n3d5): given a derivation
        at the renamed closures, the first's relation carries renamed
        pairs into its relation, by induction on the first and
        inversion of the second, with `univ_rel` asking its decodings
        related under every renaming (decision of 2026-10-31 on the
        law under renamings);
  - (n3d6) similarity and the cofinal order, after C3's `NbeCofinal.v`
    and `NbeSim.v`. Split (decision of 2026-10-31 on the split of
    (n3d6)):
    - (n3d6a1) cofinal equivalence of computations and environments,
      the readings moved up the order, and the relations at `bool` and
      the circle under it (`NbeCofReadings.v`, `NbeCofS1.v`), landed;
    - (n3d6a2) `teq_` and its relations under cofinal equivalence, by
      induction on `teq_`, as `teq_ext` (`NbePerCof.v`), given the same
      of the relations at the universes below the level, and at every
      level (`NbeCofLevels.v`), landed;
    - (n3d6b) similarity, after C3's `NbeSim.v` and its neighbours,
      which C3's later parts use. Split (decision of 2026-10-31 on the
      split of (n3d6b)):
      - (n3d6b1) similarity of computations and closures, the closures
        of a type's parts, of codes and of neutral readings, and the
        readings and the relations at `bool` and the circle under it
        (`NbeSimClo.v`, `NbeSimNe.v`, `NbeSimS1.v`), landed;
      - (n3d6b2) `teq_` and its relations under similarity, in both
        directions, by one induction on `teq_` as `teq_cof`, with the
        direction as an index (`NbeSimDir.v`, `NbePerSim.v`), and at
        every level (`NbeSimLevels.v`), landed, concluding (n3d6);
  - (n3d7) reflection and readback, after C3's `NbeGlue.v` and its
    neighbours, which first tests the clause at Σ. Split (decision of
    2026-10-31 on the split of (n3d7)):
    - (n3d7a) the agreement of readings up to the fuel, the shape of
      neutral and code readings across fuels, and the readback of a
      computation (`NbeAgree.v`), landed;
    - (n3d7b) the statements of reflection, gluing, readback and
      definedness at a derivation of `teq_`, and their proof. Choosing
      them found that readback at a universe fails for the relations
      of (n3d2), in two ways. Split (decision of 2026-10-31 on the
      split of (n3d7b)):
      - (n3d7b1) the lift of a code lifts the codes of its decoding's
        parts (`Domain.v`'s `ty_lift`), as `E_lift_pi` to
        `E_lift_glue` do, so that a neutral part reads back lifted to
        the universe's level; before it, `clift (cpi x b)` read back
        with `x` unlifted, apart from `cpi (clift x) (clift b)`,
        landed;
      - (n3d7b2) a relation at the universes under which related codes
        read back alike. `univ_rel` relates a code of a Glue type whose
        cofibration holds with its part's code (`teq_glue_l`), and two
        such codes with different bases, which `readback_code` reads
        apart, since no rule of C4 equates them (`NormalForms.v`'s
        `nf_cglue_face`). Options: (i) `univ_rel` also asks related
        codes to read back alike at the universe's level, at every
        stage and renaming, with its laws in `NbePerLaws.v`,
        `NbeShiftLaws.v`, `NbeRenLaws.v`, `NbeCofLevels.v` and
        `NbeSimLevels.v`; (ii) a relation of codes, apart from `teq_`,
        that compares a Glue code's base and part wherever its
        cofibration holds; (iii) a rule equating such a code with its
        part, a change to C4's syntax and present cells, the owner's.
        Option (i) chosen (decision of 2026-10-31 on the relation at
        the universes): `urel`, `univ_rel` with `urb_rel`, in
        `NbePer.v`, with its laws where `uels`' are, landed;
      - (n3d7b3) the statements at a derivation of `teq_`, with
        hypotheses on the universes below the level, as
        `NbePerShift.v`'s, and type readback, which readback at a
        universe uses, and their proof. Split (decision of 2026-10-31
        on the statements of (n3d7b3)):
        - (n3d7b3a) neutral readings at a closure equal to an expected
          one, agreement, the statements at a closure and its relation
          (`crefl_at`, `cglue_at`, `crb_at`, `cdef_at`, `crbty_at`),
          and the move of a neutral reading to a closure at its head
          (`NbeReflect.v`), landed;
        - (n3d7b3b) the cases at `bool`, the circle and the universes,
          after C3's `NbeGlueBool.v` and `NbeGlueS1.v`, the universes'
          from hypotheses on `U` below the level. Split (decision of
          2026-10-31 on the split of (n3d7b3b)):
          - (n3d7b3b1) `bool`, at a relation equivalent to `bool_rel`,
            and readback at a Glue type whose cofibration holds and at
            a decoded `TEl t` from the unfolded closure
            (`NbeReflectBool.v`), landed;
          - (n3d7b3b2) the circle, after C3's `NbeS1Agree.v` and
            `NbeGlueS1.v` (`NbeS1Agree.v`, `NbeReflectS1.v`,
            `NbeRbS1.v`), landed;
          - (n3d7b3b3) the universes, under the hypothesis that the
            relation at each universe below the level is `urel j
            (teq j)`, as `uels_lt` gives (`NbeReflectU.v`), landed,
            concluding (n3d7b3b);
        - (n3d7b3c) the cases at Π, Σ and path types. Split
          (decision of 2026-10-31 on the split of (n3d7b3c)):
          - (n3d7b3c1) the readings of applications of neutral
            readings, after C3's `NbeNeApp.v` (`NbeNeApp.v`), landed;
          - (n3d7b3c2) the cases at Π, after C3's `NbeGluePi.v`.
            Split (decision of 2026-10-31 on the split of
            (n3d7b3c2)):
            - (n3d7b3c2a) the fresh variable's relation, and
              readback, definedness and type readback at Π
              (`NbeRbPi.v`), landed;
            - (n3d7b3c2b) reflection and gluing at Π, from readback
              at every derivation from the domain's closures
              (decision of 2026-11-01 on readback at a neutral's
              domain) (`NbeReflectPi.v`), landed, concluding
              (n3d7b3c2);
          - (n3d7b3c3) projections of neutral readings and the cases
            at Σ, after C3's `NbeNePair.v` and `NbeGlueSigma.v`.
            Split (decision of 2026-11-01 on the split of
            (n3d7b3c3)):
            - (n3d7b3c3a) projections of neutral readings, and the
              readings that are neutral pairs (`NbeNePair.v`), landed;
            - (n3d7b3c3b) readback, definedness and type readback at
              Σ (`NbeRbSigma.v`), landed;
            - (n3d7b3c3c) reflection and gluing at Σ. Split
              (decision of 2026-11-01 on the split of (n3d7b3c3c)):
              - (n3d7b3c3c1) reflection at Σ, with the neutral-pair
                clause of `teq_sigma` read from a neutral's closure or
                a related computation's clause (`NbeSigmaRel.v`,
                `NbeSigmaClause.v`, `NbeReflectSigma.v`), landed;
              - (n3d7b3c3c2) gluing at Σ, after C3's `cglue_sigma`,
                telling a neutral pair from other readings at a fuel
                where the first projection is defined (`rsig`,
                `rle_snd_nsig` in `NbeNePair.v`). Split (decision of
                2026-11-01 on the split of (n3d7b3c3c2)):
                - (n3d7b3c3c2a) the neutral-pair clause for a
                  computation cofinal with a related one, the first
                  projections of a glued computation, and the second
                  projections of readings other than neutral pairs
                  (`NbeSigmaGlue.v`), landed;
                - (n3d7b3c3c2b) `cglue_sigma`, with `cagree` asking
                  uniform cofinality from its stage on (decision of
                  2026-11-01 on gluing at Σ), landed, concluding
                  (n3d7b3c3);
          - (n3d7b3c4) path applications of neutral readings and the
            cases at path types, after C3's `NbeNePath.v` and
            `NbeGluePath.v`. Split (decision of 2026-11-01 on the split
            of (n3d7b3c4)):
            - (n3d7b3c4a) readback, definedness and type readback at
              path types (`NbeRbPath.v`), landed;
            - (n3d7b3c4b) path applications of neutral readings, at a
              dimension variable and along a line (`NbeNePath.v`),
              landed;
            - (n3d7b3c4c) the endpoints of a computation that reads
              neutral paths, and reflection and gluing at path types.
              Split (decision of 2026-11-01 on the split of
              (n3d7b3c4c)):
              - (n3d7b3c4c1) reflection at path types from the
                endpoints, its lines read where a stage sends the
                dimension to a variable, to an end, or past a related
                computation (`NbeReflectPath.v`), landed;
              - (n3d7b3c4c2) the endpoints (C3's `cend`), and with
                them `crefl_at` at path types by `crefl_path_ends`,
                and gluing at path types, once the question under
                "Open" on what `cagree` asks is settled;
        - (n3d7b3d) the cases at Glue types, decodings and neutral
          codes, and the statements at every derivation, by induction
          on `teq_` and then on the level, with readback stated at
          every derivation from a closure (decision of 2026-11-01 on
          readback at a neutral's domain), after C3's
          `NbeGlueGlue.v`, `NbeGlueGlueRefl.v` and `NbeReify.v`.
          Split (decision of 2026-11-01 on the split of (n3d7b3d)):
          - (n3d7b3d1) readback, definedness and type readback at Glue
            types, decodings and neutral codes (`NbeRbGlue.v`,
            `NbeRbEl.v`), landed;
          - (n3d7b3d2) reflection and gluing at Glue types, decodings
            and neutral codes. Split (decision of 2026-11-01 on the
            split of (n3d7b3d2)):
            - (n3d7b3d2a) reflection and gluing at a left closure that
              unfolds, along derivations between closures at every
              later stage (`NbeReflectUnfold.v`), landed;
            - (n3d7b3d2b) reflection at Glue types off their
              cofibration, after C3's `NbeGlueGlueRefl.v` and
              `NbeNeUnglue.v`, and at neutral codes. Split (decision
              of 2026-11-01 on the split of (n3d7b3d2b)):
              - (n3d7b3d2b1) reflection at neutral codes
                (`NbeReflectNe.v`), landed;
              - (n3d7b3d2b2) reflection at Glue types off their
                cofibration (`NbeNeUnglue.v`, `NbeReflectGlue.v`),
                landed;
            - (n3d7b3d2c) gluing there, which reads `cagree`, after
              the question under "Open";
          - (n3d7b3d3) the statements at every derivation;
  - (n3d8) the semantic judgments and their rules, composition and the
    Kan predicate, and the fundamental lemma, split when (n3d7) lands.
- (n4) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree,
  as C2's `NormalTrees.v`.

C4's Dec then follows as C2's does. With C3's Dec complete for plain
terms (its last part, (d8d), in `3df2209`), the parts left take their
content from C3's (d3) to (d6) where C4's relations allow
(`git show 951fa66:docs/plans/c3-dec.md` keeps C3's plan); they wait
on no part of C3, and by the decision of 2026-10-31 on C4's relations
the parts after (n3d1) do not restate C3's files one by one.

## Open

- From the decision of 2026-11-01 on gluing at Σ: `cagree`'s first
  disjunct asks `c` shifted by its stage to be cofinal with `x`
  uniformly in the fuel (`ccof`), so the fundamental lemma and the Kan
  cases, where they glue a computation that reads as a tube or branch
  at a stage, show that it does so at every later stage at one fuel
  bound, not only at that stage, as C3's `rcof_com_glue` and
  `rcof_split_branch` do. Open, and it blocks (n3d7b3c4c): C3's
  `cend` (`NbeNePath.v`), on which reflection at path types builds,
  glues a path's endpoint at a stage where the path reads a neutral;
  the endpoint is the type's endpoint at the neutral's closure, and
  `crefl_at`'s premise fixes that closure at the stage only, so the
  endpoints at later stages need not be cofinal with it, as (b) asks.
  Analysis of 2026-11-01, none of it tried in Rocq:
  - a `cneu` uniform from its stage on (`ccof` with the reflection)
    does not mend it: at a closure `TEl t`, `teq_el_l` and `teq_el_r`
    relate the codes `t` reads at later stages to the shifted code by
    a derivation, not cofinally, so the endpoints at later stages are
    related to the expected ones, not cofinal with them;
  - restoring C3's agreement at one stage beside (b) serves `cend` but
    reopens gluing at Σ wherever an endpoint reads a neutral pair;
  - a neutral disjunct that relates the two neutrals' reflections at
    the type, without a derivation to their closures, serves the
    second projections at Σ (`clause_rcof` and the related
    computation's clause give the relations), but loses the head of
    the closure, which `cneu_pi_app` and the cases at bool, the circle
    and the universes read.
  A candidate not yet ruled out: keep `cneu` and C3's agreement at one
  stage, and give `cagree` a third disjunct in which `c` and `x` read
  one neutral at closures at their heads, of the type's former, whose
  reflections of it are related to the type's own by a relation of
  the type's closure. `cend` would take the endpoint of the reflection
  at the neutral's closure, which that relation relates to the type's
  endpoint; the second projections at Σ would fall under the third
  disjunct, by `clause_rcof` and the related computation's clause;
  and the head's former gives the readings at Π, bool, the circle and
  the universes. The next batch on the question starts by testing it
  on gluing at Σ and `cend`. Analysis of 2026-11-01 (later), not tried
  in Rocq: under C3's agreement at one stage, `cend` needs no third
  disjunct (the endpoint at the head of the neutral's closure is
  related by the derivation's endpoint premise, as C3's `end_at`
  shows); the third disjunct is wanted only for the second projections
  at Σ. There its closures are the neutral's family at a first
  projection, at no head; and at Π, applying the third disjunct's
  relation gives `capp` of the reflection at the closure, which equals
  a reflection at the codomain only when the closure is at a Π head,
  while moving a closure to its head keeps the readings at one stage,
  not the relation of its reflection. So the test should first settle
  whether "at their heads" can be met at Σ's second projections.
- From the decision of 2026-11-01 on the split of (n3d7b3c3c):
  reflection at Σ (`crefl_sigma`) asks the relation at the universes
  to respect cofinality (`U_cof`), and reflection at the family under
  every renaming and stage, so (n3d7b3d)'s induction carries both, the
  first from `uels_cof` (`NbeCofLevels.v`).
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
  code, which `univ_rel` does not ask; it may need
  `univ_rel` to ask it, with its laws in `NbePerLaws.v` and
  `NbeShiftLaws.v`.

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
- Untested, from the decision of 2026-10-22: that gluing needs no
  inversion of type equality at `TEl`. The experiment did not show
  whether codes of Glue types, whose decodings compute only at their
  faces, keep injectivity free of an argument over codes.
- C2's (d6) and (d7) are stated for plain terms, whose `if` motives
  have no Glue type (decision of 2026-10-23 on plain terms); (n4),
  restating C2's (d6), meets the same `if` motives. The experiment on
  lifting plainness (map, "Experiments") ended 2026-10-31 without
  planning the lift, and C3's Dec is present for plain terms
  (decisions.md, 2026-10-31), so (n4) is stated for plain terms too,
  and says what plainness means for codes of Glue types under `TEl`.
