# Plan: C5's Norm

The parts of C5's Norm (`CartesianTarget/`): normalization by C4's
route, normalization by evaluation with soundness by gluing, C4's files
over C1a-Conj's cofibrations with the rules of C5's new types. Delete
this file in the batch that lands its last part. Each part leaves
`make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.
The pilot (p1) of [`cubical-reuse.md`](cubical-reuse.md) is done. Its
second pilot, (p1b), and then its part (p3) run before the parts below
(owner decisions of 2026-11-13, decisions.md); they resume once (p3)
is done.

- (n4) The completeness model, with clauses at the new types, and its
  fundamental lemma.
  - The rest of the path to the fundamental lemma (`NbeStatTeq.v`'s
    motive at every derivation), from the Kan predicate at every valid
    line (`NbeKanLineAll.v`), the predicate as a relation between
    types (`NbeKanLineEq.v`) and at each type former
    (`NbeKanLineCong.v`), and the semantic rules of composition
    (`NbeSemCom.v`) and its equations at C4's types
    (`NbeSemComTypes.v`, `NbeSemComGlue.v`), and the rules of the
    natural numbers, the empty type and unit but their eliminators
    (`NbeSemNat.v`), and sums' formation and injections
    (`NbeSemSum.v`) and codes (`NbeSemCodesSum.v`), and identity types'
    formation and pairs (`NbeSemId.v`) and codes (`NbeSemCodesId.v`),
    and the empty type's eliminator (`NbeSemEmptyrec.v`), and sums'
    eliminator at an injection, with its computation rules
    (`NbeSemSumrecInj.v`), and at a neutral scrutinee
    (`NbeNeSumrec.v`), and its congruence `E_sumrec`, `T_sumrec`
    (`NbeSemSumrec.v`), from the cases where both scrutinees read an
    injection into one part at every stage (`NbeSemSumrecBranch.v`) or
    one neutral at a stage (`NbeSemSumrecNe.v`, whose motive reads back
    under variables related at the sum by `NbeSumVar.v`), and the
    natural numbers' eliminator at a normal form neither zero nor a
    successor (`NbeNeNatrec.v`), with `nat`'s clause asking
    well-founded predecessors (`nwf`; `NbeComNatWf.v` for compositions;
    decisions.md, 2026-11-14), and `natrec` over a computation of its
    scrutinee, read at zero as its base and at a successor as its step
    under the recursive call (`NbeNatrecStep.v`), and at a neutral
    over computations (`NbeNeNatrec.v`), where both read the neutral
    `natrec` of common readbacks (`NbeSemNatrecNe.v`), and where it
    reads zero or a successor at every stage, related to its base or to
    its step under the predecessor, related at `nat`, and the recursive
    call (`NbeSemNatrecStage.v`), and its congruence `E_natrec`,
    `T_natrec`, by induction on the left scrutinee's `nwf`
    (`NbeSemNatrec.v`), and its computation rules `E_natrec_zero`,
    `E_natrec_succ` (`NbeSemNatrecComp.v`), with `id_at`'s neutral case
    asking a reading at an identity type (`cneut_id`), as `sum_at`'s
    asks one at a sum (decisions.md, 2026-11-14), and `idJ` at a neutral
    scrutinee, read as the neutral `idJ` (`NbeNeIdJ.v`), and the
    equations of composition at `nat`, `E_com_zero` and `E_com_succ`
    (`NbeSemComNat.v`), and at sums, `E_com_inl` and `E_com_inr`
    (`NbeSemComSum.v`, through `NbeSumComInj.v`), and at identity
    types, `E_com_id` (`NbeSemComId.v`, through `NbeIdComPair.v`),
    and `teq_id`'s neutral clause at every stage after the reading's,
    as `teq_sum`'s has (`NbePer.v`, produced by `NbeIdClause.v`);
    and judgments guarded at a head constant where a cofibration holds
    (`NbeSemGuard.v`, `NbeSemGuardEquiv.v`; decisions.md, 2026-11-14),
    with path types (`NbeSemGuardPath.v`), identity types and pairs
    (`NbeSemGuardId.v`), splits (`NbeSemGuardSplit.v`), and pairs at
    Σ types and the singleton and a family's instance at a guarded term
    (`NbeSemGuardSigma.v`), and composition (`NbeSemGuardCom.v`, at
    lines Kan at guarded substitutions, `NbeSemGuardLine.v`), and
    `transport` at a guarded path, its line the motive's instance there
    (`NbeSemGuardTransport.v`), in them, and guarded judgments at every
    substitution of dimensions, with `ckv` of weakened types and
    `transport`'s premises under the binder from them
    (`NbeSemGuardDc.v`), and `sgen_line` typed and its equations, from
    the pair's data at every substitution of dimensions
    (`NbeSemGuardSdata.v`, `NbeSemGuardSgen.v`, with splits' readings, absurd and disjoint
    hypotheses in `NbeSemGuardSplit.v` and path beta in
    `NbeSemGuardPath.v`), and `scontr_path` typed and constant where
    the pair's cofibration holds (`NbeSemGuardScontr.v`, with
    abstraction's congruence and η in `NbeSemGuardPath.v`), and
    `idJ_pair` typed from the pair's data, with `scontr_path` at every
    substitution of dimensions (`NbeSemGuardIdJ.v`), and `idJ` at a
    scrutinee reading a pair at a stage, cofinal there with
    `idJ_pair` under the pair's path (`NbeIdJPair.v`), and guarded
    substitutions lifted under a computation (`NbeSemGuardUp.v`),
    and `idJ_pair` typed at `Γ` and `E_idJ_pair`, by `cper_glue` at
    each stage through the guarded judgment at the pair's path, the
    data weakened under it (`NbeSemIdJPair.v`, `NbeSemGuardWk.v`),
    and `transport` and `idJ_pair` in the guarded judgments congruent
    in motive and base (`cgsem_transport_cong`,
    `cgsem_transport_dc_cong`, `cgsem_idJ_pair_cong`), and
    `sgen_line` and `scontr_path` congruent between two pairs' data
    (`cgsrel`, `NbeSemGuardScontrCong.v`), and `idJ_pair` congruent
    in all its data, at two pairs' data related by `cgsrel`
    (`cgsem_idJ_pair_cong`), and `idJ_under` congruent between two
    pairs' cofibrations equal under `phi`, guarded by the left one,
    with no term the path (`cgsem_idJ_under_cong`), and a computation
    related at an identity type that reads a pair related to that
    pair (η) and its path constant where the read cofibration holds
    (`NbeIdPairRead.v`), and, at a stage where the left scrutinee
    reads a pair, the substitutions lifted under both read paths
    guarded at the stage's context (`cgsub_read`) and the guarded
    judgment's type there the motive's instance at the scrutinee
    (`cteq_read_motive`, through the motive curried over the identity
    type's components; `NbeSemIdJRead.v`), and related `idJ`s
    related at a stage where both scrutinees read pairs, each glued
    to the guarded instance at every later stage
    (`cper_idJ_stage`, `NbeSemIdJStage.v`), and related `idJ`s
    neutrals of one closure at a stage where both scrutinees read a
    neutral (`idJ_stage_ne`, `NbeSemIdJNe.v`, the motive read back
    under the singleton's pair at a variable, `NbeIdJVar.v`, with
    reflexivity's rules in `NbeSemIdJRefl.v`), and its congruence
    `E_idJ`, `T_idJ` (`csem_idJ`, `NbeSemIdJ.v`), given the Kan
    hypotheses `cper_idJ_stage` asks, and the fundamental lemma's
    motive (`NbeFundMotive.v`), with deep validity at sums and
    identity types (`NbeValidDeep.v`), the Kan clauses of `com_u`'s
    codes off their cofibration (`NbeKanUGlueOff.v`, through the
    identity equivalence, `NbeSemIdEquiv.v`, and `NbeKanCoe*.v`), and
    the clauses at codes of formers without parts, `nat`, the empty
    type and unit among them (`NbeKanCon.v`), and the Kan predicate
    against every right side at every valid type, sums and identity
    types among them (`NbeKanValidAny.v`), at decodings
    (`NbeKanElAny.v`) and at the codes of the formers with parts
    (`NbeKanCode*.v`, sums' and identity types' in
    `NbeKanCodeSumId.v`), and the fundamental lemma's cases at codes,
    decodings, lifts, Glue types and equalities of types
    (`NbeFundCodes.v`, `NbeFundEl.v`, `NbeFundLift.v`,
    `NbeFundGlue.v`, `NbeFundTyEq.v`), at C5's new types among them
    (`NbeFundSumId.v`, with `ccode_coh`'s clauses at the codes of sums
    and identity types), and the circle's eliminator at a composition
    (`NbeS1ind*.v`, `NbeSemFill.v`, `NbeSemS1indRhs.v`,
    `NbeSemS1indComRule.v`) with the fundamental lemma's cases at the
    circle (`NbeFundS1.v`), and its cases at the terms of the natural
    numbers, the empty type and unit (`NbeFundNat.v`, the motive
    keeping the premises of a successor and of `natrec`, `cnat_coh`;
    decisions.md, 2026-11-15), of sums (`NbeFundSum.v`) and of
    identity types but `E_idJ` (`NbeFundId.v`, an identity type's ends
    read from its well-formedness in the model). Next:
    - `idJ`'s congruence between types and motives that `cv_tyeq`
      relates (`E_idJ`). `csem_idJ` asks `ckv A A'` and `ckv C C'`,
      which `cv_tyeq` does not give, since `ckv` of a pair is not
      closed under `TE_split`; with equal sides `cv_idJ` gives
      `T_idJ`. Restate `csem_idJ`, through `cper_idJ_stage`,
      `cgsem_idJ_under_cong` and the guarded judgments' congruences
      that take a pair (`NbeSemGuardTransport.v`, `NbeSemGuardDc.v`,
      `NbeSemGuardScontrCong.v`, `NbeSemGuardIdJ.v`,
      `NbeSemIdJStage.v`), over a pair each side of which is valid,
      equal and Kan as a relation (`csv`, `ckanv`). Those congruences
      read the pair by `ckv_csv`, `ckanv_ckv`, `ckv_eq`, `ckv_l`,
      `ckv_dshift`, `ckv_dsubst`, `ckv_le` and `ckv_wk_up`; the last
      needs `ckanv` under substitutions of terms, as `ckv_subst`.
    - the fundamental lemma, as C4's `NbeFundamental.v`, its cases at
      C5's rules from these, `NbeFundNat.v`'s, `NbeFundSum.v`'s and
      `NbeFundId.v`'s.
    `NbeKanValid.v`'s `ckv` and `NbeKanValidParts.v`'s `cvalid` have
    their clauses at the new types.
    C4's readings of a stuck composition on
    faces (C1a's `StageCases.v`) are C5's at consistent clauses
    (`NbeStageCases.v`, as in `NbeComRead.v`). C4's `ReadingOrder.v` is C5's
    `CodeOrder.v`.
- (n5) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree;
  with `audit/cells.txt`'s C5 Norm line.
  C4's `GluingReifyS1.v` breaks under clauses here, whatever (n4)'s
  route: `rsys_nfsys` needs a `clause_ok C = false` case giving
  `nfs_absurd` (check `NormalForms.v`'s `clause_absurd` against
  `clause_not_ok`'s `entails [conj C] cbot`); `decide_face_shift` uses
  the dup-specific `csubst_up_shift`, to restate as `decide []
  (csubst (face_mgu C) (cshift a)) = true` for consistent `C` from
  `clause_tail_sat` (`NbeRbS1.v`; check for a Conj analogue of C4's
  `InstanceLaws.sat_entails_nil`); `nf_fhcom`'s entailments by
  `ccanon_entails`, whose premise `gs1_hcom` supplies (it quantifies
  over every `sigma`); and the `dup (face_mgu e)` sites of
  `GluingComBool.v` and `GluingKanEl.v`, restated alike. C5's
  `s1per_rb` asks for regular computations (`creg`) where C4's asked
  for `cmono`; a caller with only `cmono` needs a circle-only readback
  invariance under `vrel` instead.
