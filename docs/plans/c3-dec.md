# Plan: C3's Dec

The parts of C3's Dec (`CartesianCircle/`), written 2026-10-23 with
the decision of that date on the order of the work after C2's Dec
([decisions.md](../process/decisions.md)). Delete this file in the
batch that lands its last part. Each part leaves `make verify` green
and may split further; the parts landed are in
`git log -- theories/CartesianCircle`.

## Route

C2's route (`git show bd7aa07:docs/plans/c2-dec.md` keeps its plan,
and `git log -- theories/CartesianGlue` its parts (d1) to (d8d)), with
the circle after Sterling and Angiuli (arXiv 2101.11479v2, Figs. 10
and 11, p. 21): `base` and `loop` at a dimension are normal forms, a
composition in the circle between distinct dimensions and off its
cofibration is a value holding its tube and base, as their `fhcom`,
and `s1ind` on it evaluates `s1ind_com`, as their `ind_S1` on `fhcom`.
C3's Cons followed by route (ii) of the decision of 2026-10-22 on
C2's Cons, from the completeness model of (d3) and (d4), as C2's did
(`Consistency.v`, landed after (d4)).

## Parts

- (d1) The domain and evaluation, readback and the normalization
  function by fuel (`Domain.v`, `Evaluation.v`), landed.
- (d2) The laws of evaluation under renaming, stages and similarity,
  after C2's part (d2), with the cases of the circle: `RHcom`'s tube
  and base renamed and shifted as values, and `s1ind` on it as
  evaluation of `s1ind_com` at the identity stage. Split:
  - (d2a) the order of readings and monotonicity in the fuel
    (`FuelOrder.v`, `Fuel.v`), landed;
  - (d2b) the laws of readings and evaluation under renaming
    (`ReadingLaws.v`, `RenLaws.v`, `EvalRen.v`), landed;
  - (d2c) under stages (`StageLaws.v`, `EvalStage.v`,
    `EvalStageExt.v`), landed;
  - (d2d) similarity (`Similarity.v`, `EvalSimilar.v`), landed, with
    the stage of `vs1ind`'s loop branch fixed in C3's and C4's
    `Evaluation.v`.
- (d3) The completeness model, after C2's `NbePer*.v`, `NbeKan*.v` and
  `NbeSem*.v`, with a clause at the circle relating `base`, `loop` at
  a dimension, neutrals and stuck compositions, by induction as C3's
  computability at the circle is (`OpenComputability.v`). Split after
  C2's parts (d3a) to (d3f) (`git log -- theories/CartesianGlue`):
  - (d3a) computations and the relations, with `cs1` at the circle
    (`Computations.v`, `NbePer.v`), landed;
  - (d3b) their PER laws, with `cs1`'s symmetry and transitivity by
    induction on it (`NbeS1Laws.v`, `NbeClaws.v`, `NbePerGlue.v`,
    `NbePerLawsGlue.v`, `NbePerLaws.v`), landed;
  - (d3c) split after C2's (d3c1) to (d3c3): (d3c1) regularity, the
    laws at bool, similarity, with `cs1`'s invariance by induction on
    it, and extensionality (`NbeRegular.v`, `NbeBoolLaws.v`,
    `NbeSimClo.v`, `NbeSimNe.v`, `NbeSimS1.v`, `NbeSimGlue.v`,
    `NbeSim.v`, `NbePerExt.v`), landed; (d3c2) the cofinal order,
    shifts and renaming, with `cs1`'s laws by induction on it
    (`NbeS1Order.v`, `NbeCofinalGlue.v`, `NbeCofinal.v`,
    `NbePerShiftGlue.v`, `NbePerShift.v`, `NbePerRen.v`), landed;
  - (d3d) reflection, gluing, readback and definedness at every type,
    split after C2's (d3d1) to (d3d3): (d3d1) valid contexts, the
    statements and their cases at bool, Σ and the circle, readback at
    the circle by induction on `cs1` (`NbeCtx.v`, `NbeGlue.v`,
    `NbeGlueBool.v`, `NbeNePair.v`, `NbeGlueSigma.v`, `NbeGlueS1.v`),
    landed; (d3d2) the cases at Π and paths (`NbeNeApp.v`,
    `NbeGluePi.v`, `NbeNePath.v`, `NbeGluePath.v`), landed; (d3d3)
    the cases at Glue types and at every type, with the circle's, and
    the readings of if (`NbeGlueGlue.v`, `NbeNeUnglue.v`,
    `NbeGlueGlueRefl.v`, `NbeReify.v`, `IfReadings.v`, `NbeNeIf.v`),
    landed;
  - (d3e) related substitutions and the semantic judgments, split
    after C2's (d3e1) to (d3e3): (d3e1) related substitutions, the
    judgments, their structural and variable rules, and the circle's
    rules of formation, `base` and `loop` (`NbeSubst.v`,
    `NbeSemJudg.v`, `NbeSemForm.v`, `NbeSemVar.v`, `NbeSemS1.v`),
    landed; (d3e2) the rules of Π, Σ, paths, `if` and splits (C2's
    `NbeBeta.v`, `NbeSemMotive.v`, `NbeSemPi.v`, `NbeSemSigma.v`,
    `NbeSemPath.v`, `NbePlam.v`, `NbeSemPathLam.v`, `NbeSemIfStage.v`,
    `NbeSemIf.v`, `NbeSplit.v`, `NbeSemSplit.v`), landed; (d3e3) the rules of
    Glue types (C2's `NbeSemGlueTy.v`, `NbeUnglueCross.v`,
    `NbeGlueEval.v`, `NbeSemGlue.v`, `NbeSemUnglue.v`), landed;
  - (d3f) composition and the Kan predicate, with its case at the
    circle, split after C2's (d3f1) to (d3f5): (d3f1) composition at
    bool on computations, the premises of composition, and the Kan
    predicate at bool, Σ, Π, paths and lines (C2's (d3f1) to (d3f3):
    `NbeComStage.v`, `NbeComRead.v`, `NbeComBool.v`,
    `NbeSemComPrem.v`, `NbeSemComBool.v`, `NbeKan.v`, `NbeKanBool.v`,
    `NbeKanFill.v`, `NbeKanSigmaLaws.v`, `NbeKanSigma.v`,
    `NbeKanPiLaws.v`, `NbeKanPiBody.v`, `NbeKanPi.v`,
    `NbeKanPathLaws.v`, `NbeKanPath.v`, `NbeKanLine.v`,
    `NbeKanLinePi.v`), landed, with `cs1`'s projections renamed
    `chtube` and `chbase`, since `NbeComStage.v`'s `ctube` shadowed
    them; (d3f2) the Kan predicate at the circle, new: a composition
    at the circle relates by `cs1_hcom` off its cofibration, to its
    tube where the cofibration holds and to its base along a trivial
    direction (`NbeKanS1Read.v`, `NbeKanS1.v`), landed, without induction on `cs1`,
    since the premises of composition relate the tubes and bases at
    every stage; (d3f3) at Glue types (C2's (d3f4),
    `NbeKanGlueOn.v` to `NbeKanGlue.v`), split after C2's (d3f4a) to
    (d3f4d3): (d3f3a) a Glue type on its cofibration, fiber types,
    contractions, glue and weak glue (C2's (d3f4a) to (d3f4c):
    `NbeKanGlueOn.v`, `NbeKanFiber.v`, `NbeKanWglue.v`,
    `NbeKanContr.v`, `NbeLineStage.v`, `NbeKanWtube.v`,
    `NbeKanWhcom.v`, `NbeKanWeak.v`), landed, each C2's file unchanged; (d3f3b) the incoherent
    composition (C2's (d3f4d1) to (d3f4d2): `NbeKanGlueUng.v`,
    `NbeKanIcomPrem.v`, `NbeLineInstance.v`, `NbeKanIcomB.v`,
    `NbeKanIcomTube.v`, `NbeKanIcomFib.v`, `NbeKanIcomW.v`,
    `NbeKanIcomX.v`, `NbeKanIcom.v`), landed, each C2's file unchanged; (d3f3c) the aligned composition
    and the predicate at Glue types (C2's (d3f4d3):
    `NbeKanIcomAlign.v`, `NbeKanAlignTube.v`, `NbeKanAlign.v`,
    `NbeKanExt.v`, `NbeKanGlue.v`, with C2's `ModelComPath.v`'s
    `csubst_cshift` restated there), landed; (d3f4) at every line, with
    the circle's case, and the rules of composition (C2's (d3f5),
    `NbeFiberEq.v` to `NbeSemCom.v`), split after C2's (d3f5a) to
    (d3f5g): (d3f4a) fibers and contractions as equal closures and
    the premises of the incoherent composition for the widened tube
    (C2's (d3f5a) to (d3f5c): `NbeFiberEq.v`, `NbeReach.v`,
    `NbeContrEq.v`, `NbeEquivContr.v`, `NbeKanIcomContr.v`,
    `NbeKanIcomKan.v`), landed, each C2's file unchanged; (d3f4b) validity of a pair at every
    substitution of dimensions, with a clause at the circle, and its
    closure under substitutions (C2's (d3f5d): `NbeKanValid.v`,
    `NbeKanValidDsubst.v`, `NbeValidSubst.v`), landed; (d3f4c) the Kan
    predicate at every valid line, with the circle's case from
    (d3f2) (C2's (d3f5e) and (d3f5f): `NbeKanLineGlue.v` to
    `NbeKanLineAll.v`), landed; (d3f4d) the semantic rules of composition
    (C2's (d3f5g): `NbeSemComTypes.v`, `NbeSemCom.v`), taken as they
    stand after C2's (d4d1), with the files their congruence asks for
    (C2's `NbeSemEquiv.v` and `NbeKanLineEq.v`), landed.
- (d4) Its fundamental lemma, with `s1ind` by induction on the clause
  at the circle; completeness of readback. C3's Cons followed here.
  Split after C2's (d4a) to (d4g), whose `NbeSemEquiv.v` and
  `NbeKanLineEq.v` came with (d3f4d):
  - (d4a) the Kan predicate of a pair at each type former, with
    `ckanv_s1`, and the equation of composition at a Glue line (C2's
    (d4a) to (d4d2): `NbeKanLineCong.v`, `NbeSemComGlue.v`), landed;
    C2's `NbeValidSym.v`, which nothing reads, is not restated;
  - (d4b) the formation laws of validity, the deep motive and the
    motives of the fundamental lemma, with the circle's cases (C2's
    (d4e) and (d4f1): `NbeValidForm.v`, `NbeValidDeep.v`,
    `NbeFundMotive.v`, `NbeFundTyEq.v`), landed, the last two C2's
    files unchanged;
  - (d4c) the fundamental lemma, with the cases at the circle's rules,
    `s1ind` by induction on `cs1` (C2's (d4f2): `NbeFundGlue.v`,
    `NbeFundamental.v`), split after the decision of 2026-10-23 on
    coherence at the circle: (d4c1) `cs1` stable at `base` and `loop`
    and coherent at a stuck composition, with its laws, reflection
    excluding `base` and `loop`, gluing at the circle by induction on
    `cs1` and the Kan predicate's coherence (`NbePer.v` to
    `NbeKanS1.v`), landed; (d4c2) the readings of `s1ind` and its
    cases at `base`, `loop` and neutrals, split: (d4c2a) the readings
    and `s1ind` on computations at `base` and at a normal form that
    selects no branch (`S1indReadings.v`, `NbeNeS1ind.v`), landed;
    (d4c2b) the case of the semantic rule at one stage at `base`
    (`NbeSemS1indStage.v`), landed; (d4c2c) the case at neutrals, with
    the branch at `loop` read back at a fresh dimension, related there
    by the motive shifted past it (`NbeSemS1indNe.v`), landed; (d4c2d) the
    case at `loop`, glued to the branch at `loop` applied
    and, where the dimension is an endpoint, to the branch at `base`,
    with the boundary premises of `T_s1ind` (`NbeSemS1indLoop.v`),
    landed; (d4c3) its case at a stuck
    composition by induction on `cs1`, and the semantic rules of
    `s1ind` with its computation rules, split: (d4c3a) the reading of
    `s1ind` where its scrutinee reads a stuck composition, the
    evaluation of `s1ind_com` under the scrutinee's base and tube and
    the branches, as computations (`S1indReadings.v`,
    `NbeHcomS1ind.v`), landed; (d4c3b) the filler of a stuck
    composition in the circle related at every stage of its line, with
    its ends, split: (d4c3b1) the filler at every stage, to the tube
    where the cofibration holds and to the base at the source (by
    `ckan_s1`; `NbeFillS1.v`), landed; (d4c3b2) the composition at the
    target, the filler there, related to the scrutinee at every stage,
    for a scrutinee related to itself at every stage
    (`NbeFillS1End.v`), landed; (d4c3c) split:
    (d4c3c1) the motive along that filler, its substitutions related
    at every point, semantically equal there by the motive's `csv` and
    Kan by its `ckanv` (`NbeS1indLine.v`), landed; (d4c3c2) the
    `s1ind`s of the tube and base inside `s1ind_comt` as instances of
    the `s1ind` of a variable, whose branches are variables too, under
    substitutions sending it to the base or to the tube read at the
    line's dimension, with their rests related (`NbeS1indVar.v`),
    landed; not similar to the `s1ind` of a variable consed to the
    environment, as first planned, since the tube's scrutinee is read
    two fuels later and the branch at `loop` is an eta-expansion
    (decisions.md, 2026-10-23); (d4c3d) the rule
    at a stage where both scrutinees read stuck compositions, split:
    (d4c3d1) the context of the `s1ind` of a variable, semantic, with
    the motive weakened past it, the scrutinee and the branch at
    `base` (`NbeS1indCtx.v`), landed; (d4c3d2) split: (d4c3d2a) from
    a motive valid at every substitution of dimensions, the branch at
    `loop` and its endpoints there, from (d4c3d1) one dimension later,
    and the weakened motive's validity (`NbeS1indCtx.v`), with the
    substitution at the base related in the context under `cs1env`
    (`NbeS1indSub.v`), landed; (d4c3d2b) the substitution along the
    tube related in the context at the stages of the line where the
    composition's cofibration holds, since the tube is read only
    there (`NbeS1indSub.v`), landed; (d4c3d3) the rule, split:
    (d4c3d3a) its case `cs1_nf`, at a stage where both scrutinees read
    one normal form stably, as the disjunct of `crefl`, and its
    instance at `s1var` (`NbeSemS1indNf.v`), landed; (d4c3d3b) the
    rest, by induction on `cs1`, the scrutinee taken as a variable so that the
    cases at `base`, `loop` and neutrals apply to tubes and bases, at
    the instances of (d4c3c2) in a context of the circle, the branch
    at `loop` as a path and the branch at `base`, and
    each `s1ind` glued to its `s1ind_com` through the coherence
    `s1coh` (`NbeGlue.v`'s `cglue`, against the composition that
    `rcof_s1ind_hcom` reads at each stage where the scrutinee is
    stuck), the stages assembled by `crefl` as `NbeSemIf.v` does,
    split: (d4c3d3b1) the substitution along the tube at the
    composition's source related to the substitution at the base,
    where the cofibration holds, for `ckan_at`'s third premise
    (`NbeS1indSub.v`), landed; (d4c3d3b2) at a stage where both
    scrutinees read stuck compositions, the evaluations of
    `s1ind_comt` related at the motive at the scrutinee, split:
    (d4c3d3b2a) related at the line's end by `s1line_kan`, from the
    `s1ind`s of the bases, of the tubes and of the tube at the source
    and the base related at their instances of `s1var`, the types of
    those instances matched to the line's by the motive's `csv`
    (`NbeS1indCom.v`), landed; (d4c3d3b2b) the line's end transported
    to the motive at the scrutinee by `NbeFillS1End.v`, for
    scrutinees read from terms (`NbeS1indComEnd.v`), landed; (d4c3d3b3) the `s1ind`s glued to those
    compositions at the later stages, by the cases of `s1coh` and
    `s1stuck`, split: (d4c3d3b3a) the gluing by `cglue`, from the
    `s1ind`'s relation to the composition at the stages along a
    trivial direction or where the cofibration holds, and that of the
    evaluation of `s1ind_comt` it reads at the other stages
    (`NbeS1indGlue.v`), landed; (d4c3d3b3b) the first two kinds of
    stage, by the line's Kan laws at that stage and the `s1ind`s of the
    pairs of `s1coh_diag` and `s1coh_tube`, split: (d4c3d3b3b1) the
    Kan laws of the composition at every stage, from the line's
    `ckan_at` there (`NbeS1indLine.v`'s `s1line_kan_at`,
    `NbeS1indCom.v`'s `s1v_com_at`), landed; (d4c3d3b3b2) the `s1ind`
    related to the composition there, transported to the motive at the
    scrutinee as `NbeS1indComEnd.v` does at the scrutinee's stage, from
    its relation there to the other side's `s1ind` of the tube at the
    target or of the base (`NbeS1indComEnd.v`'s `s1v_com_on`), landed; (d4c3d3b3c) the stuck
    stages, by those of `s1coh_htube` and `s1coh_hbase`, the
    composition there read under the shifted scrutinee's own tube and
    base, which `cs1` relates to the shifted ones only as elements of
    the circle (decisions.md, 2026-10-23), split: (d4c3d3b3c1) the
    environment of `s1ind_comt` by its parts (`cs1envp`) and the filler
    with the other side's scrutinee given by its tube, base and
    cofibration (`NbeFillS1.v`'s `s1parts`), landed; (d4c3d3b3c2) the line and
    the rests by parts (`NbeS1indLine.v`, `NbeS1indVar.v`), landed;
    (d4c3d3b3c3) `s1v_com` by parts (`NbeS1indComTy.v`, `NbeS1indCom.v`), landed; (d4c3d3b3c4)
    the stuck stages, the shifted composition's evaluation moved to the
    stage `dvar` and its environment read as `cs1envp` of the shifted
    tube and base, split: (d4c3d3b3c4a) the parts read at a stuck
    stage: the substitution of dimensions through `s1ind_comt` and the
    shifted environment as `cs1envp` of the shifted parts
    (`NbeHcomS1ind.v`), and `s1parts` between the shifted scrutinee and
    the scrutinee's shifted tube and base (`NbeFillS1.v`'s
    `s1parts_stuck`), landed; (d4c3d3b3c4b) the stuck stages' relation,
    by `s1v_com` at the stuck stage with those parts, the evaluation
    of `s1ind_comt` there related to the shift of that at the
    scrutinee's stage (`NbeS1indStuck.v`'s `s1v_com_stuck`), landed; (d4c3d3b4) the induction on `cs1`, with
    `s1v_stage_nf` at `cs1_nf`, and the rule at every stage by
    `crefl`, split: (d4c3d3b4a) the substitutions of `s1var` at the
    base, along the tube and at the source with the other side's
    scrutinee given by its tube, base and cofibration
    (`NbeS1indSub.v`), as the decision of 2026-10-23 states the
    evaluations, for the stuck stages' premises, landed; (d4c3d3b4b)
    the induction, split: (d4c3d3b4b1) the relation at one stage for
    scrutinees cofinal to two computations (`s1vrel`), at `cs1_nf`, its
    induction with the case `cs1_hcom` as a premise (`s1vrel_hcom`),
    and the rule by `crefl` (`NbeS1indRule.v`), landed; (d4c3d3b4b2)
    the case `cs1_hcom`, split: (d4c3d3b4b2a) the instances of
    `s1var` related from `s1vrel` at the computations their scrutinees
    read (`NbeS1indRule.v`'s `s1v_rule_of` and `s1vrel_cof`), the
    premises of `s1v_com` at the base, along the tube and at the source
    from `s1vrel` at the bases, the tubes and the tube at the source
    against the base, by `s1v_sub_base`, `s1v_sub_tube` and
    `s1v_sub_src` (`NbeS1indInst.v`), landed; (d4c3d3b4b2b) the trivial
    stages, split: (d4c3d3b4b2b1) `s1vrel`'s scrutinees cofinal up to
    similarity (`c1sim`, decisions.md, 2026-10-23), and the `s1ind`
    at the scrutinee read as an instance of `s1var` in the larger
    context of `cs1envp` (`NbeS1indSelf.v`'s `s1self`), its relations
    those of the `s1ind` by `cper_csim_iff`, landed; (d4c3d3b4b2b2)
    the substitution `s1self` related to `s1sub` at the base and along
    the tube given the scrutinees related, the branch at loop by the
    semantic path eta (`NbeSemPathLam.v`'s `csem_path_eta`)
    (`NbeS1indSelfSub.v`), landed; (d4c3d3b4b2b3) the `s1ind` related to the
    instances at the target and at the base, for `s1v_com_on`, the
    scrutinees related by the pairs of `s1coh`, by
    `crefl` stage by stage (`NbeS1indRule.v`'s `s1v_rule_sim`): at a later stage
    where the direction becomes trivial the pair of `s1coh_tube` no
    longer applies, and the relation goes through the instance at the
    base by `s1coh_diag` and the tube at the source
    (`NbeS1indSelfOn.v`, `NbeS1indSelfTube.v`), landed; (d4c3d3b4b2c)
    the stuck stages: the premises of `s1v_com_stuck` by
    `NbeS1indInst.v` against the shifted parts, from `s1vrel` at the
    pairs of `s1coh_htube` and `s1coh_hbase` (`NbeS1indStuckInst.v`),
    landed; (d4c3d3b4b2d) the
    assembly, split: (d4c3d3b4b2d1) `c1sim` the chains of steps
    cofinal up to similarity, and what moves along it
    (`NbeS1indMove.v`; decisions.md, 2026-10-23), landed;
    (d4c3d3b4b2d2) the assembly itself, split: (d4c3d3b4b2d2a) the
    third premise of `s1v_com_stuck`, the tube at the source against
    the base under the stuck stage's own parts, which no pair of
    `s1coh` gives and `s1vrel` (neither symmetric nor transitive)
    cannot compose: composed in the model through the shifted parts,
    from `s1vrel` at the scrutinee's own tube at the source against
    its base (`NbeS1indStuckSrc.v`, replacing `NbeS1indStuckInst.v`'s
    premise; decisions.md, 2026-10-23), landed; (d4c3d3b4b2d2b) one
    side glued by `cper_s1ind_hcom` to its own evaluation `D` of
    `s1ind_comt`, given `D` related to itself and to the side's
    instances at the line's end, with the branches of `s1var` (`var 2`,
    the path eta of `var 1`) for `Hb` and `Hp`, from `s1vrel` at the
    pairs of `s1coh` of the side's scrutinee and at its tube at the
    source against its base (`NbeS1indSide.v`'s `s1v_side`), landed;
    (d4c3d3b4b2d2c) the two
    sides: each side glued by `cper_s1ind_hcom` to its own
    evaluation of `s1ind_comt`, those related by `s1v_com` and
    `s1v_com_end` from the inductive hypotheses at the tubes and bases
    moved to the scrutinees' along `c1sim` (`s1vrel_sim`,
    `c1sim_tube_base`, `c1sim_cs1`), with the premises of
    `s1v_com_on` from `NbeS1indSelfOn.v` and `NbeS1indSelfTube.v` and
    those of `s1v_com_stuck` from `NbeS1indStuckInst.v`, each side's
    premises of `s1v_side` from `s1v_com_at` by the PER laws at the
    line's end, so that no premise is needed with the sides swapped, so
    `s1vrel_hcom` holds and `s1v_rule` loses its premise
    (`NbeS1indVarRule.v`'s `s1var_rule`), landed;
    (d4c3e) the semantic rules of `s1ind` (`NbeSemS1ind.v`), split:
    (d4c3e1) the computation rule at `base`, `s1ind` cofinal with its
    branch there, landed; (d4c3e2) the rule at `loop`, which at an
    endpoint relates the branch at `base` to the branch at `loop`
    there, so it asks the premises of `T_s1ind`, the boundary of the
    branch at `loop` among them, since `csem_has_ty` of the `s1ind`
    alone does not give it (`csem_s1ind_loop`), landed; (d4c3e3) congruence, by `s1var_rule` at the substitution
    sending the variable and the branches to the scrutinee, the branch
    at `loop`'s path abstraction and the branch at `base`
    (`NbeSemS1indCong.v`), the `s1ind` of the redex that `s1var` reads
    related to that of the branch through a computation similar to the
    one and cofinal with the other (`NbeS1indBeta.v`), landed;
    (d4c3e4) the rule at a composition (`E_s1ind_com`), split:
    at a stage where the scrutinee reads a stuck composition the
    `s1ind` is glued by `cper_s1ind_hcom` to the term `s1ind_com`
    itself, on the same side, so the parts compare the evaluation of
    `s1ind_comt` in `cs1env` with that of the term `s1ind_com`, whose
    parts are the terms the environment's entries evaluate: (d4c3e4a)
    the term side's line: its substitution related to `s1line_sub`'s
    at every point of the line, the filler of the terms against `F`,
    the tail as `s1line_rest_sub`'s, so the two lines are equal and Kan
    against each other at every later stage, the term side's terms
    read past the four entries of `cs1envp` (`NbeS1indTermLine.v`),
    landed; (d4c3e4b) the bases and
    tubes: the instances of `s1var` in `cs1env` related to the `s1ind`s
    of the terms by `s1var_rule` at a substitution related to `s1sub`,
    the branch at `loop` by `NbeS1indBeta.v`, and the tube at the source
    against the base on the term side from the semantic premises,
    split: (d4c3e4b1) at the base (`NbeS1indTermInst.v`'s
    `s1t_inst_base`), landed; (d4c3e4b2) along the tube, the term
    side's tube related to the scrutinee's by hypothesis, and the tube
    at the source against the base by `s1var_rule` at `s1v_sub_src`
    (`s1t_inst_tube`, `s1t_inst_src`), landed;
    (d4c3e4c) the stuck stages: the two evaluations related by the
    line's `ckan_at`, at types matched as `NbeS1indComTy.v` matches
    them, the term `s1ind_com` read past the four entries as the term
    composition there (`NbeS1indTermCom.v`'s `s1t_com_at`,
    `NbeS1indTermSyntax.v`'s `s1t_com_term`), landed;
    (d4c3e4d) the rule, split: (d4c3e4d1) at the stuck stages, the
    evaluation of `s1ind_comt` that the `s1ind` reads related to the
    right side shifted there, by `s1t_com_at`, `s1t_com_term` and
    `s1v_com_end`, `s1t_com_at`'s premises from the rule's semantic
    premise on the scrutinee (`NbeS1indTermStuck.v`'s `s1t_stuck`),
    landed;
    (d4c3e4d2) along a trivial direction and where the cofibration
    holds, both sides equal the `s1ind` of the base or of the tube at
    the target by the semantic rules under the extended cofibrations
    (`csem_com_refl`, `csem_com_tube`, `csem_s1ind`), split:
    (d4c3e4d2a) the filler of a composition in the model, typed, at
    `r` the base and on the cofibration the tube, from the premises of
    `T_com` as `ccom_coh` states them (`NbeSemFill.v`), as
    `FillTyping.v` types it, landed; (d4c3e4d2b) the right side `s1ind_com`
    typed in the model at the motive at the filler (its line valid by
    `cv_ty_subst1`, its tube at the line by `cv_fill_tube`), and the
    two rules at those stages, each with the stage's entailment as a
    premise, all valid at every substitution of dimensions from the
    premises of `T_s1ind` and of `T_com` at the circle so valid
    (`NbeSemS1indRhs.v`), landed; (d4c3e4d3) the
    rule `E_s1ind_com` in the model, by `cper_s1ind_hcom` at a stuck
    scrutinee and by (d4c3e4d2b) at the other stages
    (`NbeSemS1indComRule.v`), landed; (d4c4) the fundamental lemma,
    split: (d4c4a) the motive of a typing gains a clause holding the
    premises of `T_s1ind` valid, with those of its scrutinee's
    composition (`cs1ind_coh`), as `ccom_coh` holds those of `T_com`,
    since `E_s1ind_loop` and `E_s1ind_com` premise only the typing of
    the `s1ind`, and the cases at the circle's rules
    (`NbeFundMotive.v`, `NbeFundS1.v`), landed; (d4c4b) the cases at
    the Glue rules and the lemma itself (C2's `NbeFundGlue.v` and
    `NbeFundamental.v`, with `cv_typing`'s new clause), landed;
  - (d4d) completeness of normalization (C2's (d4g):
    `NbeCompleteness.v`), landed.
- (d5) As C2's (d5b1) and (d5b2), whose (d5a), readback writing a
  `glue`'s part as a system, C3's (d1) already had: equality under
  cofibration hypotheses from its instances at the faces, the laws of
  `whd`, the inversion of typing at each head (C2's (d6b1)) and the
  decision of type equality from a decider of term equality, for all
  terms and types, as C2's were before its (d7b) made them plain
  (`FaceDecision.v`, `Whd.v`, `Inversion.v`, `TypeDecision.v`),
  landed.
- (d6) Gluing for soundness, as C2's (d6), split after its parts
  (`git log -- theories/CartesianGlue`); C2's (d6a) plainness comes
  with the first part that reads it, and its (d6b2) and (d6b3), off
  its route, are restated only as far as later parts use them:
  - (d6a) normal forms as a relation, with the circle's (`base`,
    `loop` at a dimension variable, neutrals, a stuck composition in
    the circle with its tube a system, a neutral `s1ind` whose motive
    has no Glue type, as `if`'s), their typing, inversion by the head
    and conversion of the context (C2's (d6b4) first half: `NfOf.v`,
    `NfOfInv.v`, `NfOfCtx.v`), landed;
  - (d6b) equality from the instances at a system's faces and the
    uniqueness of normal forms up to judgmental equality, with the
    laws of systems they read from C2's `Representatives.v` and
    `Uniqueness.v` (`SysLaws.v`, `SysFaces.v`, `NfOfUnique.v`),
    landed;
  - (d6c) the gluing relation and its laws, as C2's (d6b5) and (d6c1)
    to (d6c3): (d6c1) the relation, its clause at the circle an
    inductive `gs1` (decisions.md, 2026-10-31), and (d6c2) its
    closure under judgmental equality and conversion (`GluingS1.v`,
    `Gluing.v`, `GluingConv.v`), landed; (d6c3) renaming, with the
    normal forms' (`NfOfRen.v`, `GluingRenaming.v`), and (d6c4) glued
    types (`GluingTypes.v`, `GluingTypeParts.v`), landed, with
    `gs1_hcom` asking that the reading's cofibration not hold; (d6c5)
    reflection and reification, at the circle by induction on the fuel
    (`GluingReflectionLaws.v`, `GluingReifyS1.v`,
    `GluingReflection.v`), landed, without C2's `GluingReifyTy.v`,
    which reifies the motives free of Glue types that plainness keeps;
  - (d6d) on, after C2's (d6c4) to (d6c8): the semantic judgments and
    their rules, with the circle's `base`, `loop`, `s1ind` and
    composition, and the glued fundamental lemma. (d6d1) glued
    environments, the semantic judgments and the rules of variables,
    `bool`, conversion, Π, Σ, paths, cofibrations, `glue` and
    `unglue`, each C2's file unchanged but for the example of
    `GluingGlue.v` (`GluingEnv.v`, `GluingSemantic.v`,
    `GluingPiSigma.v`, `GluingPaths.v`, `GluingCof.v`,
    `GluingGlue.v`), landed; (d6d2) the gluing relation under
    similarity, with the circle's clause by induction on `gs1`, C2's
    composition at `bool`, and the rules of the circle's formation,
    `base`, `loop` and composition (`GluingSim.v`, `GluingComBool.v`,
    `GluingS1Rules.v`), landed; (d6d3) C2's (d6c6c) to (d6c8a): the
    glued validity of lines, the circle valid as `bool` is, `com` at
    every valid line, with the circle's case by `GluingS1Rules.v`, the
    glued rule of Glue type formation and glued substitutions
    (`SubstInstances.v`, `GluingValid.v`, `GluingComPath.v`,
    `GluingComSigma.v`, `GluingComPi.v`, `GluingFiber.v`,
    `GluingComGlue.v`, `GluingComGlueRule.v`, `GluingComGlueValid.v`,
    `GluingCom.v`, `GluingGlueType.v`, `GluingSubst.v`), landed, each
    C2's file unchanged but for `GluingValid.v` and `GluingCom.v`;
    (d6d4) the rules of `if` and `s1ind` and the glued fundamental
    lemma, for plain terms, since the experiment on lifting
    plainness ended without planning the lift (decisions.md,
    2026-10-31), split: (d6d4a) plainness with an `s1ind`'s motive
    free of Glue types, as an `if`'s, reification of glued types free
    of Glue types and the rule of `if` (`Plain.v`, `GluingReifyTy.v`,
    `GluingIf.v`), landed; (d6d4b) the rule of `s1ind`, split:
    (d6d4b1) normal forms at the circle, the glued environment under
    a circle motive's binder, a glued path's body at a fresh
    dimension, and the glued `s1ind` at one stage where the
    scrutinee reads a normal form or is out of fuel
    (`GluingS1indNf.v`), landed; (d6d4b2) the parts of a term glued to
    a stuck composition, the filler of those glued at the circle along
    its line to the filler `s1ind_comt` evaluates, and a motive glued
    at every glued environment glued along the filler's line at its
    value (`GluingS1indFill.v`), landed; (d6d4b3) the glued `s1ind` at
    a stuck composition, at the level of values (decisions.md,
    2026-10-31, since the glued rule of `com` needs its tube glued at
    every environment, and `s1ind_comt`'s is glued only where the
    cofibration holds), split: (d6d4b3a) the Kan property at one
    environment, its tube glued as a value where the cofibration holds
    and its base at every stage, at the lines `bool` and the circle,
    from `GluingComBool.v`'s and `GluingS1Rules.v`'s stage lemmas
    (`GluingComAt.v`), landed, with (d6d4b2)'s filler now its
    instance; (d6d4b3b) evaluation under a substitution against
    evaluation under the environment of the substitution's values, as
    a relation of readings that evaluation, readback and the gluing
    relation respect, as `Similarity.v`, `EvalSimilar.v` and
    `GluingSim.v` are for renamings, so that the motive at the
    filler's term, which `s1ind_comt`'s line is, is glued where the
    motive at the filler's value is. The relation is graded by a fuel
    `g`, its closures' substitutions below their environments at every
    fuel up to `g`, since a closure's body evaluates its substitution's
    terms at every fuel it is applied at, so no single fuel offset
    bounds them; gluing then passes from the readings of a family of
    environments evaluated at growing fuels, each at its own grade.
    Split: (d6d4b3b1) the order, its reflexivity, its inclusion of the
    order of the fuel and of similarity, its composition with both,
    and its laws at renaming, environments, reflection, the
    projections, `unglue` and the stuck composition at `bool`
    (`SubstOrder.v`, `SubstOrderLaws.v`), landed; (d6d4b3b2)
    evaluation, `unglue`, application, path application, `if`,
    `s1ind` and readback respect it, at every fuel up to the grade, by
    induction on the fuel as `EvalSimilar.v`'s (`EvalSubstOrder.v`),
    landed; (d6d4b3b3) the gluing
    relation and glued types pass to a reading below a family of glued
    ones, and the motive at the filler's term is glued
    (`GluingSubstOrder.v`, `GluingS1indLine.v`), landed; (d6d4b3c) the
    Kan property at one environment at path, Σ and Π lines, whose
    lines at a filler or a coercion need (d6d4b3b), and at every line
    free of Glue types, by induction on the line as `GluingCom.v`'s,
    split: (d6d4b3c1) the property as a predicate on a line,
    `glued_com_at`, its tube glued at each stage of the line's context
    where the cofibration holds, with its cases at `bool` and the
    circle from `GluingComAt.v`'s and at path lines from the case at
    the line's part (`GluingComAtLine.v`, `GluingComAtPath.v`),
    landed; (d6d4b3c2) Σ lines, the family at the filler by
    `GluingSubstOrder.v`'s `glued_ty_subst1` (`GluingComAtSigma.v`),
    landed;
    (d6d4b3c3) Π lines, split: (d6d4b3c3a) the coercion at one
    environment and its filler, with the domain of a Π line at a stage,
    renamed and at its closure renamed past a variable
    (`GluingComAtCoe.v`), landed; (d6d4b3c3b) Π lines, the `λ` of
    `com_pi` glued at each stage and renaming, the family at the
    coercion's filler (`GluingComAtPi.v`), landed; (d6d4b3c4) every line free of Glue types, by
    induction on `ty_size` (`GluingComAtAll.v`), landed;
    (d6d4b3d) the glued `s1ind` at a stuck composition, split:
    (d6d4b3d1) (d6d4b1)'s lemma under a glued environment and a motive
    glued at every glued environment, the motive at the environment
    shifted past a dimension as one substitution, and the loop branch
    of `s1ind_comt` glued as the eta-expansion of a glued path
    (`GluingS1indEnv.v`), landed; (d6d4b3d2) by induction on `gs1` at
    the scrutinee's reading, its statement over every glued
    environment and glued branches, since the tube's `s1ind` reads
    under the environment restaged, split: (d6d4b3d2a) the branches
    glued as one predicate (in `GluingS1indNf.v`, whose section takes
    it) stable under stages and the loop branch's
    eta-expansion, the readings of the tube's and the base's `s1ind`
    below `vs1ind` at the motive under the environment restaged (by
    `fuel_mono` and `eval_sim`'s clause at `vs1ind`), the tube's
    scrutinee glued, and the types and `kan_ok` of the composition
    (`GluingS1indHcomParts.v`), landed; (d6d4b3d2b) the induction: at
    a stuck composition through `E_s1ind_com` and `glued_com_at_all`
    at the line of GluingS1indLine.v's `glued_ty_s1ind_line`, the
    tube's induction hypothesis at the stage
    `dscons (τ 0) (dcomp τ dshift)` of `glued_tube_path`'s value
    (`GluingS1indHcomCase.v`, `GluingS1indHcom.v`), landed; (d6d4b4)
    the glued rule `glued_T_s1ind`, the branches glued by the glued
    judgments of the premises, the loop branch as a path
    (`GluingS1ind.v`), landed; (d6d4c) the glued
    fundamental lemma for plain terms, as C2's
    (`GluingFundamental.v`), landed.
- (d7) and (d8) As C2's: the decision of equality of plain terms and
  types, and the checker with its certificate. (d7) restricts (d5)'s
  deciders to plain terms, as C2's (d7b) did, since plainness stays
  (decisions.md, 2026-10-31). (d7) is split as C2's: (d7a) soundness
  of normalization for plain terms, equality by normal forms and its
  decision, with the decision of syntactic equality (`Decision.v`,
  `SyntaxDec.v`), landed; (d7b) (d5)'s deciders asked only about
  plain terms and types, the decision of the equality of plain types
  and both deciders under cofibration hypotheses (`FaceDecision.v`,
  `TypeDecision.v`, `Decision.v`), landed.
  (d8) is split as C2's (decision of 2026-10-23 on the checker's
  fragment), each part restating C2's with the circle's rules:
  - (d8a) the inversion of type equality under any hypotheses, with
    `Whd.v`'s laws of stronger hypotheses and prime lists (`Primes.v`,
    `HypInversion.v`), landed;
  - (d8b) the checker's cases: C2's (`CheckerCases.v`,
    `CheckerTypes.v`, `CheckerRules.v`, `CheckerIntro.v`,
    `CheckerGlue.v`) unchanged, and the circle's formation, `base`,
    `loop` and `s1ind` (`CheckerS1.v`), landed;
  - (d8c) the recursion over the fragment and the decision of typing
    (C2's `Checker.v`, `CheckerDecision.v`), with `base`, `loop` and
    `s1ind` in the fragment, landed;
  - (d8d) the certificate on given domains (C2's
    `Certificates/DecGlue.v`), the last part.
