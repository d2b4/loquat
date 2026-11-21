(** C4's instances of the classes of LibCubical's NbeModel.v, the
    interface of the completeness model that LibCubical's NbeKan.v,
    NbeKanBool.v, NbeKanU.v, NbeKanExt.v and NbeKanMove.v read: the
    interval at the stages, the model's base, the formers Π, Σ, paths
    and Glue, the
    readings and relation at [bool], and the universes, each field one
    of C4's own definitions or lemmas. It then gives those files at these instances
    under its own names, each field reduced to C4's own definition
    ([nbe_def], [nbe_at]), so that what those state reads in C4's
    terms, as rewriting, congruence and inversion need. A part of C4's
    Norm.

    Source: Written here, for part (p6), item 2 of
    docs/plans/cubical-reuse.md.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Semantics Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeSemComPrem.
From Loquat.CartesianUniverses Require Import Typing NbeNeIf NbeBeta NbePerUnfold.
From Loquat.LibCubical Require Import NbeModel.
From Loquat.CartesianUniverses Require Import NbeRelations NbeRegular NbeShiftLaws NbeExtReadings
  NbePerSym NbeReflectBool NbeComRead NbeComBool NbeCperStat.
From Loquat.CartesianUniverses Require NbeUnglueCross.
From Loquat.CartesianUniverses Require NbeCofReadings NbeCofLevels.
From Loquat.CartesianUniverses Require ComU NbeGlueReadings NbeSplit NbeSemEl EvalSimilar.
From Loquat.CartesianUniverses Require NbeSemDsubst NbeSubst.
From Loquat.LibCubical Require NbeKan NbeKanBool NbeKanU NbeKanExt NbeKanMove.


(** A Glue type on its cofibration is equal to what its [T] is. *)
Lemma cteq_glue_l_inv_at l c T f B rho delta Y rho' delta' :
  Loquat.CartesianInterval.Decision.decide nil (Loquat.CartesianInterval.Syntax.csubst delta c) = true ->
  Loquat.CartesianUniverses.NbeCtx.cteq l (Loquat.CartesianUniverses.Syntax.TGlue c T f B) rho delta Y rho' delta' -> Loquat.CartesianUniverses.NbeCtx.cteq l T rho delta Y rho' delta'.
Proof.
  intros Hc (R & D); exists R; exact (Loquat.CartesianUniverses.NbePerUnfold.teq_glue_l_inv _ _ _ _ _ _ _ _ _ _ _ _ Hc D).
Qed.

(** The relation at a universe does not depend on the closure. *)
Lemma cper_univ_move j rho1 d1 rho2 d2 c c' :
  Loquat.CartesianUniverses.NbeCtx.cper (Loquat.CartesianUniverses.Syntax.TU j) rho1 d1 c c' -> Loquat.CartesianUniverses.NbeCtx.cper (Loquat.CartesianUniverses.Syntax.TU j) rho2 d2 c c'.
Proof.
  intros H; apply Loquat.CartesianUniverses.NbeSemEl.cper_univ_iff, (Loquat.CartesianUniverses.NbeSemEl.cper_univ_iff j rho1 d1), H.
Qed.

(** A term with a dimension substituted for its first, on the right of
    the relation, read at the stage extended by that dimension. *)
Lemma cper_r_tm_dsubst1_at X rho0 d0 c t rho delta r' :
  Loquat.CartesianUniverses.NbeKanClause.cereg rho0 -> Loquat.CartesianUniverses.NbeKanClause.cereg rho ->
  Loquat.CartesianUniverses.NbeCtx.cper X rho0 d0 c
    (Loquat.CartesianUniverses.Computations.ceval t rho (Loquat.CartesianInterval.Syntax.dscons (Loquat.CartesianInterval.Syntax.dsubst delta r') delta)) ->
  Loquat.CartesianUniverses.NbeCtx.cper X rho0 d0 c (Loquat.CartesianUniverses.Computations.ceval (Loquat.CartesianUniverses.Syntax.tm_dsubst1 r' t) rho delta).
Proof.
  intros G0 G H; unfold Loquat.CartesianUniverses.Syntax.tm_dsubst1.
  refine (Loquat.CartesianUniverses.NbeSubstWk.cper_r_sim _ _ _ _ _ _ G0 (Loquat.CartesianUniverses.NbeRegular.creg_eval _ _ _ G)
            (fun m => Loquat.CartesianUniverses.EvalSimilar.eval_dsubst_sim m t _ _ _) _).
  refine (Loquat.CartesianUniverses.NbeSubstWk.cper_r_eq _ _ _ _ _ _ G0 (Loquat.CartesianUniverses.NbeRegular.creg_eval _ _ _ G)
            (Loquat.CartesianUniverses.NbeRegular.comp_eq_eval _ _ _ _ _ (Loquat.CartesianUniverses.NbeRegular.ceenv_refl _) _) H).
  apply Loquat.CartesianInterval.Stages.seq_dsubst1.
Qed.

(** Computations related at a closure, moved to a cofinally equivalent
    environment and to cofinally equivalent computations. *)
Lemma cper_cof A rho rho1 delta c c' d d' :
  Loquat.CartesianUniverses.NbeKanClause.cereg rho -> Loquat.CartesianUniverses.NbeKanClause.cereg rho1 -> Loquat.CartesianUniverses.NbeKanClause.cenv_cof rho rho1 ->
  Loquat.CartesianUniverses.NbeKanClause.creg d -> Loquat.CartesianUniverses.NbeKanClause.creg d' -> Loquat.CartesianUniverses.NbeKanClause.ccof c d -> Loquat.CartesianUniverses.NbeKanClause.ccof c' d' ->
  Loquat.CartesianUniverses.NbeCtx.cper A rho delta c c' -> Loquat.CartesianUniverses.NbeCtx.cper A rho1 delta d d'.
Proof.
  intros G G1 E Rd Rd' Hc Hc' (l & R & D & H).
  destruct (Loquat.CartesianUniverses.NbeCofLevels.teq_cof_lvl _ _ _ _ _ _ _ _ D G G) as (M & X).
  exists l, R; split; [exact (M _ _ G1 G1 E E) | exact (X _ _ _ _ H Hc Hc' Rd Rd')].
Qed.

(** Equal type closures, moved to cofinally equivalent environments. *)
Lemma cteq_cof l A rho delta A' rho' delta' rho1 rho1' :
  Loquat.CartesianUniverses.NbeKanClause.cereg rho -> Loquat.CartesianUniverses.NbeKanClause.cereg rho' ->
  Loquat.CartesianUniverses.NbeKanClause.cereg rho1 -> Loquat.CartesianUniverses.NbeKanClause.cereg rho1' ->
  Loquat.CartesianUniverses.NbeKanClause.cenv_cof rho rho1 -> Loquat.CartesianUniverses.NbeKanClause.cenv_cof rho' rho1' ->
  Loquat.CartesianUniverses.NbeCtx.cteq l A rho delta A' rho' delta' -> Loquat.CartesianUniverses.NbeCtx.cteq l A rho1 delta A' rho1' delta'.
Proof.
  intros G G' G1 G1' E E' (R & D); exists R.
  exact (proj1 (Loquat.CartesianUniverses.NbeCofLevels.teq_cof_lvl _ _ _ _ _ _ _ _ D G G') _ _ G1 G1' E E').
Qed.

#[export] Instance c4_interval : NbeInterval Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval.Syntax.cof := {
  dsubst := Loquat.CartesianInterval.Syntax.dsubst; dcomp := Loquat.CartesianInterval.Stages.dcomp; dscons := Loquat.CartesianInterval.Syntax.dscons;
  dshift := Loquat.CartesianInterval.Syntax.dshift; dup := Loquat.CartesianInterval.Syntax.dup;
  sat := Loquat.CartesianInterval.Semantics.sat; csubst := Loquat.CartesianInterval.Syntax.csubst; call := Loquat.CartesianInterval.Syntax.call;
  decide0 := Loquat.CartesianInterval.Decision.decide nil;
  decide0_dcomp := Loquat.CartesianInterval.StageDecisions.decide_dcomp;
  decide0_call_at := Loquat.CartesianInterval.StageDecisions.decide_call_at;
  decide0_call_point := Loquat.CartesianInterval.StageDecisions.decide_call_point;
  decide0_sat := fun _ _ H => Loquat.CartesianInterval.Decision.decide_complete _ _ (Loquat.CartesianInterval.InstanceLaws.sat_entails_nil _ _ H);
  ceq := Loquat.CartesianInterval.Syntax.ceq; cor := Loquat.CartesianInterval.Syntax.cor;
  sat_ceq := fun _ _ _ => iff_refl _; sat_cor := fun _ _ _ => iff_refl _ }.

#[export] Instance c4_base : NbeBase Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval.Syntax.cof Loquat.CartesianUniverses.Syntax.ty Loquat.CartesianUniverses.Syntax.tm Loquat.CartesianUniverses.Domain.rd := {
  com := Loquat.CartesianUniverses.Syntax.com; ty_dsubst := Loquat.CartesianUniverses.Syntax.ty_dsubst; eval := Loquat.CartesianUniverses.Evaluation.eval; rle := Loquat.CartesianUniverses.FuelOrder.rle; env_le := Loquat.CartesianUniverses.FuelOrder.env_le;
  cat := Loquat.CartesianUniverses.Computations.cat; ceval := Loquat.CartesianUniverses.Computations.ceval; ceval_at := fun _ _ _ _ => eq_refl;
  comp_shift := Loquat.CartesianUniverses.Computations.comp_shift; cenv_shift := Loquat.CartesianUniverses.Computations.cenv_shift;
  ctube := Loquat.CartesianUniverses.NbeKanClause.ctube; ccof := Loquat.CartesianUniverses.NbeKanClause.ccof; creg := Loquat.CartesianUniverses.NbeKanClause.creg;
  cereg := Loquat.CartesianUniverses.NbeKanClause.cereg; cper := Loquat.CartesianUniverses.NbeCtx.cper; cteq := Loquat.CartesianUniverses.NbeCtx.cteq;
  ccof_intro := fun _ _ H1 H2 => Logic.conj H1 H2;
  rle_eval_0 := fun _ _ _ _ _ => I;
  eval_le := Loquat.CartesianUniverses.Fuel.eval_le; env_le_refl := Loquat.CartesianUniverses.FuelOrder.env_le_refl;
  cat_le := Loquat.CartesianUniverses.NbeRegular.cat_le; creg_eval := Loquat.CartesianUniverses.NbeRegular.creg_eval;
  creg_shift := Loquat.CartesianUniverses.NbeRegular.creg_shift;
  cereg_shift := Loquat.CartesianUniverses.NbeRegular.cereg_shift; ccof_sym := Loquat.CartesianUniverses.NbeCofReadings.ccof_sym;
  ccof_refl := Loquat.CartesianUniverses.NbeCofReadings.ccof_refl; ccof_trans := Loquat.CartesianUniverses.NbeCofReadings.ccof_trans;
  cper_l_ccof := Loquat.CartesianUniverses.NbeSubstWk.cper_l_ccof;
  cper_r_ccof := Loquat.CartesianUniverses.NbeSubstWk.cper_r_ccof;
  cper_sym := Loquat.CartesianUniverses.NbeCtx.cper_sym; cper_trans := Loquat.CartesianUniverses.NbeCtx.cper_trans;
  cper_shift := Loquat.CartesianUniverses.NbeCperStat.cper_shift; cteq_sym := Loquat.CartesianUniverses.NbeCtx.cteq_sym;
  cenv_cof := Loquat.CartesianUniverses.NbeKanClause.cenv_cof; ccof_shift := Loquat.CartesianUniverses.NbeCofReadings.ccof_shift;
  cenv_cof_sym := Loquat.CartesianUniverses.NbeCofReadings.cenv_cof_sym; cenv_cof_shift := Loquat.CartesianUniverses.NbeCofReadings.cenv_cof_shift;
  ccof_eval := Loquat.CartesianUniverses.NbeCofReadings.ccof_eval; cper_cof := cper_cof; cteq_cof := cteq_cof }.

#[export] Instance c4_pi : NbePi Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval.Syntax.cof Loquat.CartesianUniverses.Syntax.ty Loquat.CartesianUniverses.Syntax.tm Loquat.CartesianUniverses.Domain.rd := {
  TPi := Loquat.CartesianUniverses.Syntax.TPi; com_pi := Loquat.CartesianUniverses.KanEquations.com_pi;
  eval_com_pi := fun _ _ _ _ _ _ _ _ _ _ _ => eq_refl }.

#[export] Instance c4_sigma : NbeSigma Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval.Syntax.cof Loquat.CartesianUniverses.Syntax.ty Loquat.CartesianUniverses.Syntax.tm Loquat.CartesianUniverses.Domain.rd := {
  TSigma := Loquat.CartesianUniverses.Syntax.TSigma; com_sigma := Loquat.CartesianUniverses.KanEquations.com_sigma;
  eval_com_sigma := fun _ _ _ _ _ _ _ _ _ _ _ => eq_refl }.

#[export] Instance c4_path : NbePath Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval.Syntax.cof Loquat.CartesianUniverses.Syntax.ty Loquat.CartesianUniverses.Syntax.tm Loquat.CartesianUniverses.Domain.rd := {
  TPath := Loquat.CartesianUniverses.Syntax.TPath; com_path := Loquat.CartesianUniverses.KanEquations.com_path;
  eval_com_path := fun _ _ _ _ _ _ _ _ _ _ _ _ => eq_refl }.

#[export] Instance c4_glue : NbeGlue Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval.Syntax.cof Loquat.CartesianUniverses.Syntax.ty Loquat.CartesianUniverses.Syntax.tm Loquat.CartesianUniverses.Domain.rd := {
  TGlue := Loquat.CartesianUniverses.Syntax.TGlue; com_glue := Loquat.CartesianUniverses.ComGlue.com_glue;
  eval_com_glue := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => eq_refl;
  cteq_glue_l_inv := cteq_glue_l_inv_at;
  cper_glue_on := Loquat.CartesianUniverses.NbeUnglueCross.cper_glue_on }.

#[export] Instance c4_bool : NbeBool Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval.Syntax.cof Loquat.CartesianUniverses.Syntax.ty Loquat.CartesianUniverses.Syntax.tm Loquat.CartesianUniverses.Domain.rd := {
  dvar := Loquat.CartesianInterval.Syntax.dvar; dcomp_id_l := Loquat.CartesianInterval.Stages.dcomp_id_l;
  dsubst_dvar := Loquat.CartesianInterval.SyntaxLaws.dsubst_id;
  dsubst_dcomp := Loquat.CartesianInterval.Stages.dsubst_dcomp;
  dcomp_dscons := ltac:(intros ? ? ? [| n]; reflexivity);
  dscons_seq := ltac:(intros ? ? ? H [| n]; [reflexivity | apply H]);
  sat_mono := Loquat.CartesianInterval.Semantics.sat_mono; sat_csubst := Loquat.CartesianInterval.Semantics.sat_csubst;
  dsubst_seq := Loquat.CartesianInterval.Stages.dsubst_seq;
  dcomp_seq := Loquat.CartesianInterval.Stages.dcomp_seq; dcomp_assoc := Loquat.CartesianInterval.Stages.dcomp_assoc;
  sat_ext := Loquat.CartesianInterval.Semantics.sat_ext;
  stage_cases := Loquat.CartesianInterval.StageCases.stage_cases;
  comp_eq := Loquat.CartesianUniverses.NbeKanClause.comp_eq; comp_eq_refl := Loquat.CartesianUniverses.NbeRegular.comp_eq_refl;
  comp_eq_sym := Loquat.CartesianUniverses.NbeRegular.comp_eq_sym; comp_eq_trans := Loquat.CartesianUniverses.NbeRegular.comp_eq_trans;
  comp_eq_eval := Loquat.CartesianUniverses.NbeRegular.comp_eq_eval; comp_eq_shift_eval := Loquat.CartesianUniverses.NbeShiftLaws.comp_eq_shift_eval;
  comp_eq_shift_dvar := Loquat.CartesianUniverses.NbeRegular.comp_eq_shift_dvar; ccof_comp_eq := Loquat.CartesianUniverses.NbeCofReadings.ccof_comp_eq;
  ceenv_shift_dvar := Loquat.CartesianUniverses.NbeRegular.ceenv_shift_dvar; ctube_eval := fun _ _ _ _ _ => eq_refl;
  comp_eq_shift := Loquat.CartesianUniverses.NbeRegular.comp_eq_shift; ceenv_shift := Loquat.CartesianUniverses.NbeRegular.ceenv_shift;
  ceenv_shift_comp := Loquat.CartesianUniverses.NbeRegular.ceenv_shift_comp;
  cper_eenv := Loquat.CartesianUniverses.NbeSemDsubst.cper_eenv; cper_ext := Loquat.CartesianUniverses.NbeSubst.cper_ext;
  cteq_eenv := Loquat.CartesianUniverses.NbeSemDsubst.cteq_eenv;
  cnf := Loquat.CartesianUniverses.NbeRelations.cnf; rnfs := Loquat.CartesianUniverses.NbeRelations.rnfs; cnf_unique := Loquat.CartesianUniverses.NbeRelations.cnf_unique;
  cnf_ext := Loquat.CartesianUniverses.NbeExtReadings.cnf_ext; cnf_seq := Loquat.CartesianUniverses.NbeShiftLaws.cnf_seq;
  cnf_shift := fun _ _ _ _ => eq_refl; cnf_unshift := Loquat.CartesianUniverses.NbeReflectBool.cnf_unshift;
  TBool := Loquat.CartesianUniverses.Syntax.TBool; bool_rel := Loquat.CartesianUniverses.NbeRelations.bool_rel;
  bool_rel_per := Loquat.CartesianUniverses.NbePerSym.bool_rel_per;
  bool_rel_read := fun _ _ B => proj2 (proj2 (proj2 (proj2 B)));
  bool_rel_ext := Loquat.CartesianUniverses.NbeExtReadings.bool_rel_ext; bool_rel_shift := Loquat.CartesianUniverses.NbeShiftLaws.bool_rel_shift;
  bool_rel_move := Loquat.CartesianUniverses.NbeSemComPrem.bool_rel_move; cper_bool_iff := Loquat.CartesianUniverses.NbeCperStat.cper_bool_iff;
  com_bool_cof := Loquat.CartesianUniverses.NbeSemComPrem.com_bool_cof; com_rnfs := Loquat.CartesianUniverses.NbeComRead.com_rnfs;
  com_read_refl := Loquat.CartesianUniverses.NbeComRead.com_read_refl; com_read_tube := Loquat.CartesianUniverses.NbeComRead.com_read_tube;
  cper_com_bool := Loquat.CartesianUniverses.NbeComBool.cper_com_bool }.

#[export] Instance c4_u : NbeU Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval.Syntax.cof Loquat.CartesianUniverses.Syntax.ty Loquat.CartesianUniverses.Syntax.tm Loquat.CartesianUniverses.Domain.rd := {
  TU := Loquat.CartesianUniverses.Syntax.TU; tsplit := Loquat.CartesianUniverses.Syntax.tsplit; tm_dsubst1 := Loquat.CartesianUniverses.Syntax.tm_dsubst1;
  com_u := Loquat.CartesianUniverses.ComU.com_u; eval_com_u := fun _ _ _ _ _ _ _ _ _ _ => eq_refl;
  ccof_com_u_on := fun _ _ _ _ _ rho delta sigma G E => Loquat.CartesianUniverses.NbeGlueReadings.ccof_cglue_on _ _ _ _ rho delta G sigma E;
  cper_univ_move := cper_univ_move;
  ccof_split_l := fun a t b u rho delta G H => Loquat.CartesianUniverses.NbeSplit.ccof_split_l a t b u rho delta G (Loquat.CartesianInterval.InstanceLaws.sat_entails_nil _ _ H);
  cper_split := fun A rho delta a t b u rho0 d G G0 P H1 H2 =>
    Loquat.CartesianUniverses.NbeSplit.cper_split A rho delta a t b u rho0 d G G0 P
      (fun sigma Hs => H1 sigma (Loquat.CartesianInterval.StageDecisions.entails_nil_sat _ _ Hs))
      (fun sigma Hs => H2 sigma (fun Hs' => Hs (Loquat.CartesianInterval.InstanceLaws.sat_entails_nil _ _ Hs')));
  cper_r_tm_dsubst1 := cper_r_tm_dsubst1_at }.

(** * The library's statements at these instances *)

(** A term's type, or a definition's body, with the classes' fields
    at the instances above reduced. *)
Ltac nbe_at t :=
  let T := type of t in
  let T' := eval cbn [NbeModel.dsubst NbeModel.dcomp NbeModel.dscons NbeModel.sat NbeModel.csubst
    NbeModel.call NbeModel.decide0 NbeModel.com NbeModel.eval NbeModel.rle NbeModel.env_le
    NbeModel.cat NbeModel.ceval NbeModel.comp_shift NbeModel.cenv_shift NbeModel.ctube
    NbeModel.ccof NbeModel.creg NbeModel.cereg NbeModel.cenv_cof NbeModel.cper NbeModel.cteq NbeModel.TPi
    NbeModel.com_pi NbeModel.TSigma NbeModel.com_sigma NbeModel.TPath NbeModel.com_path
    NbeModel.TGlue NbeModel.com_glue NbeModel.dvar NbeModel.comp_eq NbeModel.cnf
    NbeModel.rnfs NbeModel.TBool NbeModel.bool_rel NbeModel.ceq NbeModel.cor NbeModel.TU
    NbeModel.tsplit NbeModel.tm_dsubst1 NbeModel.com_u
    NbeModel.dshift NbeModel.dup NbeModel.ty_dsubst c4_interval c4_base c4_pi
    c4_sigma c4_path c4_glue c4_bool c4_u] in T in
  exact (t : T').

Ltac nbe_def t :=
  let u := eval unfold NbeKan.ckan, NbeKan.ckan_at, NbeKan.ckan_prem in t in
  let u' := eval cbn [NbeModel.dsubst NbeModel.dcomp NbeModel.dscons NbeModel.sat NbeModel.csubst
    NbeModel.call NbeModel.decide0 NbeModel.com NbeModel.eval NbeModel.rle NbeModel.env_le
    NbeModel.cat NbeModel.ceval NbeModel.comp_shift NbeModel.cenv_shift NbeModel.ctube
    NbeModel.ccof NbeModel.creg NbeModel.cereg NbeModel.cenv_cof NbeModel.cper NbeModel.cteq NbeModel.TPi
    NbeModel.com_pi NbeModel.TSigma NbeModel.com_sigma NbeModel.TPath NbeModel.com_path
    NbeModel.TGlue NbeModel.com_glue NbeModel.dvar NbeModel.comp_eq NbeModel.cnf
    NbeModel.rnfs NbeModel.TBool NbeModel.bool_rel NbeModel.ceq NbeModel.cor NbeModel.TU
    NbeModel.tsplit NbeModel.tm_dsubst1 NbeModel.com_u
    NbeModel.dshift NbeModel.dup NbeModel.ty_dsubst c4_interval c4_base c4_pi
    c4_sigma c4_path c4_glue c4_bool c4_u] in u in
  exact u'.

Definition ckan_at :=
  ltac:(nbe_def (@NbeKan.ckan_at _ _ _ _ _ c4_interval c4_base)).
Definition ckan_prem :=
  ltac:(nbe_def (@NbeKan.ckan_prem _ _ _ _ _ c4_interval c4_base)).
Definition ckan := ltac:(nbe_def (@NbeKan.ckan _ _ _ _ _ c4_interval c4_base)).

Definition ccof_unfold := ltac:(nbe_at (@NbeKan.ccof_unfold _ _ _ _ _ c4_interval c4_base)).
Definition ccof_com_pi := ltac:(nbe_at (@NbeKan.ccof_com_pi _ _ _ _ _ c4_interval c4_base c4_pi)).
Definition ccof_com_sigma :=
  ltac:(nbe_at (@NbeKan.ccof_com_sigma _ _ _ _ _ c4_interval c4_base c4_sigma)).
Definition ccof_com_path :=
  ltac:(nbe_at (@NbeKan.ccof_com_path _ _ _ _ _ c4_interval c4_base c4_path)).
Definition ccof_com_glue_on :=
  ltac:(nbe_at (@NbeKan.ccof_com_glue_on _ _ _ _ _ c4_interval c4_base c4_glue)).
Definition cteq_glue_on_r :=
  ltac:(nbe_at (@NbeKan.cteq_glue_on_r _ _ _ _ _ c4_interval c4_base c4_glue)).
Definition ckan_at_glue_r :=
  ltac:(nbe_at (@NbeKan.ckan_at_glue_r _ _ _ _ _ c4_interval c4_base c4_glue)).
Definition ckan_at_glue_on_l :=
  ltac:(nbe_at (@NbeKan.ckan_at_glue_on_l _ _ _ _ _ c4_interval c4_base c4_glue)).

(** * LibCubical's NbeKanBool.v at this rung *)

Definition bool_rel_cnf :=
  ltac:(nbe_at (@NbeKanBool.bool_rel_cnf _ _ _ _ _ c4_interval c4_base c4_bool)).
Definition cnf_tube :=
  ltac:(nbe_at (@NbeKanBool.cnf_tube _ _ _ _ _ c4_interval c4_base c4_bool)).
Definition bool_rel_com_refl :=
  ltac:(nbe_at (@NbeKanBool.bool_rel_com_refl _ _ _ _ _ c4_interval c4_base c4_bool)).
Definition bool_rel_com_tube :=
  ltac:(nbe_at (@NbeKanBool.bool_rel_com_tube _ _ _ _ _ c4_interval c4_base c4_bool)).
Definition ckan_at_bool :=
  ltac:(nbe_at (@NbeKanBool.ckan_at_bool _ _ _ _ _ c4_interval c4_base c4_bool)).

(** * LibCubical's NbeKanU.v at this rung *)

Definition ccof_com_u_part :=
  ltac:(nbe_at (@NbeKanU.ccof_com_u_part _ _ _ _ _ c4_interval c4_base c4_bool c4_u)).
Definition cper_univ_dsubst1 :=
  ltac:(nbe_at (@NbeKanU.cper_univ_dsubst1 _ _ _ _ _ c4_interval c4_base c4_bool c4_u)).
Definition cper_com_u_tube :=
  ltac:(nbe_at (@NbeKanU.cper_com_u_tube _ _ _ _ _ c4_interval c4_base c4_bool c4_u)).
Definition cper_com_u_refl :=
  ltac:(nbe_at (@NbeKanU.cper_com_u_refl _ _ _ _ _ c4_interval c4_base c4_bool c4_u)).

(** * LibCubical's NbeKanExt.v at this rung *)

Definition ckan_at_ext :=
  ltac:(nbe_at (@NbeKanExt.ckan_at_ext _ _ _ _ _ c4_interval c4_base c4_bool)).
Definition ckan_at_dvar :=
  ltac:(nbe_at (@NbeKanExt.ckan_at_dvar _ _ _ _ _ c4_interval c4_base c4_bool)).
Definition ckan_call_later :=
  ltac:(nbe_at (@NbeKanExt.ckan_call_later _ _ _ _ _ c4_interval c4_base c4_bool)).
Definition ckan_fill_later :=
  ltac:(nbe_at (@NbeKanExt.ckan_fill_later _ _ _ _ _ c4_interval c4_base c4_bool)).

(** * LibCubical's NbeKanMove.v at this rung *)

Definition ckan_at_move :=
  ltac:(nbe_at (@NbeKanMove.ckan_at_move _ _ _ _ _ c4_interval c4_base c4_bool)).
Definition ckan_at_cof :=
  ltac:(nbe_at (@NbeKanMove.ckan_at_cof _ _ _ _ _ c4_interval c4_base c4_bool)).
