(** C4's instances of the classes of LibCubical's NbeModel.v, the
    interface of the completeness model that LibCubical's NbeKan.v and
    NbeKanBool.v read: the interval at the stages, the model's base,
    the formers Π, Σ, paths and Glue, and the readings and relation at
    [bool], each field one of C4's own definitions or lemmas. It then
    gives LibCubical's NbeKan.v and NbeKanBool.v at these instances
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
From Loquat.LibCubical Require NbeKan NbeKanBool.


(** A Glue type on its cofibration is equal to what its [T] is. *)
Lemma cteq_glue_l_inv_at l c T f B rho delta Y rho' delta' :
  Loquat.CartesianInterval.Decision.decide nil (Loquat.CartesianInterval.Syntax.csubst delta c) = true ->
  Loquat.CartesianUniverses.NbeCtx.cteq l (Loquat.CartesianUniverses.Syntax.TGlue c T f B) rho delta Y rho' delta' -> Loquat.CartesianUniverses.NbeCtx.cteq l T rho delta Y rho' delta'.
Proof.
  intros Hc (R & D); exists R; exact (Loquat.CartesianUniverses.NbePerUnfold.teq_glue_l_inv _ _ _ _ _ _ _ _ _ _ _ _ Hc D).
Qed.

#[export] Instance c4_interval : NbeInterval Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval.Syntax.cof := {
  dsubst := Loquat.CartesianInterval.Syntax.dsubst; dcomp := Loquat.CartesianInterval.Stages.dcomp; dscons := Loquat.CartesianInterval.Syntax.dscons;
  sat := Loquat.CartesianInterval.Semantics.sat; csubst := Loquat.CartesianInterval.Syntax.csubst; call := Loquat.CartesianInterval.Syntax.call;
  decide0 := Loquat.CartesianInterval.Decision.decide nil;
  decide0_dcomp := Loquat.CartesianInterval.StageDecisions.decide_dcomp;
  decide0_call_at := Loquat.CartesianInterval.StageDecisions.decide_call_at;
  decide0_call_point := Loquat.CartesianInterval.StageDecisions.decide_call_point }.

#[export] Instance c4_base : NbeBase Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval.Syntax.cof Loquat.CartesianUniverses.Syntax.ty Loquat.CartesianUniverses.Syntax.tm Loquat.CartesianUniverses.Domain.rd := {
  com := Loquat.CartesianUniverses.Syntax.com; eval := Loquat.CartesianUniverses.Evaluation.eval; rle := Loquat.CartesianUniverses.FuelOrder.rle; env_le := Loquat.CartesianUniverses.FuelOrder.env_le;
  cat := Loquat.CartesianUniverses.Computations.cat; ceval := Loquat.CartesianUniverses.Computations.ceval; ceval_at := fun _ _ _ _ => eq_refl;
  comp_shift := Loquat.CartesianUniverses.Computations.comp_shift; cenv_shift := Loquat.CartesianUniverses.Computations.cenv_shift;
  ctube := Loquat.CartesianUniverses.NbeKanClause.ctube; ccof := Loquat.CartesianUniverses.NbeKanClause.ccof; creg := Loquat.CartesianUniverses.NbeKanClause.creg;
  cereg := Loquat.CartesianUniverses.NbeKanClause.cereg; cper := Loquat.CartesianUniverses.NbeCtx.cper; cteq := Loquat.CartesianUniverses.NbeCtx.cteq;
  ccof_intro := fun _ _ H1 H2 => Logic.conj H1 H2;
  rle_eval_0 := fun _ _ _ _ _ => I;
  eval_le := Loquat.CartesianUniverses.Fuel.eval_le; env_le_refl := Loquat.CartesianUniverses.FuelOrder.env_le_refl;
  cat_le := Loquat.CartesianUniverses.NbeRegular.cat_le; creg_eval := Loquat.CartesianUniverses.NbeRegular.creg_eval;
  cereg_shift := Loquat.CartesianUniverses.NbeRegular.cereg_shift; ccof_sym := Loquat.CartesianUniverses.NbeCofReadings.ccof_sym;
  cper_l_ccof := Loquat.CartesianUniverses.NbeSubstWk.cper_l_ccof;
  cper_r_ccof := Loquat.CartesianUniverses.NbeSubstWk.cper_r_ccof; cteq_sym := Loquat.CartesianUniverses.NbeCtx.cteq_sym }.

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
  dsubst_dcomp := Loquat.CartesianInterval.Stages.dsubst_dcomp;
  dcomp_dscons := ltac:(intros ? ? ? [| n]; reflexivity);
  dscons_seq := ltac:(intros ? ? ? H [| n]; [reflexivity | apply H]);
  sat_mono := Loquat.CartesianInterval.Semantics.sat_mono; sat_csubst := Loquat.CartesianInterval.Semantics.sat_csubst;
  stage_cases := Loquat.CartesianInterval.StageCases.stage_cases;
  comp_eq := Loquat.CartesianUniverses.NbeKanClause.comp_eq; comp_eq_refl := Loquat.CartesianUniverses.NbeRegular.comp_eq_refl;
  comp_eq_sym := Loquat.CartesianUniverses.NbeRegular.comp_eq_sym; comp_eq_trans := Loquat.CartesianUniverses.NbeRegular.comp_eq_trans;
  comp_eq_eval := Loquat.CartesianUniverses.NbeRegular.comp_eq_eval; comp_eq_shift_eval := Loquat.CartesianUniverses.NbeShiftLaws.comp_eq_shift_eval;
  ceenv_shift_dvar := Loquat.CartesianUniverses.NbeRegular.ceenv_shift_dvar; ctube_eval := fun _ _ _ _ _ => eq_refl;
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

(** * The library's statements at these instances *)

(** A term's type, or a definition's body, with the classes' fields
    at the instances above reduced. *)
Ltac nbe_at t :=
  let T := type of t in
  let T' := eval cbn [NbeModel.dsubst NbeModel.dcomp NbeModel.dscons NbeModel.sat NbeModel.csubst
    NbeModel.call NbeModel.decide0 NbeModel.com NbeModel.eval NbeModel.rle NbeModel.env_le
    NbeModel.cat NbeModel.ceval NbeModel.comp_shift NbeModel.cenv_shift NbeModel.ctube
    NbeModel.ccof NbeModel.creg NbeModel.cereg NbeModel.cper NbeModel.cteq NbeModel.TPi
    NbeModel.com_pi NbeModel.TSigma NbeModel.com_sigma NbeModel.TPath NbeModel.com_path
    NbeModel.TGlue NbeModel.com_glue NbeModel.dvar NbeModel.comp_eq NbeModel.cnf
    NbeModel.rnfs NbeModel.TBool NbeModel.bool_rel c4_interval c4_base c4_pi c4_sigma
    c4_path c4_glue c4_bool] in T in
  exact (t : T').

Ltac nbe_def t :=
  let u := eval unfold NbeKan.ckan, NbeKan.ckan_at, NbeKan.ckan_prem in t in
  let u' := eval cbn [NbeModel.dsubst NbeModel.dcomp NbeModel.dscons NbeModel.sat NbeModel.csubst
    NbeModel.call NbeModel.decide0 NbeModel.com NbeModel.eval NbeModel.rle NbeModel.env_le
    NbeModel.cat NbeModel.ceval NbeModel.comp_shift NbeModel.cenv_shift NbeModel.ctube
    NbeModel.ccof NbeModel.creg NbeModel.cereg NbeModel.cper NbeModel.cteq NbeModel.TPi
    NbeModel.com_pi NbeModel.TSigma NbeModel.com_sigma NbeModel.TPath NbeModel.com_path
    NbeModel.TGlue NbeModel.com_glue NbeModel.dvar NbeModel.comp_eq NbeModel.cnf
    NbeModel.rnfs NbeModel.TBool NbeModel.bool_rel c4_interval c4_base c4_pi c4_sigma
    c4_path c4_glue c4_bool] in u in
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
