(** C5's instances of the classes of LibCubical's NbeModel.v, the
    interface of the completeness model that LibCubical's NbeKan.v,
    NbeKanBool.v, NbeKanU.v, NbeKanExt.v and NbeKanMove.v read: the
    interval at the stages, the model's base, the formers Π, Σ, paths
    and Glue, the
    readings and relation at [bool], and the universes, each field one
    of C5's own definitions or lemmas. It then gives those files at these instances
    under its own names, each field reduced to C5's own definition
    ([nbe_def], [nbe_at]), so that what those state reads in C5's
    terms, as rewriting, congruence and inversion need. A part of C5's
    Norm.

    Source: Written here, for part (p6), item 2 of
    docs/plans/cubical-reuse.md.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeShiftSumId NbeStageCases.
From Loquat.CartesianTarget Require Export NbeSemComPrem.
From Loquat.CartesianTarget Require Import Typing.
From Loquat.LibCubical Require Import NbeModel.
From Loquat.CartesianTarget Require Import NbeRelations NbeRegular NbeShiftLaws NbeExtReadings
  NbePerSym NbeReflectBool NbeComRead NbeComBool NbeCperStat.
From Loquat.CartesianTarget Require NbeUnglueCross.
From Loquat.CartesianTarget Require NbeCofReadings NbeCofLevels.
From Loquat.CartesianTarget Require NbeSat ComU NbeGlueReadings NbeSplit NbeSemEl EvalSimilar.
From Loquat.CartesianTarget Require NbeSemDsubst NbeSubst.
From Loquat.LibCubical Require NbeKan NbeKanBool NbeKanU NbeKanExt NbeKanMove.


(** A Glue type on its cofibration is equal to what its [T] is. *)
Lemma cteq_glue_l_inv_at l c T f B rho delta Y rho' delta' :
  Loquat.CartesianInterval_Conj.Decision.decide nil (Loquat.CartesianInterval_Conj.Syntax.csubst delta c) = true ->
  Loquat.CartesianTarget.NbeCtx.cteq l (Loquat.CartesianTarget.Syntax.TGlue c T f B) rho delta Y rho' delta' -> Loquat.CartesianTarget.NbeCtx.cteq l T rho delta Y rho' delta'.
Proof.
  intros Hc (R & D); exists R; exact (Loquat.CartesianTarget.NbePerUnfold.teq_glue_l_inv _ _ _ _ _ _ _ _ _ _ _ _ Hc D).
Qed.

(** The relation at a universe does not depend on the closure. *)
Lemma cper_univ_move j rho1 d1 rho2 d2 c c' :
  Loquat.CartesianTarget.NbeCtx.cper (Loquat.CartesianTarget.Syntax.TU j) rho1 d1 c c' -> Loquat.CartesianTarget.NbeCtx.cper (Loquat.CartesianTarget.Syntax.TU j) rho2 d2 c c'.
Proof.
  intros H; apply Loquat.CartesianTarget.NbeSemEl.cper_univ_iff, (Loquat.CartesianTarget.NbeSemEl.cper_univ_iff j rho1 d1), H.
Qed.

(** A term with a dimension substituted for its first, on the right of
    the relation, read at the stage extended by that dimension. *)
Lemma cper_r_tm_dsubst1_at X rho0 d0 c t rho delta r' :
  Loquat.CartesianTarget.NbeKanClause.cereg rho0 -> Loquat.CartesianTarget.NbeKanClause.cereg rho ->
  Loquat.CartesianTarget.NbeCtx.cper X rho0 d0 c
    (Loquat.CartesianTarget.Computations.ceval t rho (Loquat.CartesianInterval.Syntax.dscons (Loquat.CartesianInterval.Syntax.dsubst delta r') delta)) ->
  Loquat.CartesianTarget.NbeCtx.cper X rho0 d0 c (Loquat.CartesianTarget.Computations.ceval (Loquat.CartesianTarget.Syntax.tm_dsubst1 r' t) rho delta).
Proof.
  intros G0 G H; unfold Loquat.CartesianTarget.Syntax.tm_dsubst1.
  refine (Loquat.CartesianTarget.NbeSubstWk.cper_r_sim _ _ _ _ _ _ G0 (Loquat.CartesianTarget.NbeRegular.creg_eval _ _ _ G)
            (fun m => Loquat.CartesianTarget.EvalSimilar.eval_dsubst_sim m t _ _ _) _).
  refine (Loquat.CartesianTarget.NbeSubstWk.cper_r_eq _ _ _ _ _ _ G0 (Loquat.CartesianTarget.NbeRegular.creg_eval _ _ _ G)
            (Loquat.CartesianTarget.NbeRegular.comp_eq_eval _ _ _ _ _ (Loquat.CartesianTarget.NbeRegular.ceenv_refl _) _) H).
  apply Loquat.CartesianInterval.Stages.seq_dsubst1.
Qed.

(** Computations related at a closure, moved to a cofinally equivalent
    environment and to cofinally equivalent computations. *)
Lemma cper_cof A rho rho1 delta c c' d d' :
  Loquat.CartesianTarget.NbeKanClause.cereg rho -> Loquat.CartesianTarget.NbeKanClause.cereg rho1 -> Loquat.CartesianTarget.NbeKanClause.cenv_cof rho rho1 ->
  Loquat.CartesianTarget.NbeKanClause.creg d -> Loquat.CartesianTarget.NbeKanClause.creg d' -> Loquat.CartesianTarget.NbeKanClause.ccof c d -> Loquat.CartesianTarget.NbeKanClause.ccof c' d' ->
  Loquat.CartesianTarget.NbeCtx.cper A rho delta c c' -> Loquat.CartesianTarget.NbeCtx.cper A rho1 delta d d'.
Proof.
  intros G G1 E Rd Rd' Hc Hc' (l & R & D & H).
  destruct (Loquat.CartesianTarget.NbeCofLevels.teq_cof_lvl _ _ _ _ _ _ _ _ D G G) as (M & X).
  exists l, R; split; [exact (M _ _ G1 G1 E E) | exact (X _ _ _ _ H Hc Hc' Rd Rd')].
Qed.

(** Equal type closures, moved to cofinally equivalent environments. *)
Lemma cteq_cof l A rho delta A' rho' delta' rho1 rho1' :
  Loquat.CartesianTarget.NbeKanClause.cereg rho -> Loquat.CartesianTarget.NbeKanClause.cereg rho' ->
  Loquat.CartesianTarget.NbeKanClause.cereg rho1 -> Loquat.CartesianTarget.NbeKanClause.cereg rho1' ->
  Loquat.CartesianTarget.NbeKanClause.cenv_cof rho rho1 -> Loquat.CartesianTarget.NbeKanClause.cenv_cof rho' rho1' ->
  Loquat.CartesianTarget.NbeCtx.cteq l A rho delta A' rho' delta' -> Loquat.CartesianTarget.NbeCtx.cteq l A rho1 delta A' rho1' delta'.
Proof.
  intros G G' G1 G1' E E' (R & D); exists R.
  exact (proj1 (Loquat.CartesianTarget.NbeCofLevels.teq_cof_lvl _ _ _ _ _ _ _ _ D G G') _ _ G1 G1' E E').
Qed.

#[export] Instance c5_interval : NbeInterval Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval_Conj.Syntax.cof := {
  dsubst := Loquat.CartesianInterval.Syntax.dsubst; dcomp := Loquat.CartesianInterval.Stages.dcomp; dscons := Loquat.CartesianInterval.Syntax.dscons;
  dshift := Loquat.CartesianInterval.Syntax.dshift; dup := Loquat.CartesianInterval.Syntax.dup;
  sat := Loquat.CartesianInterval_Conj.Semantics.sat; csubst := Loquat.CartesianInterval_Conj.Syntax.csubst; call := Loquat.CartesianInterval_Conj.Syntax.call;
  decide0 := Loquat.CartesianInterval_Conj.Decision.decide nil;
  decide0_dcomp := Loquat.CartesianTarget.NbeShiftSumId.decide_dcomp;
  decide0_call_at := Loquat.CartesianTarget.NbeStageCases.decide_call_at;
  decide0_call_point := Loquat.CartesianTarget.NbeStageCases.decide_call_point;
  decide0_sat := fun _ _ H => Loquat.CartesianInterval_Conj.Decision.decide_complete _ _ (Loquat.CartesianTarget.NbeSat.sat_entails_nil _ _ H);
  ceq := Loquat.CartesianInterval_Conj.Syntax.ceq; cor := Loquat.CartesianInterval_Conj.Syntax.cor;
  sat_ceq := fun _ _ _ => iff_refl _; sat_cor := fun _ _ _ => iff_refl _ }.

#[export] Instance c5_base : NbeBase Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval_Conj.Syntax.cof Loquat.CartesianTarget.Syntax.ty Loquat.CartesianTarget.Syntax.tm Loquat.CartesianTarget.Domain.rd := {
  com := Loquat.CartesianTarget.Syntax.com; ty_dsubst := Loquat.CartesianTarget.Syntax.ty_dsubst; eval := Loquat.CartesianTarget.Evaluation.eval; rle := Loquat.CartesianTarget.FuelOrder.rle; env_le := Loquat.CartesianTarget.FuelOrder.env_le;
  cat := Loquat.CartesianTarget.Computations.cat; ceval := Loquat.CartesianTarget.Computations.ceval; ceval_at := fun _ _ _ _ => eq_refl;
  comp_shift := Loquat.CartesianTarget.Computations.comp_shift; cenv_shift := Loquat.CartesianTarget.Computations.cenv_shift;
  ctube := Loquat.CartesianTarget.NbeKanClause.ctube; ccof := Loquat.CartesianTarget.NbeKanClause.ccof; creg := Loquat.CartesianTarget.NbeKanClause.creg;
  cereg := Loquat.CartesianTarget.NbeKanClause.cereg; cper := Loquat.CartesianTarget.NbeCtx.cper; cteq := Loquat.CartesianTarget.NbeCtx.cteq;
  ccof_intro := fun _ _ H1 H2 => Logic.conj H1 H2;
  rle_eval_0 := fun _ _ _ _ _ => I;
  eval_le := Loquat.CartesianTarget.FuelLaws.eval_le; env_le_refl := Loquat.CartesianTarget.FuelOrder.env_le_refl;
  cat_le := Loquat.CartesianTarget.NbeRegular.cat_le; creg_eval := Loquat.CartesianTarget.NbeRegular.creg_eval;
  creg_shift := Loquat.CartesianTarget.NbeRegular.creg_shift;
  cereg_shift := Loquat.CartesianTarget.NbeRegular.cereg_shift; ccof_sym := Loquat.CartesianTarget.NbeCofReadings.ccof_sym;
  ccof_refl := Loquat.CartesianTarget.NbeCofReadings.ccof_refl; ccof_trans := Loquat.CartesianTarget.NbeCofReadings.ccof_trans;
  cper_l_ccof := Loquat.CartesianTarget.NbeSubstWk.cper_l_ccof;
  cper_r_ccof := Loquat.CartesianTarget.NbeSubstWk.cper_r_ccof;
  cper_sym := Loquat.CartesianTarget.NbeCtx.cper_sym; cper_trans := Loquat.CartesianTarget.NbeCtx.cper_trans;
  cper_shift := Loquat.CartesianTarget.NbeCperStat.cper_shift; cteq_sym := Loquat.CartesianTarget.NbeCtx.cteq_sym;
  cenv_cof := Loquat.CartesianTarget.NbeKanClause.cenv_cof; ccof_shift := Loquat.CartesianTarget.NbeCofReadings.ccof_shift;
  cenv_cof_sym := Loquat.CartesianTarget.NbeCofReadings.cenv_cof_sym; cenv_cof_shift := Loquat.CartesianTarget.NbeCofReadings.cenv_cof_shift;
  ccof_eval := Loquat.CartesianTarget.NbeCofReadings.ccof_eval; cper_cof := cper_cof; cteq_cof := cteq_cof }.

#[export] Instance c5_pi : NbePi Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval_Conj.Syntax.cof Loquat.CartesianTarget.Syntax.ty Loquat.CartesianTarget.Syntax.tm Loquat.CartesianTarget.Domain.rd := {
  TPi := Loquat.CartesianTarget.Syntax.TPi; com_pi := Loquat.CartesianTarget.KanEquations.com_pi;
  eval_com_pi := fun _ _ _ _ _ _ _ _ _ _ _ => eq_refl }.

#[export] Instance c5_sigma : NbeSigma Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval_Conj.Syntax.cof Loquat.CartesianTarget.Syntax.ty Loquat.CartesianTarget.Syntax.tm Loquat.CartesianTarget.Domain.rd := {
  TSigma := Loquat.CartesianTarget.Syntax.TSigma; com_sigma := Loquat.CartesianTarget.KanEquations.com_sigma;
  eval_com_sigma := fun _ _ _ _ _ _ _ _ _ _ _ => eq_refl }.

#[export] Instance c5_path : NbePath Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval_Conj.Syntax.cof Loquat.CartesianTarget.Syntax.ty Loquat.CartesianTarget.Syntax.tm Loquat.CartesianTarget.Domain.rd := {
  TPath := Loquat.CartesianTarget.Syntax.TPath; com_path := Loquat.CartesianTarget.KanEquations.com_path;
  eval_com_path := fun _ _ _ _ _ _ _ _ _ _ _ _ => eq_refl }.

#[export] Instance c5_glue : NbeGlue Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval_Conj.Syntax.cof Loquat.CartesianTarget.Syntax.ty Loquat.CartesianTarget.Syntax.tm Loquat.CartesianTarget.Domain.rd := {
  TGlue := Loquat.CartesianTarget.Syntax.TGlue; com_glue := Loquat.CartesianTarget.ComGlue.com_glue;
  eval_com_glue := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => eq_refl;
  cteq_glue_l_inv := cteq_glue_l_inv_at;
  cper_glue_on := Loquat.CartesianTarget.NbeUnglueCross.cper_glue_on }.

#[export] Instance c5_bool : NbeBool Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval_Conj.Syntax.cof Loquat.CartesianTarget.Syntax.ty Loquat.CartesianTarget.Syntax.tm Loquat.CartesianTarget.Domain.rd := {
  dvar := Loquat.CartesianInterval.Syntax.dvar; dcomp_id_l := Loquat.CartesianInterval.Stages.dcomp_id_l;
  dsubst_dvar := Loquat.CartesianInterval.SyntaxLaws.dsubst_id;
  dsubst_dcomp := Loquat.CartesianInterval.Stages.dsubst_dcomp;
  dcomp_dscons := ltac:(intros ? ? ? [| n]; reflexivity);
  dscons_seq := ltac:(intros ? ? ? H [| n]; [reflexivity | apply H]);
  sat_mono := Loquat.CartesianInterval_Conj.Semantics.sat_mono; sat_csubst := Loquat.CartesianInterval_Conj.Semantics.sat_csubst;
  dsubst_seq := Loquat.CartesianInterval.Stages.dsubst_seq;
  dcomp_seq := Loquat.CartesianInterval.Stages.dcomp_seq; dcomp_assoc := Loquat.CartesianInterval.Stages.dcomp_assoc;
  sat_ext := Loquat.CartesianInterval_Conj.Semantics.sat_ext;
  stage_cases := Loquat.CartesianTarget.NbeStageCases.stage_cases;
  comp_eq := Loquat.CartesianTarget.NbeKanClause.comp_eq; comp_eq_refl := Loquat.CartesianTarget.NbeRegular.comp_eq_refl;
  comp_eq_sym := Loquat.CartesianTarget.NbeRegular.comp_eq_sym; comp_eq_trans := Loquat.CartesianTarget.NbeRegular.comp_eq_trans;
  comp_eq_eval := Loquat.CartesianTarget.NbeRegular.comp_eq_eval; comp_eq_shift_eval := Loquat.CartesianTarget.NbeShiftLaws.comp_eq_shift_eval;
  comp_eq_shift_dvar := Loquat.CartesianTarget.NbeRegular.comp_eq_shift_dvar; ccof_comp_eq := Loquat.CartesianTarget.NbeCofReadings.ccof_comp_eq;
  ceenv_shift_dvar := Loquat.CartesianTarget.NbeRegular.ceenv_shift_dvar; ctube_eval := fun _ _ _ _ _ => eq_refl;
  comp_eq_shift := Loquat.CartesianTarget.NbeRegular.comp_eq_shift; ceenv_shift := Loquat.CartesianTarget.NbeRegular.ceenv_shift;
  ceenv_shift_comp := Loquat.CartesianTarget.NbeRegular.ceenv_shift_comp;
  cper_eenv := Loquat.CartesianTarget.NbeSemDsubst.cper_eenv; cper_ext := Loquat.CartesianTarget.NbeSubst.cper_ext;
  cteq_eenv := Loquat.CartesianTarget.NbeSemDsubst.cteq_eenv;
  cnf := Loquat.CartesianTarget.NbeRelations.cnf; rnfs := Loquat.CartesianTarget.NbeRelations.rnfs; cnf_unique := Loquat.CartesianTarget.NbeRelations.cnf_unique;
  cnf_ext := Loquat.CartesianTarget.NbeExtReadings.cnf_ext; cnf_seq := Loquat.CartesianTarget.NbeShiftLaws.cnf_seq;
  cnf_shift := fun _ _ _ _ => eq_refl; cnf_unshift := Loquat.CartesianTarget.NbeReflectBool.cnf_unshift;
  TBool := Loquat.CartesianTarget.Syntax.TBool; bool_rel := Loquat.CartesianTarget.NbeRelations.bool_rel;
  bool_rel_per := Loquat.CartesianTarget.NbePerSym.bool_rel_per;
  bool_rel_read := fun _ _ B => proj2 (proj2 (proj2 (proj2 B)));
  bool_rel_ext := Loquat.CartesianTarget.NbeExtReadings.bool_rel_ext; bool_rel_shift := Loquat.CartesianTarget.NbeShiftLaws.bool_rel_shift;
  bool_rel_move := Loquat.CartesianTarget.NbeSemComPrem.bool_rel_move; cper_bool_iff := Loquat.CartesianTarget.NbeCperStat.cper_bool_iff;
  com_bool_cof := Loquat.CartesianTarget.NbeSemComPrem.com_bool_cof; com_rnfs := Loquat.CartesianTarget.NbeComRead.com_rnfs;
  com_read_refl := Loquat.CartesianTarget.NbeComRead.com_read_refl; com_read_tube := Loquat.CartesianTarget.NbeComRead.com_read_tube;
  cper_com_bool := Loquat.CartesianTarget.NbeComBool.cper_com_bool }.

#[export] Instance c5_u : NbeU Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval_Conj.Syntax.cof Loquat.CartesianTarget.Syntax.ty Loquat.CartesianTarget.Syntax.tm Loquat.CartesianTarget.Domain.rd := {
  TU := Loquat.CartesianTarget.Syntax.TU; tsplit := Loquat.CartesianTarget.Syntax.tsplit; tm_dsubst1 := Loquat.CartesianTarget.Syntax.tm_dsubst1;
  com_u := Loquat.CartesianTarget.ComU.com_u; eval_com_u := fun _ _ _ _ _ _ _ _ _ _ => eq_refl;
  ccof_com_u_on := fun _ _ _ _ _ rho delta sigma G E => Loquat.CartesianTarget.NbeGlueReadings.ccof_cglue_on _ _ _ _ rho delta G sigma E;
  cper_univ_move := cper_univ_move;
  ccof_split_l := fun a t b u rho delta G H => Loquat.CartesianTarget.NbeSplit.ccof_split_l a t b u rho delta G (Loquat.CartesianTarget.NbeSat.sat_entails_nil _ _ H);
  cper_split := fun A rho delta a t b u rho0 d G G0 P H1 H2 =>
    Loquat.CartesianTarget.NbeSplit.cper_split A rho delta a t b u rho0 d G G0 P
      (fun sigma Hs => H1 sigma (Loquat.CartesianTarget.NbeSat.entails_nil_sat _ _ Hs))
      (fun sigma Hs => H2 sigma (fun Hs' => Hs (Loquat.CartesianTarget.NbeSat.sat_entails_nil _ _ Hs')));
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
    NbeModel.dshift NbeModel.dup NbeModel.ty_dsubst c5_interval c5_base c5_pi
    c5_sigma c5_path c5_glue c5_bool c5_u] in T in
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
    NbeModel.dshift NbeModel.dup NbeModel.ty_dsubst c5_interval c5_base c5_pi
    c5_sigma c5_path c5_glue c5_bool c5_u] in u in
  exact u'.

Definition ckan_at :=
  ltac:(nbe_def (@NbeKan.ckan_at _ _ _ _ _ c5_interval c5_base)).
Definition ckan_prem :=
  ltac:(nbe_def (@NbeKan.ckan_prem _ _ _ _ _ c5_interval c5_base)).
Definition ckan := ltac:(nbe_def (@NbeKan.ckan _ _ _ _ _ c5_interval c5_base)).

Definition ccof_unfold := ltac:(nbe_at (@NbeKan.ccof_unfold _ _ _ _ _ c5_interval c5_base)).
Definition ccof_com_pi := ltac:(nbe_at (@NbeKan.ccof_com_pi _ _ _ _ _ c5_interval c5_base c5_pi)).
Definition ccof_com_sigma :=
  ltac:(nbe_at (@NbeKan.ccof_com_sigma _ _ _ _ _ c5_interval c5_base c5_sigma)).
Definition ccof_com_path :=
  ltac:(nbe_at (@NbeKan.ccof_com_path _ _ _ _ _ c5_interval c5_base c5_path)).
Definition ccof_com_glue_on :=
  ltac:(nbe_at (@NbeKan.ccof_com_glue_on _ _ _ _ _ c5_interval c5_base c5_glue)).
Definition cteq_glue_on_r :=
  ltac:(nbe_at (@NbeKan.cteq_glue_on_r _ _ _ _ _ c5_interval c5_base c5_glue)).
Definition ckan_at_glue_r :=
  ltac:(nbe_at (@NbeKan.ckan_at_glue_r _ _ _ _ _ c5_interval c5_base c5_glue)).
Definition ckan_at_glue_on_l :=
  ltac:(nbe_at (@NbeKan.ckan_at_glue_on_l _ _ _ _ _ c5_interval c5_base c5_glue)).

(** * LibCubical's NbeKanBool.v at this rung *)

Definition bool_rel_cnf :=
  ltac:(nbe_at (@NbeKanBool.bool_rel_cnf _ _ _ _ _ c5_interval c5_base c5_bool)).
Definition cnf_tube :=
  ltac:(nbe_at (@NbeKanBool.cnf_tube _ _ _ _ _ c5_interval c5_base c5_bool)).
Definition bool_rel_com_refl :=
  ltac:(nbe_at (@NbeKanBool.bool_rel_com_refl _ _ _ _ _ c5_interval c5_base c5_bool)).
Definition bool_rel_com_tube :=
  ltac:(nbe_at (@NbeKanBool.bool_rel_com_tube _ _ _ _ _ c5_interval c5_base c5_bool)).
Definition ckan_at_bool :=
  ltac:(nbe_at (@NbeKanBool.ckan_at_bool _ _ _ _ _ c5_interval c5_base c5_bool)).

(** * LibCubical's NbeKanU.v at this rung *)

Definition ccof_com_u_part :=
  ltac:(nbe_at (@NbeKanU.ccof_com_u_part _ _ _ _ _ c5_interval c5_base c5_bool c5_u)).
Definition cper_univ_dsubst1 :=
  ltac:(nbe_at (@NbeKanU.cper_univ_dsubst1 _ _ _ _ _ c5_interval c5_base c5_bool c5_u)).
Definition cper_com_u_tube :=
  ltac:(nbe_at (@NbeKanU.cper_com_u_tube _ _ _ _ _ c5_interval c5_base c5_bool c5_u)).
Definition cper_com_u_refl :=
  ltac:(nbe_at (@NbeKanU.cper_com_u_refl _ _ _ _ _ c5_interval c5_base c5_bool c5_u)).

(** * LibCubical's NbeKanExt.v at this rung *)

Definition ckan_at_ext :=
  ltac:(nbe_at (@NbeKanExt.ckan_at_ext _ _ _ _ _ c5_interval c5_base c5_bool)).
Definition ckan_at_dvar :=
  ltac:(nbe_at (@NbeKanExt.ckan_at_dvar _ _ _ _ _ c5_interval c5_base c5_bool)).
Definition ckan_call_later :=
  ltac:(nbe_at (@NbeKanExt.ckan_call_later _ _ _ _ _ c5_interval c5_base c5_bool)).
Definition ckan_fill_later :=
  ltac:(nbe_at (@NbeKanExt.ckan_fill_later _ _ _ _ _ c5_interval c5_base c5_bool)).

(** * LibCubical's NbeKanMove.v at this rung *)

Definition ckan_at_move :=
  ltac:(nbe_at (@NbeKanMove.ckan_at_move _ _ _ _ _ c5_interval c5_base c5_bool)).
Definition ckan_at_cof :=
  ltac:(nbe_at (@NbeKanMove.ckan_at_cof _ _ _ _ _ c5_interval c5_base c5_bool)).
