(** C5's instances of the classes of LibCubical's NbeModel.v, the
    interface of the completeness model that LibCubical's NbeKan.v
    reads: the interval at the stages, the model's base, and the formers
    Π, Σ, paths and Glue, each field one of C5's own definitions or
    lemmas. It then gives LibCubical's NbeKan.v at these instances under
    its own names, each field reduced to C5's own definition
    ([nbe_def], [nbe_at]), so that what those state reads in C5's terms,
    as rewriting, congruence and inversion need. A part of C5's Norm.

    Source: Written here, for part (p6), item 2 of
    docs/plans/cubical-reuse.md.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeShiftSumId NbeStageCases.
From Loquat.CartesianTarget Require Export NbeSemComPrem.
From Loquat.CartesianTarget Require Import Typing.
From Loquat.LibCubical Require Import NbeModel.
From Loquat.LibCubical Require NbeKan.


(** A Glue type on its cofibration is equal to what its [T] is. *)
Lemma cteq_glue_l_inv_at l c T f B rho delta Y rho' delta' :
  Loquat.CartesianInterval_Conj.Decision.decide nil (Loquat.CartesianInterval_Conj.Syntax.csubst delta c) = true ->
  Loquat.CartesianTarget.NbeCtx.cteq l (Loquat.CartesianTarget.Syntax.TGlue c T f B) rho delta Y rho' delta' -> Loquat.CartesianTarget.NbeCtx.cteq l T rho delta Y rho' delta'.
Proof.
  intros Hc (R & D); exists R; exact (Loquat.CartesianTarget.NbePerUnfold.teq_glue_l_inv _ _ _ _ _ _ _ _ _ _ _ _ Hc D).
Qed.

#[export] Instance c5_interval : NbeInterval Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval_Conj.Syntax.cof := {
  dsubst := Loquat.CartesianInterval.Syntax.dsubst; dcomp := Loquat.CartesianInterval.Stages.dcomp; dscons := Loquat.CartesianInterval.Syntax.dscons;
  sat := Loquat.CartesianInterval_Conj.Semantics.sat; csubst := Loquat.CartesianInterval_Conj.Syntax.csubst; call := Loquat.CartesianInterval_Conj.Syntax.call;
  decide0 := Loquat.CartesianInterval_Conj.Decision.decide nil;
  decide0_dcomp := Loquat.CartesianTarget.NbeShiftSumId.decide_dcomp;
  decide0_call_at := Loquat.CartesianTarget.NbeStageCases.decide_call_at }.

#[export] Instance c5_base : NbeBase Loquat.CartesianInterval.Syntax.dim Loquat.CartesianInterval_Conj.Syntax.cof Loquat.CartesianTarget.Syntax.ty Loquat.CartesianTarget.Syntax.tm Loquat.CartesianTarget.Domain.rd := {
  com := Loquat.CartesianTarget.Syntax.com; eval := Loquat.CartesianTarget.Evaluation.eval; rle := Loquat.CartesianTarget.FuelOrder.rle; env_le := Loquat.CartesianTarget.FuelOrder.env_le;
  cat := Loquat.CartesianTarget.Computations.cat; ceval := Loquat.CartesianTarget.Computations.ceval; ceval_at := fun _ _ _ _ => eq_refl;
  comp_shift := Loquat.CartesianTarget.Computations.comp_shift; cenv_shift := Loquat.CartesianTarget.Computations.cenv_shift;
  ctube := Loquat.CartesianTarget.NbeKanClause.ctube; ccof := Loquat.CartesianTarget.NbeKanClause.ccof; creg := Loquat.CartesianTarget.NbeKanClause.creg;
  cereg := Loquat.CartesianTarget.NbeKanClause.cereg; cper := Loquat.CartesianTarget.NbeCtx.cper; cteq := Loquat.CartesianTarget.NbeCtx.cteq;
  ccof_intro := fun _ _ H1 H2 => Logic.conj H1 H2;
  rle_eval_0 := fun _ _ _ _ _ => I;
  eval_le := Loquat.CartesianTarget.FuelLaws.eval_le; env_le_refl := Loquat.CartesianTarget.FuelOrder.env_le_refl;
  cat_le := Loquat.CartesianTarget.NbeRegular.cat_le; creg_eval := Loquat.CartesianTarget.NbeRegular.creg_eval;
  cereg_shift := Loquat.CartesianTarget.NbeRegular.cereg_shift; ccof_sym := Loquat.CartesianTarget.NbeCofReadings.ccof_sym;
  cper_r_ccof := Loquat.CartesianTarget.NbeSubstWk.cper_r_ccof; cteq_sym := Loquat.CartesianTarget.NbeCtx.cteq_sym }.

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
  cteq_glue_l_inv := cteq_glue_l_inv_at }.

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
    NbeModel.TGlue NbeModel.com_glue c5_interval c5_base c5_pi c5_sigma c5_path c5_glue] in T in
  exact (t : T').

Ltac nbe_def t :=
  let u := eval unfold NbeKan.ckan, NbeKan.ckan_at, NbeKan.ckan_prem in t in
  let u' := eval cbn [NbeModel.dsubst NbeModel.dcomp NbeModel.dscons NbeModel.sat NbeModel.csubst
    NbeModel.call NbeModel.decide0 NbeModel.com NbeModel.eval NbeModel.rle NbeModel.env_le
    NbeModel.cat NbeModel.ceval NbeModel.comp_shift NbeModel.cenv_shift NbeModel.ctube
    NbeModel.ccof NbeModel.creg NbeModel.cereg NbeModel.cper NbeModel.cteq NbeModel.TPi
    NbeModel.com_pi NbeModel.TSigma NbeModel.com_sigma NbeModel.TPath NbeModel.com_path
    NbeModel.TGlue NbeModel.com_glue c5_interval c5_base c5_pi c5_sigma c5_path c5_glue] in u in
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
