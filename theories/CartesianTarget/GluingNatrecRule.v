(** The rule of C5's [natrec] in the semantic judgments (GluingSemantic.v):
    [gsem_T_natrec]. Under a glued substitution, the glued substitution
    extended by the scrutinee's glued computation gives, by
    GluingNatrecInd.v's [natrec_ih_glued], the [natrec] glued at the
    motive at the extended environment, as the evaluated [natrec] of the
    variable; that is related in the model to the evaluated [natrec] at
    the scrutinee ([cper_natrec_var0], by NbE's semantic judgment of the
    [natrec] of the variable under the scrutinee's substitution), and
    GluingEquivFun.v's [glu_along] moves it to the instance's closure. A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingS1indRule.v
    ([gsem_T_s1ind]), whose header gives the sources. C4 has no natural
    numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingNatrecInd GluingNatrecRec GluingComNat GluingBaseRules
  Presupposition GluingSemantic.
Import ListNotations.

(** * The [natrec] of the variable in the model *)

Lemma cper_natrec_var0 phi Gamma C z s x Delta tau rho delta :
  wf_ty phi (TNat :: Gamma) C -> has_ty phi Gamma z (ty_subst1 tzero C) ->
  has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C) -> has_ty phi Gamma x TNat ->
  gsem_ty phi (TNat :: Gamma) C -> gsem_tm phi Gamma z (ty_subst1 tzero C) ->
  gsem_tm phi (C :: TNat :: Gamma) s (natrec_step_ty C) -> genv phi Gamma Delta tau rho delta ->
  cper (ty_subst1 x C) rho delta
    (ceval (natrec (ty_ren (up_ren S) C) (tm_ren S z) (tm_ren (up_ren (up_ren S)) s) (var 0))
       (ccons (ceval x rho delta) rho) delta)
    (ceval (natrec C z s x) rho delta).
Proof.
  intros HC Tz Ts Tx IC Iz Is Hg.
  pose proof Hg as (Hd & HG & _ & Gr & Er & _).
  pose proof (creg_eval x _ delta Gr) as RX.
  pose proof (cereg_ccons _ _ RX Gr) as GX.
  assert (HG1 : wf_ctx phi (TNat :: Gamma)) by (constructor; [exact HG | exact (W_nat _ _ HG)]).
  pose proof (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ (natrec_var0_ty _ _ _ _ _ HC Tz Ts IC Iz Is))) as HN.
  (* The scrutinee's substitution against the environment extended by its computation. *)
  assert (E1 : csub_per (TNat :: Gamma) delta (scons x var) rho var (ccons (ceval x rho delta) rho)).
  { split.
    - exact (csub_per_sym _ _ (csem_ctx_csctx _ _ _ (csem_ctx_of _ _ HG) Hd) _ _ _ _ GX Gr
        (csub_per_wk_l _ _ _ _ _ _ _ Gr Gr RX Er)).
    - cbn -[ceval].
      refine (cper_r_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ GX) (ccof_sym _ _ (ccof_var 0 _ delta GX)) _).
      exact (genv_tm_cper _ _ _ _ _ _ _ _ Tx Hg). }
  pose proof (proj2 HN _ _ _ _ _ Hd Gr GX E1) as A; rewrite tm_subst_id in A.
  assert (Q : tm_subst (scons x var)
    (natrec (ty_ren (up_ren S) C) (tm_ren S z) (tm_ren (up_ren (up_ren S)) s) (var 0)) = natrec C z s x).
  { cbn [tm_subst]; f_equal.
    - rewrite ty_subst_ren; rewrite <- (ty_subst_id C) at 2; apply ty_subst_ext; intros [| n]; reflexivity.
    - rewrite tm_subst_ren; rewrite <- (tm_subst_id z) at 2; apply tm_subst_ext; intros [| n]; reflexivity.
    - rewrite tm_subst_ren; rewrite <- (tm_subst_id s) at 2; apply tm_subst_ext; intros [| [| n]]; reflexivity. }
  rewrite Q in A; exact (cper_sym _ _ _ _ _ Gr A).
Qed.

(** * The rule *)

Theorem gsem_T_natrec phi Gamma C z s x : wf_ty phi (TNat :: Gamma) C -> has_ty phi Gamma z (ty_subst1 tzero C) ->
  has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C) -> has_ty phi Gamma x TNat ->
  gsem_ty phi (TNat :: Gamma) C -> gsem_tm phi Gamma z (ty_subst1 tzero C) ->
  gsem_tm phi (C :: TNat :: Gamma) s (natrec_step_ty C) -> gsem_tm phi Gamma x TNat ->
  gsem_tm phi Gamma (natrec C z s x) (ty_subst1 x C).
Proof.
  intros HC Tz Ts Tx IC Iz Is Ix.
  pose proof (has_ty_wf_ctx _ _ _ _ Tx) as HG.
  destruct (gsem_ty_subst1 _ _ _ _ _ (W_nat _ _ HG) HC Tx (gsem_W_nat _ _) IC Ix) as (L & HL).
  apply (gsem_tm_intro _ _ _ _ L); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (gty_at _ _ _ _ _ _ Gr (HL _ _ _ _ Hg)) as (P' & E' & D' & _).
  exists P', E'; split; [exact D' |].
  pose proof (creg_eval x _ delta Gr) as RX.
  pose proof (cereg_ccons _ _ RX Gr) as GX.
  (* The glued substitution extended by the scrutinee's glued computation. *)
  destruct (gsem_tm_inst _ _ _ _ (gsem_W_nat _ _) Ix _ _ _ _ Hg) as (lu & Gu).
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tx Hg) as Px.
  pose proof (genv_cons _ _ _ _ _ _ _ _ _ _ Hg (W_nat _ _ HG) Px (genv_tm_tie _ _ _ _ _ _ _ _ Tx Hg) Gu) as Hg1.
  (* The [natrec] glued at the motive there, by the induction on [nwf]. *)
  pose proof IC as (lC & ICl).
  destruct (gty_at _ _ _ _ _ _ GX (ICl _ _ _ _ Hg1)) as (P & E & D & _).
  pose proof (natrec_ih_glued phi Gamma C z s HC Tz Ts IC Iz Is Delta _ _ tau rho delta Hg1 lC P E D) as R.
  (* Moved along the model to the instance's closure. *)
  destruct (genv_family_at _ _ _ _ _ _ _ _ _ HC Tx Hg) as (k & K).
  pose proof (cper_natrec_var0 _ _ _ _ _ _ _ _ _ _ HC Tz Ts Tx IC Iz Is Hg) as P2.
  rewrite ty_inst_subst1; cbn [tm_dsubst tm_subst].
  exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GX Gr K P2 D D' R).
Qed.

(** * Examples *)

(** The predecessor of a glued natural number is glued. *)
Example gsem_tpred phi Gamma x : has_ty phi Gamma x TNat -> gsem_tm phi Gamma x TNat ->
  gsem_tm phi Gamma (tpred x) TNat.
Proof.
  intros Tx Ix; pose proof (has_ty_wf_ctx _ _ _ _ Tx) as HG.
  assert (HC : wf_ty phi (TNat :: Gamma) TNat) by (apply W_nat; constructor; [exact HG | apply W_nat, HG]).
  exact (gsem_T_natrec _ _ TNat tzero (var 1) x HC (T_zero _ _ HG) (tpred_step _ _ HG) Tx (gsem_W_nat _ _)
    (gsem_T_zero _ _) (gsem_var _ _ _ _ (in_there _ _ TNat _ (in_here _ TNat))) Ix).
Qed.
