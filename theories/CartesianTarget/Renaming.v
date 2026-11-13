(** Stability of the judgments of C5 under the renaming of term
    variables: a judgment made in [Γ] holds of its renaming in any
    well-formed [Δ] into which the renaming maps [Γ]. Weakening and
    exchange of term variables are instances. At the end, the context
    that a judgment presupposes, and weakening of an equality of types
    by a term variable and by a dimension, and the well-formedness of
    the type of a variable of a well-formed context, which the rows of
    [RowEquivTyping.v] and [RowCtxConv.v] take.

    Source: Written here, following the admissible weakening and
    exchange of term variables of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.6, p. 441; C4's [Renaming.v]
    (CartesianUniverses), with the rules of the new types; the context
    presupposed as in C1c's [Presupposition.v] (CartesianPiSigma).

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export CofStability DimStability.

Lemma ren_ok_up xi Gamma Delta B :
  ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (B :: Gamma) (ty_ren xi B :: Delta).
Proof.
  assert (E : forall C, ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C))
    by (intros C; rewrite !ty_ren_comp; now apply ty_ren_ext).
  intros H n A Hn; inversion Hn; subst; simpl; rewrite E; constructor; auto.
Qed.

Lemma ren_ok_up_bool xi Gamma Delta :
  ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (TBool :: Gamma) (TBool :: Delta).
Proof. apply (ren_ok_up xi Gamma Delta TBool). Qed.

Lemma ren_ok_up_El xi Gamma Delta a :
  ren_ok xi Gamma Delta ->
  ren_ok (up_ren xi) (TEl a :: Gamma) (TEl (tm_ren xi a) :: Delta).
Proof. apply (ren_ok_up xi Gamma Delta (TEl a)). Qed.

Lemma ren_ok_up_nat xi Gamma Delta :
  ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (TNat :: Gamma) (TNat :: Delta).
Proof. apply (ren_ok_up xi Gamma Delta TNat). Qed.

Lemma ren_ok_up_empty xi Gamma Delta :
  ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (TEmpty :: Gamma) (TEmpty :: Delta).
Proof. apply (ren_ok_up xi Gamma Delta TEmpty). Qed.

Lemma ren_ok_up_sum xi Gamma Delta A B :
  ren_ok xi Gamma Delta ->
  ren_ok (up_ren xi) (TSum A B :: Gamma) (TSum (ty_ren xi A) (ty_ren xi B) :: Delta).
Proof. apply (ren_ok_up xi Gamma Delta (TSum A B)). Qed.

Lemma ren_ok_up_singleton xi Gamma Delta A a :
  ren_ok xi Gamma Delta ->
  ren_ok (up_ren xi) (singleton A a :: Gamma)
    (singleton (ty_ren xi A) (tm_ren xi a) :: Delta).
Proof. rewrite <- ty_ren_singleton; apply ren_ok_up. Qed.

Lemma wf_ctx_cons_bool phi Delta : wf_ctx phi Delta -> wf_ctx phi (TBool :: Delta).
Proof. intros H; apply C_cons; [exact H | now apply W_bool]. Qed.

Lemma wf_ctx_cons_s1 phi Delta : wf_ctx phi Delta -> wf_ctx phi (TS1 :: Delta).
Proof. intros H; apply C_cons; [exact H | now apply W_s1]. Qed.

Lemma wf_ctx_cons_El phi Delta l a :
  wf_ctx phi Delta -> has_ty phi Delta a (TU l) -> wf_ctx phi (TEl a :: Delta).
Proof. intros H Ha; apply C_cons; [exact H | now apply (W_El _ _ l)]. Qed.

Lemma wf_ctx_cons_nat phi Delta : wf_ctx phi Delta -> wf_ctx phi (TNat :: Delta).
Proof. intros H; apply C_cons; [exact H | now apply W_nat]. Qed.

Lemma wf_ctx_cons_empty phi Delta : wf_ctx phi Delta -> wf_ctx phi (TEmpty :: Delta).
Proof. intros H; apply C_cons; [exact H | now apply W_empty]. Qed.

Lemma wf_ctx_cons_sum phi Delta A B :
  wf_ctx phi Delta -> wf_ty phi Delta A -> wf_ty phi Delta B ->
  wf_ctx phi (TSum A B :: Delta).
Proof. intros H HA HB; apply C_cons; [exact H | now apply W_sum]. Qed.

Lemma wf_ctx_cof_weaken phi a Delta : wf_ctx phi Delta -> wf_ctx (a :: phi) Delta.
Proof.
  intros H; apply (proj1 judg_cof_le _ _ H).
  apply cof_le_tl.
Qed.

#[local] Hint Resolve ren_ok_in ren_ok_up ren_ok_up_bool ren_ok_up_El ren_ok_up_nat
  ren_ok_up_empty ren_ok_up_sum ren_ok_up_singleton ren_ok_dshift
  wf_ctx_cons_bool wf_ctx_cons_s1 wf_ctx_cons_El wf_ctx_cons_nat wf_ctx_cons_empty
  wf_ctx_cons_sum wf_ctx_cof_weaken wf_ctx_dshift C_cons : ren.

#[local] Hint Rewrite ty_ren_subst1 tm_ren_subst1 ty_ren_dsubst1 tm_ren_dsubst1
  ty_ren_dshift tm_ren_dshift tm_ren_up_shift tm_ren_com_pi tm_ren_com_sigma
  tm_ren_com_path tm_ren_com_glue tm_ren_s1ind_com tm_ren_com_u ty_ren_equiv
  tm_ren_trefl tm_ren_idJ_pair tm_ren_com_id ty_ren_singleton tm_ren_natrec_succ :
  rnorm.

(** The premises of [natrec] and [sumrec] under their binders are
    written at a renamed [C]; these turn them back to the form that the
    induction hypothesis at the lifted renaming concludes. *)
#[local] Hint Rewrite <- ty_ren_natrec_step ty_ren_sumrec_inl ty_ren_sumrec_inr :
  rnorm.

Ltac rnorm := repeat progress (cbn [ty_ren tm_ren] in *;
  autorewrite with rnorm in *).

(** A hypothesis kept whole beside its instances, for a binder of a
    term of any type, which [eauto] instantiates. *)
Definition kept (P : Prop) : Prop := P.

(** Instantiate every induction hypothesis at [ξ] and [Δ], under the
    binder of [bool] of [if] at [up_ren ξ], and under a binder of a
    dimension at the weakened [Δ]; keep it whole for the other binders
    of terms. *)
Ltac rprep xi Delta :=
  repeat match goal with
  | IH : forall (x : nat -> nat) (D : list ty), _ |- _ =>
      let T := type of IH in
      generalize (IH xi Delta) (IH (up_ren xi) (TBool :: Delta))
        (IH xi (dshift_ctx Delta)); change (kept T) in IH
  end; intros; unfold kept in *; rnorm.

Theorem judg_ren :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     wf_ty phi Delta (ty_ren xi A)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     has_ty phi Delta (tm_ren xi t) (ty_ren xi A)) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     ty_eq phi Delta (ty_ren xi A) (ty_ren xi B)) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A)).
Proof.
  apply judg_mut; intros; try exact I; rprep xi Delta; [> eapply W_bool | eapply W_pi | eapply W_sigma | eapply W_path
  | eapply W_glue | eapply W_s1 | eapply W_U | eapply W_El | eapply W_nat
  | eapply W_empty | eapply W_unit | eapply W_sum | eapply W_id
  | eapply T_var | eapply T_true | eapply T_false | eapply T_if
  | eapply T_lam | eapply T_app | eapply T_pair | eapply T_fst
  | eapply T_snd | eapply T_plam | eapply T_papp | eapply T_com
  | eapply T_glue | eapply T_unglue | eapply T_base | eapply T_loop
  | eapply T_s1ind | eapply T_abort | eapply T_split | eapply T_conv
  | eapply T_cU | eapply T_cbool | eapply T_cs1 | eapply T_cpi
  | eapply T_csigma | eapply T_cpath | eapply T_cglue | eapply T_clift
  | eapply T_zero | eapply T_succ | eapply T_natrec | eapply T_emptyrec
  | eapply T_star | eapply T_inl | eapply T_inr | eapply T_sumrec
  | eapply T_idpair | eapply T_idJ | eapply T_cnat | eapply T_cempty
  | eapply T_cunit | eapply T_csum | eapply T_cid | eapply TE_refl
  | eapply TE_sym | eapply TE_trans | eapply TE_pi | eapply TE_sigma
  | eapply TE_path | eapply TE_glue | eapply TE_glue_face | eapply TE_absurd
  | eapply TE_split | eapply TE_El | eapply TE_El_U | eapply TE_El_bool
  | eapply TE_El_s1 | eapply TE_El_pi | eapply TE_El_sigma
  | eapply TE_El_path | eapply TE_El_glue | eapply TE_El_lift
  | eapply TE_sum | eapply TE_id | eapply TE_El_nat | eapply TE_El_empty
  | eapply TE_El_unit | eapply TE_El_sum | eapply TE_El_id
  | eapply Typing.E_refl | eapply E_sym | eapply E_trans | eapply E_conv
  | eapply E_if | eapply E_lam | eapply E_app | eapply E_pair | eapply E_fst
  | eapply E_snd | eapply E_plam | eapply E_papp | eapply E_com
  | eapply E_split | eapply E_glue | eapply E_unglue | eapply E_cpi
  | eapply E_csigma | eapply E_cpath | eapply E_cglue | eapply E_cglue_face
  | eapply E_clift | eapply E_succ | eapply E_natrec | eapply E_emptyrec
  | eapply E_inl | eapply E_inr | eapply E_sumrec | eapply E_idpair
  | eapply E_idJ | eapply E_csum | eapply E_cid | eapply E_if_true
  | eapply E_if_false | eapply E_natrec_zero | eapply E_natrec_succ
  | eapply E_unit_eta | eapply E_sumrec_inl | eapply E_sumrec_inr
  | eapply E_idJ_pair | eapply E_app_beta | eapply E_lam_eta
  | eapply E_fst_beta | eapply E_snd_beta | eapply E_pair_eta
  | eapply E_path_beta | eapply E_path_eta | eapply E_papp0 | eapply E_papp1
  | eapply E_glue_face | eapply E_unglue_face | eapply E_unglue_beta
  | eapply E_glue_eta | eapply E_com_refl | eapply E_com_tube
  | eapply E_com_true | eapply E_com_false | eapply E_com_zero
  | eapply E_com_succ | eapply E_com_inl | eapply E_com_inr
  | eapply E_com_id | eapply E_com_pi | eapply E_com_sigma
  | eapply E_com_path | eapply E_com_glue | eapply E_com_U | eapply E_loop
  | eapply E_s1ind | eapply E_loop_end | eapply E_s1ind_base
  | eapply E_s1ind_loop | eapply E_s1ind_com | eapply E_lift_U
  | eapply E_lift_bool | eapply E_lift_s1 | eapply E_lift_pi
  | eapply E_lift_sigma | eapply E_lift_path | eapply E_lift_glue
  | eapply E_lift_nat | eapply E_lift_empty | eapply E_lift_unit
  | eapply E_lift_sum | eapply E_lift_id | eapply Typing.E_absurd
  | eapply E_split_l | eapply E_split_r | eapply E_split_eta ]; rnorm; eauto 12 with ren.
Qed.

(** * Weakening by a term variable *)

Corollary wf_ty_weaken phi Gamma A B :
  wf_ty phi Gamma A -> wf_ctx phi (B :: Gamma) ->
  wf_ty phi (B :: Gamma) (ty_ren S A).
Proof.
  intros H HB; exact (proj1 (proj2 judg_ren) _ _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.

Corollary has_ty_weaken phi Gamma t A B :
  has_ty phi Gamma t A -> wf_ctx phi (B :: Gamma) ->
  has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A).
Proof.
  intros H HB.
  exact (proj1 (proj2 (proj2 judg_ren)) _ _ _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.

(** * Renaming, one judgment at a time *)

Corollary wf_ty_ren phi Gamma Delta xi A :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> wf_ty phi Gamma A ->
  wf_ty phi Delta (ty_ren xi A).
Proof. intros Hxi HD H; exact (proj1 (proj2 judg_ren) _ _ _ H _ _ Hxi HD). Qed.

Corollary has_ty_ren phi Gamma Delta xi t A :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> has_ty phi Gamma t A ->
  has_ty phi Delta (tm_ren xi t) (ty_ren xi A).
Proof. intros Hxi HD H; exact (proj1 (proj2 (proj2 judg_ren)) _ _ _ _ H _ _ Hxi HD). Qed.

Corollary ty_eq_ren phi Gamma Delta xi A B :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> ty_eq phi Gamma A B ->
  ty_eq phi Delta (ty_ren xi A) (ty_ren xi B).
Proof.
  intros Hxi HD H; exact (proj1 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ H _ _ Hxi HD).
Qed.

Corollary tm_eq_ren phi Gamma Delta xi t u A :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> tm_eq phi Gamma t u A ->
  tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A).
Proof.
  intros Hxi HD H; exact (proj2 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ _ H _ _ Hxi HD).
Qed.

(** * Contexts and weakening *)

Lemma judg_wf_ctx :
  (forall phi Gamma, wf_ctx phi Gamma -> wf_ctx phi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> wf_ctx phi Gamma) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> wf_ctx phi Gamma) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> wf_ctx phi Gamma).
Proof. apply judg_mut; intros; auto using C_nil, C_cons. Qed.

Corollary wf_ty_wf_ctx phi Gamma A : wf_ty phi Gamma A -> wf_ctx phi Gamma.
Proof. apply judg_wf_ctx. Qed.

Lemma ty_eq_weaken phi Gamma A B C :
  wf_ctx phi (C :: Gamma) -> ty_eq phi Gamma A B ->
  ty_eq phi (C :: Gamma) (ty_ren S A) (ty_ren S B).
Proof. intros HC H; exact (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift _ _) HC H). Qed.

Lemma ty_eq_dshift phi Gamma A B :
  ty_eq phi Gamma A B ->
  ty_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) (ty_dshift B).
Proof. intros H; exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H dshift). Qed.

Lemma in_ctx_wf phi Gamma n A : wf_ctx phi Gamma -> in_ctx Gamma n A -> wf_ty phi Gamma A.
Proof.
  intros HG Hn; induction Hn as [Gamma A | Gamma A B n Hn IH];
    inversion HG; subst; apply wf_ty_weaken; auto.
Qed.
