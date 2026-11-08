(** Stability of the judgments of C5 under the substitution of terms
    for term variables: a judgment made in [Γ] holds of its image under
    any substitution that sends each variable of [Γ] to a term of the
    image of its type in a well-formed [Δ]. The paper's [J[a/x]] is an
    instance.

    Source: Written here, following the admissible substitution of terms
    of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.6, p.
    441; C4's [Substitution.v] (CartesianUniverses), with the rules of
    the new types.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export Renaming.

(** [subst_ok φ τ Γ Δ]: [τ] sends each variable of [Γ] to a term of
    [Δ] of the image of its type. *)
Definition subst_ok (phi : list cof) (tau : nat -> tm) (Gamma Delta : list ty)
  : Prop :=
  forall n A, in_ctx Gamma n A -> has_ty phi Delta (tau n) (ty_subst tau A).

Lemma subst_ok_in phi tau Gamma Delta n A :
  subst_ok phi tau Gamma Delta -> in_ctx Gamma n A ->
  has_ty phi Delta (tau n) (ty_subst tau A).
Proof. intros H; apply H. Qed.

Lemma subst_ok_up_bool phi tau Gamma Delta :
  subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  subst_ok phi (up tau) (TBool :: Gamma) (TBool :: Delta).
Proof.
  intros H HD n A Hn; inversion Hn; subst.
  - apply T_var; [now apply wf_ctx_cons_bool | apply (in_here _ TBool)].
  - rewrite ty_subst_up_shift; unfold up; simpl.
    apply has_ty_weaken; [now apply H | now apply wf_ctx_cons_bool].
Qed.

Lemma subst_ok_up_s1 phi tau Gamma Delta :
  subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  subst_ok phi (up tau) (TS1 :: Gamma) (TS1 :: Delta).
Proof.
  intros H HD n A Hn; inversion Hn; subst.
  - apply T_var; [now apply wf_ctx_cons_s1 | apply (in_here _ TS1)].
  - rewrite ty_subst_up_shift; unfold up; simpl.
    apply has_ty_weaken; [now apply H | now apply wf_ctx_cons_s1].
Qed.

Lemma subst_ok_up phi tau Gamma Delta B :
  subst_ok phi tau Gamma Delta -> wf_ctx phi (ty_subst tau B :: Delta) ->
  subst_ok phi (up tau) (B :: Gamma) (ty_subst tau B :: Delta).
Proof.
  intros H HD n A Hn; inversion Hn; subst; rewrite ty_subst_up_shift.
  - apply T_var; [exact HD | apply in_here].
  - unfold up; simpl; apply has_ty_weaken; [now apply H | exact HD].
Qed.

Lemma subst_ok_up_El phi tau Gamma Delta a :
  subst_ok phi tau Gamma Delta -> wf_ctx phi (TEl (tm_subst tau a) :: Delta) ->
  subst_ok phi (up tau) (TEl a :: Gamma) (TEl (tm_subst tau a) :: Delta).
Proof. apply (subst_ok_up phi tau Gamma Delta (TEl a)). Qed.

Lemma subst_ok_up_nat phi tau Gamma Delta :
  subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  subst_ok phi (up tau) (TNat :: Gamma) (TNat :: Delta).
Proof.
  intros H HD; apply (subst_ok_up phi tau Gamma Delta TNat H).
  now apply wf_ctx_cons_nat.
Qed.

Lemma subst_ok_up_empty phi tau Gamma Delta :
  subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  subst_ok phi (up tau) (TEmpty :: Gamma) (TEmpty :: Delta).
Proof.
  intros H HD; apply (subst_ok_up phi tau Gamma Delta TEmpty H).
  now apply wf_ctx_cons_empty.
Qed.

(** The two binders of the step of [natrec]. *)
Lemma subst_ok_up_step phi tau Gamma Delta C :
  subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
  wf_ty phi (TNat :: Delta) (ty_subst (up tau) C) ->
  subst_ok phi (up (up tau)) (C :: TNat :: Gamma)
    (ty_subst (up tau) C :: TNat :: Delta).
Proof.
  intros H HD HC; apply (subst_ok_up phi (up tau) (TNat :: Gamma) (TNat :: Delta) C).
  - now apply subst_ok_up_nat.
  - apply C_cons; [now apply wf_ctx_cons_nat | exact HC].
Qed.

Lemma subst_ok_up_sum phi tau Gamma Delta A B :
  subst_ok phi tau Gamma Delta ->
  wf_ctx phi (TSum (ty_subst tau A) (ty_subst tau B) :: Delta) ->
  subst_ok phi (up tau) (TSum A B :: Gamma)
    (TSum (ty_subst tau A) (ty_subst tau B) :: Delta).
Proof. apply (subst_ok_up phi tau Gamma Delta (TSum A B)). Qed.

Lemma subst_ok_up_singleton phi tau Gamma Delta A a :
  subst_ok phi tau Gamma Delta ->
  wf_ctx phi (singleton (ty_subst tau A) (tm_subst tau a) :: Delta) ->
  subst_ok phi (up tau) (singleton A a :: Gamma)
    (singleton (ty_subst tau A) (tm_subst tau a) :: Delta).
Proof. rewrite <- ty_subst_singleton; apply subst_ok_up. Qed.

Lemma subst_ok_dshift phi tau Gamma Delta :
  subst_ok phi tau Gamma Delta ->
  subst_ok (cshift_ctx phi) (dlift tau) (dshift_ctx Gamma) (dshift_ctx Delta).
Proof.
  intros H n B Hn; apply in_ctx_dshift_inv in Hn; destruct Hn as [A [HA ->]].
  rewrite ty_subst_dshift; apply has_ty_dshift, H, HA.
Qed.

Lemma subst_ok_cof phi a tau Gamma Delta :
  subst_ok phi tau Gamma Delta -> subst_ok (a :: phi) tau Gamma Delta.
Proof. intros H n A Hn; apply has_ty_cof_weaken, H, Hn. Qed.

#[local] Hint Resolve subst_ok_in subst_ok_up subst_ok_up_bool subst_ok_up_s1
  subst_ok_up_El subst_ok_up_nat subst_ok_up_empty subst_ok_up_step subst_ok_up_sum
  subst_ok_up_singleton subst_ok_dshift subst_ok_cof wf_ctx_cons_bool
  wf_ctx_cons_s1 wf_ctx_cons_El wf_ctx_cons_nat wf_ctx_cons_empty wf_ctx_cons_sum
  wf_ctx_cof_weaken wf_ctx_dshift C_cons : subst.

(** The motive of [s1ind] under the binder of a dimension, at the
    form [ty_subst_dshift] rewrites. *)
Lemma ty_subst_up_dlift tau A :
  ty_subst (up (dlift tau)) A = ty_subst (dlift (up tau)) A.
Proof. apply ty_subst_ext, up_dlift. Qed.

#[local] Hint Rewrite ty_subst_subst1 tm_subst_subst1 ty_subst_dsubst1
  tm_subst_dsubst1 ty_subst_dshift tm_subst_dshift tm_subst_up_shift
  tm_subst_com_pi tm_subst_com_sigma tm_subst_com_path tm_subst_com_glue
  tm_subst_s1ind_com tm_subst_com_u ty_subst_up_dlift ty_subst_equiv
  tm_subst_trefl tm_subst_idJ_pair tm_subst_com_id ty_subst_singleton
  tm_subst_natrec_succ : snorm.

(** As in [Renaming.v], the premises under the binders of [natrec] and
    [sumrec] go back to the form of the induction hypothesis. *)
#[local] Hint Rewrite <- ty_subst_natrec_step ty_subst_sumrec_inl
  ty_subst_sumrec_inr : snorm.

Ltac snorm := repeat progress (cbn [ty_subst tm_subst] in *;
  autorewrite with snorm in *).

(** Instantiate every induction hypothesis at [τ] and [Δ], under the
    binder of [bool] of [if] at [up τ], and under a binder of a
    dimension at [dlift τ] and the weakened [Δ]; keep it whole, as
    [kept] of [Renaming.v], for the other binders of terms. *)
Ltac sprep tau Delta :=
  repeat match goal with
  | IH : forall (s : nat -> tm) (D : list ty), _ |- _ =>
      let T := type of IH in
      generalize (IH tau Delta) (IH (up tau) (TBool :: Delta))
        (IH (dlift tau) (dshift_ctx Delta)); change (kept T) in IH
  end; intros; unfold kept in *; snorm.

Theorem judg_subst :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall tau Delta,
     subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
     wf_ty phi Delta (ty_subst tau A)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall tau Delta,
     subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
     has_ty phi Delta (tm_subst tau t) (ty_subst tau A)) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> forall tau Delta,
     subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
     ty_eq phi Delta (ty_subst tau A) (ty_subst tau B)) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall tau Delta,
     subst_ok phi tau Gamma Delta -> wf_ctx phi Delta ->
     tm_eq phi Delta (tm_subst tau t) (tm_subst tau u) (ty_subst tau A)).
Proof.
  apply judg_mut; intros; try exact I; sprep tau Delta; [> eapply W_bool | eapply W_pi | eapply W_sigma | eapply W_path
  | eapply W_glue | eapply W_s1 | eapply W_U | eapply W_El | eapply W_nat
  | eapply W_empty | eapply W_unit | eapply W_sum | eapply W_id | idtac
  | eapply T_true | eapply T_false | eapply T_if | eapply T_lam
  | eapply T_app | eapply T_pair | eapply T_fst | eapply T_snd
  | eapply T_plam | eapply T_papp | eapply T_com | eapply T_glue
  | eapply T_unglue | eapply T_base | eapply T_loop | eapply T_s1ind
  | eapply T_abort | eapply T_split | eapply T_conv | eapply T_cU
  | eapply T_cbool | eapply T_cs1 | eapply T_cpi | eapply T_csigma
  | eapply T_cpath | eapply T_cglue | eapply T_clift | eapply T_zero
  | eapply T_succ | eapply T_natrec | eapply T_emptyrec | eapply T_star
  | eapply T_inl | eapply T_inr | eapply T_sumrec | eapply T_idpair
  | eapply T_idJ | eapply T_cnat | eapply T_cempty | eapply T_cunit
  | eapply T_csum | eapply T_cid | eapply TE_refl | eapply TE_sym
  | eapply TE_trans | eapply TE_pi | eapply TE_sigma | eapply TE_path
  | eapply TE_glue | eapply TE_glue_face | eapply TE_absurd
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
  | eapply E_split_l | eapply E_split_r | eapply E_split_eta ]; snorm; eauto 12 with subst.
Qed.

(** * Substitution of one term *)

Lemma subst_ok_one phi Gamma u B :
  wf_ctx phi Gamma -> has_ty phi Gamma u B ->
  subst_ok phi (scons u var) (B :: Gamma) Gamma.
Proof.
  intros HG Hu n A Hn; inversion Hn; subst; simpl;
    rewrite ty_subst_ren, (ty_subst_ext _ _ var), ty_subst_id by reflexivity;
    [exact Hu | now apply T_var].
Qed.

Corollary has_ty_subst1 phi Gamma t A u B :
  wf_ctx phi Gamma -> has_ty phi (B :: Gamma) t A -> has_ty phi Gamma u B ->
  has_ty phi Gamma (tm_subst (scons u var) t) (ty_subst1 u A).
Proof.
  intros HG Ht Hu.
  exact (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ Ht _ _
    (subst_ok_one _ _ _ _ HG Hu) HG).
Qed.
