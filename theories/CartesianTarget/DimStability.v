(** Stability of the judgments of C5 under the substitution of
    dimension terms for dimension variables: a judgment made in
    dimension context [Ψ] holds of its image under any substitution [σ],
    in the image of its contexts. Weakening by a dimension and the
    paper's [J⟨r/x⟩] are instances.

    Source: Written here, following the admissible weakening, exchange
    and substitution for the dimension context of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.3, p. 436; C4's
    [DimStability.v] (CartesianUniverses), with the rules of the new
    types.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Export CofEquality.
From Loquat.CartesianTarget Require Export Induction TypingLaws.
Import ListNotations.

(** Normal forms in which the images of hypotheses and goals meet. *)
#[export] Hint Rewrite ty_dsubst_dsubst1 tm_dsubst_dsubst1 ty_dsubst_subst1
  tm_dsubst_subst1 ty_dsubst_ren tm_dsubst_ren tm_dsubst_up_shift
  tm_dsubst_com_pi tm_dsubst_com_sigma tm_dsubst_com_path tm_dsubst_com_glue
  tm_dsubst_s1ind_com tm_dsubst_com_u ty_dsubst_equiv ty_dsubst_up_shift csubst_up_shift
  dsubst_up_shift cshift_ctx_dsubst dshift_ctx_dsubst dup_0 tm_dsubst_trefl
  tm_dsubst_idJ_pair tm_dsubst_com_id ty_dsubst_natrec_step ty_dsubst_sumrec_inl
  ty_dsubst_sumrec_inr ty_dsubst_singleton tm_dsubst_natrec_succ : dnorm.

Ltac dnorm := repeat progress (cbn [map ty_dsubst tm_dsubst csubst dsubst] in *;
  autorewrite with dnorm in *).

(** Instantiate every hypothesis at [σ], and those under a binder of a
    dimension at [dup σ]. *)
Ltac dprep sigma :=
  repeat match goal with
  | IH : forall s : nat -> dim, _ |- _ =>
      generalize (IH sigma) (IH (dup sigma)); clear IH
  | H : entails _ _ |- _ => generalize (entails_subst _ _ H sigma); clear H
  | H : cof_eq _ _ _ |- _ => generalize (cof_eq_subst _ _ _ sigma H); clear H
  end; intros; dnorm.

Theorem judg_dsubst :
  (forall phi Gamma, wf_ctx phi Gamma -> forall sigma,
     wf_ctx (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall sigma,
     wf_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
       (ty_dsubst sigma A)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall sigma,
     has_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
       (tm_dsubst sigma t) (ty_dsubst sigma A)) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> forall sigma,
     ty_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
       (ty_dsubst sigma A) (ty_dsubst sigma B)) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall sigma,
     tm_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma)
       (tm_dsubst sigma t) (tm_dsubst sigma u) (ty_dsubst sigma A)).
Proof.
  apply judg_mut; intros; dprep sigma; [> eapply C_nil | eapply C_cons | eapply W_bool | eapply W_pi
  | eapply W_sigma | eapply W_path | eapply W_glue | eapply W_s1
  | eapply W_U | eapply W_El | eapply W_nat | eapply W_empty | eapply W_unit
  | eapply W_sum | eapply W_id | eapply T_var | eapply T_true
  | eapply T_false | eapply T_if | eapply T_lam | eapply T_app
  | eapply T_pair | eapply T_fst | eapply T_snd | eapply T_plam
  | eapply T_papp | eapply T_com | eapply T_glue | eapply T_unglue
  | eapply T_base | eapply T_loop | eapply T_s1ind | eapply T_abort
  | eapply T_split | eapply T_conv | eapply T_cU | eapply T_cbool
  | eapply T_cs1 | eapply T_cpi | eapply T_csigma | eapply T_cpath
  | eapply T_cglue | eapply T_clift | eapply T_zero | eapply T_succ
  | eapply T_natrec | eapply T_emptyrec | eapply T_star | eapply T_inl
  | eapply T_inr | eapply T_sumrec | eapply T_idpair | eapply T_idJ
  | eapply T_cnat | eapply T_cempty | eapply T_cunit | eapply T_csum
  | eapply T_cid | eapply TE_refl | eapply TE_sym | eapply TE_trans
  | eapply TE_pi | eapply TE_sigma | eapply TE_path | eapply TE_glue
  | eapply TE_glue_face | eapply TE_absurd | eapply TE_split | eapply TE_El
  | eapply TE_El_U | eapply TE_El_bool | eapply TE_El_s1 | eapply TE_El_pi
  | eapply TE_El_sigma | eapply TE_El_path | eapply TE_El_glue
  | eapply TE_El_lift | eapply TE_sum | eapply TE_id | eapply TE_El_nat
  | eapply TE_El_empty | eapply TE_El_unit | eapply TE_El_sum
  | eapply TE_El_id | eapply Typing.E_refl | eapply E_sym | eapply E_trans
  | eapply E_conv | eapply E_if | eapply E_lam | eapply E_app
  | eapply E_pair | eapply E_fst | eapply E_snd | eapply E_plam
  | eapply E_papp | eapply E_com | eapply E_split | eapply E_glue
  | eapply E_unglue | eapply E_cpi | eapply E_csigma | eapply E_cpath
  | eapply E_cglue | eapply E_cglue_face | eapply E_clift | eapply E_succ
  | eapply E_natrec | eapply E_emptyrec | eapply E_inl | eapply E_inr
  | eapply E_sumrec | eapply E_idpair | eapply E_idJ | eapply E_csum
  | eapply E_cid | eapply E_if_true | eapply E_if_false
  | eapply E_natrec_zero | eapply E_natrec_succ | eapply E_unit_eta
  | eapply E_sumrec_inl | eapply E_sumrec_inr | eapply E_idJ_pair
  | eapply E_app_beta | eapply E_lam_eta | eapply E_fst_beta
  | eapply E_snd_beta | eapply E_pair_eta | eapply E_path_beta
  | eapply E_path_eta | eapply E_papp0 | eapply E_papp1 | eapply E_glue_face
  | eapply E_unglue_face | eapply E_unglue_beta | eapply E_glue_eta
  | eapply E_com_refl | eapply E_com_tube | eapply E_com_true
  | eapply E_com_false | eapply E_com_zero | eapply E_com_succ
  | eapply E_com_inl | eapply E_com_inr | eapply E_com_id | eapply E_com_pi
  | eapply E_com_sigma | eapply E_com_path | eapply E_com_glue
  | eapply E_com_U | eapply E_loop | eapply E_s1ind | eapply E_loop_end
  | eapply E_s1ind_base | eapply E_s1ind_loop | eapply E_s1ind_com
  | eapply E_lift_U | eapply E_lift_bool | eapply E_lift_s1
  | eapply E_lift_pi | eapply E_lift_sigma | eapply E_lift_path
  | eapply E_lift_glue | eapply E_lift_nat | eapply E_lift_empty
  | eapply E_lift_unit | eapply E_lift_sum | eapply E_lift_id
  | eapply Typing.E_absurd | eapply E_split_l | eapply E_split_r
  | eapply E_split_eta ];
    dnorm; eauto using in_ctx_dsubst.
Qed.

(** * Weakening by a dimension *)

Corollary wf_ctx_dshift phi Gamma :
  wf_ctx phi Gamma -> wf_ctx (cshift_ctx phi) (dshift_ctx Gamma).
Proof. intros H; exact (proj1 judg_dsubst _ _ H dshift). Qed.

Corollary wf_ty_dshift phi Gamma A :
  wf_ty phi Gamma A -> wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A).
Proof. intros H; exact (proj1 (proj2 judg_dsubst) _ _ _ H dshift). Qed.

Corollary has_ty_dshift phi Gamma t A :
  has_ty phi Gamma t A ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) (tm_dshift t) (ty_dshift A).
Proof. intros H; exact (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H dshift). Qed.

(** * Substitution of one dimension term *)

Corollary has_ty_dsubst1 phi Gamma t A r :
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  has_ty phi Gamma (tm_dsubst1 r t) (ty_dsubst1 r A).
Proof.
  intros H; pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H
    (dscons r dvar)) as H'.
  now rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H'.
Qed.

Corollary tm_eq_dsubst1 phi Gamma t u A r :
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) t u A ->
  tm_eq phi Gamma (tm_dsubst1 r t) (tm_dsubst1 r u) (ty_dsubst1 r A).
Proof.
  intros H; pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H
    (dscons r dvar)) as H'.
  now rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H'.
Qed.

Corollary wf_ty_dsubst1 phi Gamma A r :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  wf_ty phi Gamma (ty_dsubst1 r A).
Proof.
  intros H; pose proof (proj1 (proj2 judg_dsubst) _ _ _ H (dscons r dvar)) as H'.
  now rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H'.
Qed.

Corollary ty_eq_dsubst1 phi Gamma A B r :
  ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A B ->
  ty_eq phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r B).
Proof.
  intros H; pose proof (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H
    (dscons r dvar)) as H'.
  now rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H'.
Qed.

(** * Without cofibration hypotheses *)

(** The instances that the computability predicates for open terms
    use, whose judgments have no cofibration hypotheses. *)
Corollary wf_ctx_dsubst sigma Gamma :
  wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma).
Proof. intros H; exact (proj1 judg_dsubst _ _ H sigma). Qed.

Corollary wf_ty_dsubst sigma Gamma A :
  wf_ty [] Gamma A -> wf_ty [] (dctx sigma Gamma) (ty_dsubst sigma A).
Proof. intros H; exact (proj1 (proj2 judg_dsubst) _ _ _ H sigma). Qed.

Corollary has_ty_dsubst sigma Gamma t A :
  has_ty [] Gamma t A ->
  has_ty [] (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
Proof. intros H; exact (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H sigma). Qed.

Corollary ty_eq_dsubst sigma Gamma A B :
  ty_eq [] Gamma A B ->
  ty_eq [] (dctx sigma Gamma) (ty_dsubst sigma A) (ty_dsubst sigma B).
Proof. intros H; exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H sigma). Qed.

Corollary tm_eq_dsubst sigma Gamma t u A :
  tm_eq [] Gamma t u A ->
  tm_eq [] (dctx sigma Gamma) (tm_dsubst sigma t) (tm_dsubst sigma u)
    (ty_dsubst sigma A).
Proof.
  intros H; exact (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H sigma).
Qed.
