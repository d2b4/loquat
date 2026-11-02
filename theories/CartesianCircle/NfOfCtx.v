(** Conversion of the context of C3's normal forms as a relation
    (NfOf.v): a derivation in one context is one in any well-formed
    context giving each variable its type, so in particular in a
    context whose last type is converted ([nf_of_binder],
    [nfty_of_binder]). Uniqueness needs it at Π and Σ, whose second
    derivation's body is in a context with a binder's type only equal
    to the first's. Part (d6a) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's NfOfCtx.v (CartesianGlue),
    with the circle's normal forms, by the substitution lemma of C3's
    judgments (Substitution.v) at the identity substitution of
    variables.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NfOf, CartesianCircle.Renaming, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export NfOf.
From Loquat.CartesianCircle Require Import Renaming.
Import ListNotations.

(** * Conversion of the context *)

(** [ctx_sub Γ Γ']: each variable of [Γ] has its type in [Γ']. *)
Definition ctx_sub (Gamma Gamma' : list ty) : Prop :=
  wf_ctx [] Gamma' /\ subst_ok [] var Gamma Gamma'.

Section Transport.

Variables (Gamma Gamma' : list ty).
Hypothesis (H : ctx_sub Gamma Gamma').

Lemma ctx_sub_wf_ty A : wf_ty [] Gamma A -> wf_ty [] Gamma' A.
Proof.
  intros HA; pose proof (proj1 (proj2 judg_subst) _ _ _ HA _ _ (proj2 H) (proj1 H)) as HA'.
  now rewrite ty_subst_id in HA'.
Qed.

Lemma ctx_sub_has_ty t A : has_ty [] Gamma t A -> has_ty [] Gamma' t A.
Proof.
  intros Ht; pose proof (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ Ht _ _ (proj2 H) (proj1 H))
    as Ht'.
  now rewrite tm_subst_id, ty_subst_id in Ht'.
Qed.

Lemma ctx_sub_ty_eq A B : ty_eq [] Gamma A B -> ty_eq [] Gamma' A B.
Proof.
  intros E; pose proof (proj1 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ E _ _ (proj2 H)
    (proj1 H)) as E'.
  now rewrite !ty_subst_id in E'.
Qed.

Lemma ctx_sub_tm_eq t u A : tm_eq [] Gamma t u A -> tm_eq [] Gamma' t u A.
Proof.
  intros E; pose proof (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ E _ _ (proj2 H)
    (proj1 H)) as E'.
  now rewrite !tm_subst_id, ty_subst_id in E'.
Qed.

Lemma ctx_sub_cons A : wf_ty [] Gamma' A -> ctx_sub (A :: Gamma) (A :: Gamma').
Proof.
  intros HA; pose proof (C_cons _ _ _ (proj1 H) HA) as HG; split; [exact HG |].
  intros n B Hn; rewrite ty_subst_id; inversion Hn as [? ? | ? B' ? m Hm]; subst.
  - apply T_var; [exact HG | apply in_here].
  - pose proof (proj2 H m B' Hm) as Hv; rewrite ty_subst_id in Hv.
    exact (has_ty_weaken _ _ _ _ _ Hv HG).
Qed.

Lemma ctx_sub_dshift : ctx_sub (dshift_ctx Gamma) (dshift_ctx Gamma').
Proof.
  split; [exact (wf_ctx_dshift _ _ (proj1 H)) |].
  intros n B Hn; rewrite ty_subst_id; apply in_ctx_dshift_inv in Hn as (A & HA & ->).
  pose proof (proj2 H n A HA) as Hv; rewrite ty_subst_id in Hv.
  exact (has_ty_dshift _ _ _ _ Hv).
Qed.

Lemma ctx_sub_dctx sigma : ctx_sub (dctx sigma Gamma) (dctx sigma Gamma').
Proof.
  split; [exact (wf_ctx_dsubst _ _ (proj1 H)) |].
  intros n B Hn; rewrite ty_subst_id; apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
  pose proof (proj2 H n A HA) as Hv; rewrite ty_subst_id in Hv.
  exact (has_ty_dsubst _ _ _ _ Hv).
Qed.

End Transport.

Lemma ctx_sub_binder Gamma A A' :
  wf_ctx [] Gamma -> wf_ty [] Gamma A' -> ty_eq [] Gamma A' A -> ctx_sub (A :: Gamma) (A' :: Gamma).
Proof.
  intros HG HA' E; split; [exact (C_cons _ _ _ HG HA') |].
  exact (subst_ok_conv _ _ _ _ HG HA' E).
Qed.

Theorem nf_of_ctx_all :
  (forall Gamma u e A, ne_of Gamma u e A ->
     forall Gamma', ctx_sub Gamma Gamma' -> ne_of Gamma' u e A) /\
  (forall Gamma A u t, nf_of Gamma A u t ->
     forall Gamma', ctx_sub Gamma Gamma' -> nf_of Gamma' A u t) /\
  (forall Gamma C C', nfty_of Gamma C C' ->
     forall Gamma', ctx_sub Gamma Gamma' -> nfty_of Gamma' C C') /\
  (forall Gamma T u k th es s, nfsys_of Gamma T u k th es s ->
     forall Gamma', ctx_sub Gamma Gamma' -> nfsys_of Gamma' T u k th es s) /\
  (forall Gamma T es S', nftysys_of Gamma T es S' ->
     forall Gamma', ctx_sub Gamma Gamma' -> nftysys_of Gamma' T es S').
Proof.
  apply nf_of_all_mut; intros;
    try (econstructor; solve [eauto using ctx_sub_has_ty, ctx_sub_tm_eq, ctx_sub_ty_eq,
      ctx_sub_dshift, ctx_sub_dctx, ctx_sub_wf_ty]).
  - apply no_if; [apply H, ctx_sub_cons; [exact H3 | apply W_bool, (proj1 H3)] | auto ..].
  - apply no_s1ind; [eauto using ctx_sub_has_ty | apply H, ctx_sub_cons; [exact H3 |]
      | auto | auto | eauto using ctx_sub_dshift].
    apply W_s1, (proj1 H3).
  - pose proof (ctx_sub_has_ty _ _ H0 _ _ h) as h'.
    apply nf_lam; [exact h' | apply H, ctx_sub_cons; [exact H0 |]].
    exact (proj1 (wf_pi_inv _ _ _ _ (has_ty_wf_ty _ _ _ _ h'))).
  - apply nt_bool, (proj1 H).
  - apply nt_s1, (proj1 H).
  - apply nt_pi; [auto |]; apply H0, ctx_sub_cons; [exact H1 | exact (nfty_of_wf _ _ _ (H _ H1))].
  - apply nt_sigma; [auto |]; apply H0, ctx_sub_cons;
      [exact H1 | exact (nfty_of_wf _ _ _ (H _ H1))].
Qed.

(** A binder's type converted. *)
Corollary nf_of_binder Gamma A A' B u t :
  wf_ty [] Gamma A' -> ty_eq [] Gamma A' A ->
  nf_of (A :: Gamma) B u t -> nf_of (A' :: Gamma) B u t.
Proof.
  intros HA' E H; apply (proj1 (proj2 nf_of_ctx_all) _ _ _ _ H).
  exact (ctx_sub_binder _ _ _ (wf_ty_wf_ctx _ _ _ HA') HA' E).
Qed.

Corollary nfty_of_binder Gamma A A' B B' :
  wf_ty [] Gamma A' -> ty_eq [] Gamma A' A ->
  nfty_of (A :: Gamma) B B' -> nfty_of (A' :: Gamma) B B'.
Proof.
  intros HA' E H; apply (proj1 (proj2 (proj2 nf_of_ctx_all)) _ _ _ H).
  exact (ctx_sub_binder _ _ _ (wf_ty_wf_ctx _ _ _ HA') HA' E).
Qed.
