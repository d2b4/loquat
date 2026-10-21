(** Substitutions of terms whose values are computable, for the
    fundamental lemma of open terms of C1b: they are stable under
    substitution of dimensions, extend under the binder of [if]'s
    motive and by a computable boolean, and a judgment holds of its
    image under an instance of dimensions that satisfies its
    cofibrations followed by a well-typed substitution.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, the definition of [Γ ⊨ J] before
    Theorem 4.3 (pp. 16–17), which quantifies over substitutions [σ]
    with [I ⊩ σ : Γ]; and CartesianPaths' Fundamental.v, whose instances of
    dimensions satisfying the cofibrations these extend by a
    substitution of terms (Substitution.v).

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.Reflection, CartesianPaths.CtxConv,
    CartesianPaths.Fundamental, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export Reflection CtxConv.
From Loquat.CartesianPaths Require Export Fundamental.
Import ListNotations.

(** * Computable substitutions *)

(** [osub τ Γ Δ]: [τ] sends each variable of [Γ] to a computable term
    of its type's image in [Δ]. *)
Definition osub (tau : nat -> tm) (Gamma Delta : list ty) : Prop :=
  wf_ctx [] Delta /\
  forall n A, in_ctx Gamma n A -> ocomp Delta (ty_subst tau A) (tau n).

Lemma osub_ok tau Gamma Delta : osub tau Gamma Delta -> subst_ok [] tau Gamma Delta.
Proof. intros [_ H] n A Hn; exact (ocomp_typed _ _ _ (H n A Hn)). Qed.

Lemma osub_dsubst sigma tau Gamma Delta :
  osub tau Gamma Delta ->
  osub (fun n => tm_dsubst sigma (tau n)) (dctx sigma Gamma) (dctx sigma Delta).
Proof.
  intros [HD H]; split; [exact (wf_ctx_dsubst sigma _ HD) |]; intros n B Hn.
  apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
  rewrite <- ty_dsubst_subst; exact (ocomp_dsubst sigma _ _ _ (H n A HA)).
Qed.

Lemma osub_dlift tau Gamma Delta :
  osub tau Gamma Delta -> osub (dlift tau) (dshift_ctx Gamma) (dshift_ctx Delta).
Proof. apply osub_dsubst. Qed.

Lemma osub_up tau Gamma Delta :
  osub tau Gamma Delta -> osub (up tau) (TBool :: Gamma) (TBool :: Delta).
Proof.
  intros [HD H]; assert (HD' : wf_ctx [] (TBool :: Delta)) by now apply wf_ctx_cons_bool.
  split; [exact HD' |]; intros n A Hn; inversion Hn; subst.
  - apply reflect_var; [exact HD' | apply T_var; [exact HD' | constructor]].
  - rewrite ty_subst_up_shift; apply ocomp_weaken; [exact HD' | now apply H].
Qed.

Lemma osub_scons tau Gamma Delta u :
  osub tau Gamma Delta -> ocomp Delta TBool u -> osub (scons u tau) (TBool :: Gamma) Delta.
Proof.
  intros [HD H] Hu; split; [exact HD |]; intros n A Hn; inversion Hn; subst.
  - exact Hu.
  - rewrite ty_subst_ren; simpl; erewrite ty_subst_ext; [now apply H | reflexivity].
Qed.

(** * Judgments at an instance and a typed substitution *)

(** Only the typing of the substitution is used, so that the gluing
    of NbE's soundness (GluingSemantic.v) uses these too. *)
Section Instances.

Variables (phi : list cof) (Gamma : list ty) (rho : nat -> dim) (tau : nat -> tm)
  (Delta : list ty).
Hypotheses (Hs : sat rho phi) (Hok : subst_ok [] tau (dctx rho Gamma) Delta)
  (HD : wf_ctx [] Delta).

Lemma wf_ty_os A :
  wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)).
Proof.
  intros H; exact (proj1 (proj2 judg_subst) _ _ _ (wf_ty_inst _ _ _ _ H Hs) _ _
                     Hok HD).
Qed.

Lemma has_ty_os t A :
  has_ty phi Gamma t A ->
  has_ty [] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)).
Proof.
  intros H; exact (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ (has_ty_inst _ _ _ _ _ H Hs) _ _
                     Hok HD).
Qed.

Lemma ty_eq_os A B :
  ty_eq phi Gamma A B ->
  ty_eq [] Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst tau (ty_dsubst rho B)).
Proof.
  intros H; exact (proj1 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _
                     (ty_eq_inst _ _ _ _ _ H Hs) _ _ Hok HD).
Qed.

Lemma tm_eq_os t u A :
  tm_eq phi Gamma t u A ->
  tm_eq [] Delta (tm_subst tau (tm_dsubst rho t)) (tm_subst tau (tm_dsubst rho u))
    (ty_subst tau (ty_dsubst rho A)).
Proof.
  intros H.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H rho) as H1.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ H1 _ (sat_le _ _ Hs)) as H2.
  exact (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ H2 _ _
           Hok HD).
Qed.

End Instances.
