(** Substitutions of terms whose values are computable, for the
    fundamental lemma of open terms of C1c: they are stable under
    substitution of dimensions and renaming, extend under a binder of
    any computable type and by a computable term, and a judgment holds
    of its image under an instance of dimensions that satisfies its
    cofibrations followed by a well-typed substitution.

    Source: Written here, following C1b's OpenSubst.v (CartesianPaths),
    whose substitutions extend under the binder of [if]'s motive only,
    and through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, §4, the definition of [Γ ⊨ J] before Theorem 4.3
    (pp. 16–17), which quantifies over substitutions [σ] with
    [I ⊩ σ : Γ]. The judgments at an instance of dimensions restate
    those of C1b's Fundamental.v for C1c's judgments; the instances are
    CartesianInterval's Instances.v.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ReflectionTypes,
    CartesianPiSigma.Functionality, CartesianPiSigma.CofStability,
    CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ReflectionTypes Functionality.
From Loquat.CartesianPiSigma Require Import CofStability.
From Loquat.CartesianInterval Require Export Instances.
Import ListNotations.

(** * Judgments at an instance *)

Lemma wf_ty_inst phi Gamma A rho :
  wf_ty phi Gamma A -> sat rho phi -> wf_ty [] (dctx rho Gamma) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 judg_cof_le) _ _ _
    (proj1 (proj2 judg_dsubst) _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma has_ty_inst phi Gamma t A rho :
  has_ty phi Gamma t A -> sat rho phi ->
  has_ty [] (dctx rho Gamma) (tm_dsubst rho t) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _
    (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma ty_eq_inst phi Gamma A B rho :
  ty_eq phi Gamma A B -> sat rho phi ->
  ty_eq [] (dctx rho Gamma) (ty_dsubst rho A) (ty_dsubst rho B).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _
    (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma tm_eq_inst phi Gamma t u A rho :
  tm_eq phi Gamma t u A -> sat rho phi ->
  tm_eq [] (dctx rho Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _
    (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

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
Proof. intros H; rewrite <- !dctx_dshift; exact (osub_dsubst dshift _ _ _ H). Qed.

Lemma osub_ren xi tau Gamma Delta Delta' :
  osub tau Gamma Delta -> ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
  osub (fun n => tm_ren xi (tau n)) Gamma Delta'.
Proof.
  intros [_ H] Hxi HD'; split; [exact HD' |]; intros n A Hn.
  rewrite <- ty_ren_subst; exact (ocomp_ren _ _ _ _ _ Hxi HD' (H n A Hn)).
Qed.

(** Under a binder of a computable type, whose variable is reflected. *)
Lemma osub_up tau Gamma Delta B :
  osub tau Gamma Delta -> ocompty Delta (ty_subst tau B) ->
  osub (up tau) (B :: Gamma) (ty_subst tau B :: Delta).
Proof.
  intros [HD H] HB.
  assert (HD' : wf_ctx [] (ty_subst tau B :: Delta))
    by exact (C_cons _ _ _ HD (proj2 (ocompty_wf _ _ HB))).
  split; [exact HD' |]; intros n A Hn;
    inversion Hn as [? ? | ? ? A' ? Hn']; subst; rewrite ty_subst_up_shift.
  - apply reflect_var; [exact (ocompty_ren _ _ _ _ (ren_ok_shift _ _) HD' HB) |].
    apply T_var; [exact HD' | apply in_here].
  - exact (ocomp_ren _ _ _ _ _ (ren_ok_shift _ _) HD' (H _ _ Hn')).
Qed.

Lemma osub_scons tau Gamma Delta B u :
  osub tau Gamma Delta -> ocomp Delta (ty_subst tau B) u ->
  osub (scons u tau) (B :: Gamma) Delta.
Proof.
  intros [HD H] Hu; split; [exact HD |]; intros n A Hn;
    inversion Hn as [? ? | ? ? A' ? Hn']; subst; rewrite ty_subst_ren; simpl;
    (erewrite ty_subst_ext; [| reflexivity]); [exact Hu | now apply H].
Qed.

(** * Judgments at an instance and a typed substitution *)

(** Only the typing of the substitution is used. *)
Section Instances.

Variables (phi : list cof) (Gamma : list ty) (rho : nat -> dim) (tau : nat -> tm)
  (Delta : list ty).
Hypotheses (Hs : sat rho phi) (Hok : subst_ok [] tau (dctx rho Gamma) Delta)
  (HD : wf_ctx [] Delta).

Lemma wf_ty_os A :
  wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst rho A)).
Proof. intros H; exact (wf_ty_subst _ _ _ _ _ (wf_ty_inst _ _ _ _ H Hs) Hok HD). Qed.

Lemma has_ty_os t A :
  has_ty phi Gamma t A ->
  has_ty [] Delta (tm_subst tau (tm_dsubst rho t)) (ty_subst tau (ty_dsubst rho A)).
Proof. intros H; exact (has_ty_subst _ _ _ _ _ _ (has_ty_inst _ _ _ _ _ H Hs) Hok HD). Qed.

Lemma ty_eq_os A B :
  ty_eq phi Gamma A B ->
  ty_eq [] Delta (ty_subst tau (ty_dsubst rho A)) (ty_subst tau (ty_dsubst rho B)).
Proof. intros H; exact (ty_eq_subst _ _ _ _ _ _ (ty_eq_inst _ _ _ _ _ H Hs) Hok HD). Qed.

Lemma tm_eq_os t u A :
  tm_eq phi Gamma t u A ->
  tm_eq [] Delta (tm_subst tau (tm_dsubst rho t)) (tm_subst tau (tm_dsubst rho u))
    (ty_subst tau (ty_dsubst rho A)).
Proof.
  intros H; exact (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _
                     (tm_eq_inst _ _ _ _ _ _ H Hs) _ _ Hok HD).
Qed.

End Instances.

(** * Examples *)

(** The identity substitution of [[bool]] is computable. *)
Example osub_id_bool : osub var [TBool] [TBool].
Proof.
  assert (HG : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | apply W_bool, C_nil]).
  split; [exact HG |]; intros n A Hn; inversion Hn as [? ? | ? ? ? ? Hn']; subst; [| inversion Hn'].
  change (ocomp [TBool] TBool (var 0)); apply reflect_var.
  - apply ocompty_bool; split; [exact HG | split; [now apply W_bool | exact I]].
  - apply T_var; [exact HG | exact (in_here [] TBool)].
Qed.
