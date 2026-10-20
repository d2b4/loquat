(** The rules of C1b's judgments that hold in the model of NbeModel.v,
    at the stages that satisfy the cofibration hypotheses: conversion,
    path types, abstraction and application of paths with η, a split
    by a disjunction and its reading where one side is entailed, and
    absurd hypotheses. The dependent [if] and
    composition are not yet here.

    Source: Written here, following CartesianPaths_SNe's ModelRules.v
    (C1b-SNe), whose sources are Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.1
    (pp. 23-26). Departures from C1b-SNe: each rule holds at the stages
    that satisfy the hypotheses, and a split, which C1b-SNe lacks, is
    read at a stage by deciding its cofibration there (CartesianInterval's
    Decision.v), so that a disjunction that holds at the stage selects
    a branch whose hypotheses hold too.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeModel, CartesianPaths.Fundamental,
    CartesianInterval.Decision, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Semantics.
From Loquat.CartesianPaths Require Export NbeModel.
From Loquat.CartesianPaths Require Import Fundamental.
Import ListNotations.

(** * Conversion *)

Lemma typed_req phi delta s T v w :
  typed phi delta s T v ->
  (forall sigma, sat (dcomp sigma delta) phi -> req (v sigma) (w sigma)) ->
  typed phi delta s T w.
Proof.
  intros H Hvw sigma Hs; eapply rtyped_req; [apply H, Hs | apply Hvw, Hs].
Qed.

Lemma typed_conv phi delta s T T' v :
  typed phi delta s T v ->
  (forall sigma, sat (dcomp sigma delta) phi -> rteq (T sigma) (T' sigma)) ->
  typed phi delta s T' v.
Proof.
  intros H HT sigma Hs; eapply rtyped_rteq; [apply H, Hs | apply HT, Hs].
Qed.

Lemma wf_conv phi delta s T T' :
  wf phi delta s T ->
  (forall sigma, sat (dcomp sigma delta) phi -> rteq (T sigma) (T' sigma)) ->
  wf phi delta s T'.
Proof.
  intros H HT sigma Hs; eapply rwf_rteq; [apply H, Hs | apply HT, Hs].
Qed.

(** * Hypotheses *)

(** No stage satisfies absurd hypotheses. *)
Lemma sat_absurd rho phi : sat rho phi -> entails phi cbot -> False.
Proof. intros Hs H. exact (consistent (sat_entails _ _ _ Hs H)). Qed.

Lemma sem_absurd phi delta s T v :
  entails phi cbot -> typed phi delta s T v.
Proof. intros H sigma Hs. exfalso. exact (sat_absurd _ _ Hs H). Qed.

Lemma wf_absurd phi delta s T : entails phi cbot -> wf phi delta s T.
Proof. intros H sigma Hs. exfalso. exact (sat_absurd _ _ Hs H). Qed.

(** At a stage where [a ∨ b] holds, a split reads its first branch
    where [a] holds there, and its second otherwise, where [b] does. *)
Lemma split_stage rho phi a b :
  sat rho phi -> entails phi (cor a b) ->
  (decide [] (csubst rho a) = true /\ sat rho (a :: phi)) \/
  (decide [] (csubst rho a) = false /\ sat rho (b :: phi)).
Proof.
  intros Hs Hab. destruct (decide [] (csubst rho a)) eqn:E.
  - left. split; [reflexivity |].
    apply sat_cons; [exact Hs | apply decide_sound, E].
  - right. split; [reflexivity |]. apply sat_cons; [exact Hs |].
    destruct (entails_nil_or _ _ (sat_entails _ _ _ Hs Hab)) as [Ha | Hb];
      [| exact Hb].
    rewrite (decide_complete [] (csubst rho a) Ha) in E. discriminate.
Qed.

Lemma sem_split phi delta s T a t b u rho :
  entails phi (cor a b) ->
  typed (a :: phi) delta s T (eval t rho delta) ->
  typed (b :: phi) delta s T (eval u rho delta) ->
  typed phi delta s T (eval (tsplit a t b u) rho delta).
Proof.
  intros Hab Ht Hu sigma Hs. simpl.
  destruct (split_stage _ _ _ _ Hs Hab) as [[E Ha] | [E Hb]]; rewrite E;
    [apply Ht, Ha | apply Hu, Hb].
Qed.

(** A split whose first side is entailed reads its first branch; one
    whose second side is entailed reads its second, given that the
    branches agree where both sides hold. *)
Lemma eval_split_l phi a t b u rho delta sigma :
  sat (dcomp sigma delta) phi -> entails phi a ->
  req (eval (tsplit a t b u) rho delta sigma) (eval t rho delta sigma).
Proof.
  intros Hs Ha. simpl.
  rewrite (decide_complete [] _ (sat_entails _ _ _ Hs Ha)). apply req_refl.
Qed.

Lemma eval_split_r phi a t b u rho delta sigma :
  sat (dcomp sigma delta) phi -> entails phi b ->
  (sat (dcomp sigma delta) (b :: a :: phi) ->
     req (eval t rho delta sigma) (eval u rho delta sigma)) ->
  req (eval (tsplit a t b u) rho delta sigma) (eval u rho delta sigma).
Proof.
  intros Hs Hb Htu. simpl. destruct (decide [] _) eqn:E; [| apply req_refl].
  apply Htu. apply sat_cons; [apply sat_cons; [exact Hs |] |].
  - apply decide_sound, E.
  - exact (sat_entails _ _ _ Hs Hb).
Qed.

(** * Path types *)

Lemma sem_wf_path phi A a0 a1 rho delta :
  erel rho rho ->
  (forall sigma r, sat (dcomp sigma delta) phi ->
     rwf (shape_of A)
       (evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)) ->
  typed phi delta (shape_of A) (evalty (ty_dsubst1 d0 A) rho delta)
    (eval a0 rho delta) ->
  typed phi delta (shape_of A) (evalty (ty_dsubst1 d1 A) rho delta)
    (eval a1 rho delta) ->
  wf phi delta (SPath (shape_of A)) (evalty (TPath A a0 a1) rho delta).
Proof.
  intros He HL H0 H1 sigma Hs; simpl; split; [| split].
  - intros r; apply HL, Hs.
  - eapply rtyped_rteq; [apply H0, Hs | apply (evalty_dsubst1 A d0), He].
  - eapply rtyped_rteq; [apply H1, Hs | apply (evalty_dsubst1 A d1), He].
Qed.

Lemma sem_papp phi A a0 a1 t r rho delta :
  erel rho rho ->
  typed phi delta (SPath (shape_of A)) (evalty (TPath A a0 a1) rho delta)
    (eval t rho delta) ->
  typed phi delta (shape_of (ty_dsubst1 r A))
    (evalty (ty_dsubst1 r A) rho delta)
    (eval (papp t r) rho delta).
Proof.
  intros He Ht sigma Hs; specialize (Ht sigma Hs).
  unfold ty_dsubst1 at 1; rewrite shape_of_dsubst; simpl in *.
  destruct (eval t rho delta sigma) as [| f]; [contradiction |].
  destruct Ht as (_ & _ & Hl); simpl.
  eapply rtyped_rteq; [apply Hl | apply rteq_sym, evalty_dsubst1, He].
Qed.

Lemma sem_plam phi A a0 a1 t rho delta :
  erel rho rho ->
  (forall sigma r, sat (dcomp sigma delta) phi ->
     rtyped (shape_of A)
       (evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
       (eval t (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)) ->
  (forall sigma, sat (dcomp sigma delta) phi ->
     req (eval (tm_dsubst1 d0 t) rho delta sigma) (eval a0 rho delta sigma)) ->
  (forall sigma, sat (dcomp sigma delta) phi ->
     req (eval (tm_dsubst1 d1 t) rho delta sigma) (eval a1 rho delta sigma)) ->
  typed phi delta (SPath (shape_of A)) (evalty (TPath A a0 a1) rho delta)
    (eval (plam t) rho delta).
Proof.
  intros He Hl H0 H1 sigma Hs; simpl.
  split; [| split; [| intros r; apply Hl, Hs]].
  - eapply req_trans; [apply req_sym, (eval_dsubst1 t d0), He | apply H0, Hs].
  - eapply req_trans; [apply req_sym, (eval_dsubst1 t d1), He | apply H1, Hs].
Qed.

(** η for a well-typed value of a path type. *)
Lemma sem_eta phi A a0 a1 t rho delta sigma :
  erel rho rho -> sat (dcomp sigma delta) phi ->
  typed phi delta (SPath (shape_of A)) (evalty (TPath A a0 a1) rho delta)
    (eval t rho delta) ->
  req (eval t rho delta sigma)
    (eval (plam (papp (tm_dshift t) (dvar 0))) rho delta sigma).
Proof.
  intros He Hs Ht; specialize (Ht sigma Hs).
  assert (Hr : forall r, req (eval t rho delta sigma)
    (eval (tm_dshift t) (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)).
  { intros r; eapply req_trans; [apply eval_stage, He |].
    apply req_sym; eapply req_trans;
      [apply (eval_dsubst t _ _ _ (erel_venv _ _ _ _ He (seq_refl _))),
         seq_refl |].
    apply eval_ext;
      [apply erel_venv; auto using seq_refl | apply dshift_seq
      | apply seq_refl]. }
  simpl; destruct (rtyped_path _ _ _ Ht) as [f Ef]; rewrite Ef in *; simpl.
  intros r. rewrite dsubst_id; specialize (Hr r).
  destruct (eval (tm_dshift t) (venv sigma rho)
              (dscons r (dcomp sigma delta)) dvar)
    as [| g]; simpl in Hr |- *; [contradiction | apply Hr].
Qed.
