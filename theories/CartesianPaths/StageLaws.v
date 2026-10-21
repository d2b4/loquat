(** Values at equal stages for the evaluation of C1b and C1b-SNe: the
    relations between values, readings of types and environments that
    read pointwise equal stages (CartesianInterval's Stages.v) alike,
    which shifting respects, and readback at equal stages.

    Source: Written here, following the laws of C1b-SNe's domain, first
    written in CartesianPaths_SNe; the laws of stages alone moved to
    CartesianInterval's Stages.v. C1b-SNe uses this file.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.ReadingLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export ReadingLaws.
Import ListNotations.

(** * Values at equal stages *)

(** [v] and [w] agree on equal stages; [vrel v v] says that [v] reads
    pointwise equal stages alike. *)
Definition vrel (v w : val) : Prop :=
  forall sigma sigma', seq sigma sigma' -> req (v sigma) (w sigma').
Definition trel (T T' : tval) : Prop :=
  forall sigma sigma', seq sigma sigma' -> rteq (T sigma) (T' sigma').
Definition erel (rho rho' : nat -> val) : Prop := forall n, vrel (rho n) (rho' n).

Lemma vrel_sym v w : vrel v w -> vrel w v.
Proof. intros H s s' Hs; apply req_sym, H, seq_sym, Hs. Qed.

Lemma vrel_trans u v w : vrel u v -> vrel v w -> vrel u w.
Proof. intros H1 H2 s s' Hs; eapply req_trans; [apply H1, Hs | apply H2, seq_refl]. Qed.

Lemma trel_sym T T' : trel T T' -> trel T' T.
Proof. intros H s s' Hs; apply rteq_sym, H, seq_sym, Hs. Qed.

Lemma trel_trans T T' T'' : trel T T' -> trel T' T'' -> trel T T''.
Proof. intros H1 H2 s s' Hs; eapply rteq_trans; [apply H1, Hs | apply H2, seq_refl]. Qed.

Lemma vrel_shift v w sigma sigma' :
  vrel v w -> seq sigma sigma' -> vrel (vshift sigma v) (vshift sigma' w).
Proof. intros H Hs k k' Hk; apply H, dcomp_seq; auto. Qed.

Lemma trel_shift T T' sigma sigma' :
  trel T T' -> seq sigma sigma' -> trel (tshift sigma T) (tshift sigma' T').
Proof. intros H Hs k k' Hk; apply H, dcomp_seq; auto. Qed.

Lemma vshift_comp v sigma tau :
  vrel v v -> vrel (vshift (dcomp sigma tau) v) (vshift sigma (vshift tau v)).
Proof.
  intros H k k' Hk; apply H; intros n.
  rewrite (dcomp_assoc k' sigma tau n); apply dcomp_seq; auto using seq_refl.
Qed.

Lemma tshift_comp T sigma tau :
  trel T T -> trel (tshift (dcomp sigma tau) T) (tshift sigma (tshift tau T)).
Proof.
  intros H k k' Hk; apply H; intros n.
  rewrite (dcomp_assoc k' sigma tau n); apply dcomp_seq; auto using seq_refl.
Qed.

Lemma vrel_ren xi v w : vrel v w -> vrel (vren xi v) (vren xi w).
Proof. intros H s s' Hs; apply rd_ren_req, H, Hs. Qed.

Lemma erel_venv rho rho' sigma sigma' :
  erel rho rho' -> seq sigma sigma' -> erel (venv sigma rho) (venv sigma' rho').
Proof. intros H Hs n; now apply vrel_shift. Qed.

Lemma erel_venv_comp rho sigma sigma' tau :
  erel rho rho -> seq sigma sigma' ->
  erel (venv (dcomp sigma tau) rho) (venv sigma' (venv tau rho)).
Proof.
  intros H Hs n; eapply vrel_trans; [apply vshift_comp, H |].
  apply vrel_shift; [apply vrel_shift; [apply H | apply seq_refl] | exact Hs].
Qed.

Lemma erel_econs v v' rho rho' :
  vrel v v' -> erel rho rho' -> erel (econs v rho) (econs v' rho').
Proof. intros H1 H2 [| n]; simpl; auto. Qed.

Lemma vrel_dummy : vrel vdummy vdummy.
Proof. intros s s' _; reflexivity. Qed.

Lemma vrel_var0 : vrel vvar0 vvar0.
Proof. intros s s' _; reflexivity. Qed.

(** * Readback at equal stages *)

Lemma readback_vrel s v w sigma sigma' :
  vrel v w -> seq sigma sigma' ->
  readback s (vshift sigma v) = readback s (vshift sigma' w).
Proof. intros H Hs; apply readback_ext; intros k; apply H, dcomp_seq; auto using seq_refl. Qed.

Lemma readback_ty_trel s T T' sigma sigma' :
  trel T T' -> seq sigma sigma' ->
  readback_ty s (tshift sigma T) = readback_ty s (tshift sigma' T').
Proof.
  intros H Hs; apply readback_ty_ext; intros k; apply H, dcomp_seq; auto using seq_refl.
Qed.
