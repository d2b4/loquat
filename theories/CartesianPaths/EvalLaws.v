(** Laws of C1b's evaluation: it respects pointwise equality, is
    natural in the stage, and commutes with substitution of dimensions
    and renaming of term variables.

    Source: Written here, following CartesianPaths_SNe's EvalLaws.v
    (C1b-SNe), after Hu, Jang and Pientka, Normalization by evaluation
    for modal dependent type theory, JFP 33, 2023, §5.3 (p. 21), whose
    evaluation commutes with the modal transformations of its domain as
    this one does with substitutions of dimensions. Departures from
    C1b-SNe: Kan composition and systems, whose cofibrations are
    substituted at the stage before they are decided, and the motive of
    [if], read at its own environment.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.VcomLaws, CartesianPaths.SyntaxLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Export VcomLaws SyntaxLaws.
Import ListNotations.

(** * The [if] of [eval] *)

Lemma if_req0 s T T' M M' b b' w1 w1' w2 w2' sigma sigma' :
  trel T T' -> trel M M' -> vrel b b' -> vrel w1 w1' -> vrel w2 w2' -> seq sigma sigma' ->
  req (rif (b sigma) (w1 sigma) (w2 sigma) (fun e =>
         rreflect (T sigma)
           (tif (readback_ty s (tshift sigma M)) e
              (readback s (vshift sigma w1)) (readback s (vshift sigma w2)))))
      (rif (b' sigma') (w1' sigma') (w2' sigma') (fun e =>
         rreflect (T' sigma')
           (tif (readback_ty s (tshift sigma' M')) e
              (readback s (vshift sigma' w1')) (readback s (vshift sigma' w2'))))).
Proof.
  intros HT HM Hb H1 H2 Hs.
  apply rif_req; [apply Hb | apply H1 | apply H2 | ..]; auto; intros e.
  erewrite (readback_ty_trel _ _ _ sigma sigma' HM Hs),
    (readback_vrel _ _ _ sigma sigma' H1 Hs), (readback_vrel _ _ _ sigma sigma' H2 Hs).
  apply rreflect_rteq, HT, Hs.
Qed.

Lemma trel_comp T T' sigma sigma' tau :
  trel T T -> trel (tshift tau T) T' -> seq sigma sigma' ->
  forall k, rteq (tshift (dcomp sigma tau) T k) (tshift sigma' T' k).
Proof.
  intros TT HT Hs k; eapply rteq_trans; [apply (tshift_comp T sigma tau TT), seq_refl |].
  apply (trel_shift _ _ _ _ HT Hs), seq_refl.
Qed.

Lemma vrel_comp w w' sigma sigma' tau :
  vrel w w -> vrel (vshift tau w) w' -> seq sigma sigma' ->
  forall k, req (vshift (dcomp sigma tau) w k) (vshift sigma' w' k).
Proof.
  intros W H Hs k; eapply req_trans; [apply (vshift_comp w sigma tau W), seq_refl |].
  apply (vrel_shift _ _ _ _ H Hs), seq_refl.
Qed.

(** The same at a composed stage. *)
Lemma if_req s T T' M M' b b' w1 w1' w2 w2' sigma sigma' tau :
  trel (tshift tau T) T' -> trel (tshift tau M) M' -> vrel (vshift tau b) b' ->
  vrel (vshift tau w1) w1' -> vrel (vshift tau w2) w2' ->
  trel T T -> trel M M -> vrel w1 w1 -> vrel w2 w2 -> seq sigma sigma' ->
  req (rif (b (dcomp sigma tau)) (w1 (dcomp sigma tau)) (w2 (dcomp sigma tau)) (fun e =>
         rreflect (T (dcomp sigma tau))
           (tif (readback_ty s (tshift (dcomp sigma tau) M)) e
              (readback s (vshift (dcomp sigma tau) w1))
              (readback s (vshift (dcomp sigma tau) w2)))))
      (rif (b' sigma') (w1' sigma') (w2' sigma') (fun e =>
         rreflect (T' sigma')
           (tif (readback_ty s (tshift sigma' M')) e
              (readback s (vshift sigma' w1')) (readback s (vshift sigma' w2'))))).
Proof.
  intros HT HM Hb H1 H2 TT MM W1 W2 Hs.
  apply rif_req; [apply Hb | apply H1 | apply H2 | ..]; auto; intros e.
  rewrite (readback_ty_ext _ _ _ (trel_comp _ _ _ _ _ MM HM Hs)),
    (readback_ext _ _ _ (vrel_comp _ _ _ _ _ W1 H1 Hs)),
    (readback_ext _ _ _ (vrel_comp _ _ _ _ _ W2 H2 Hs)).
  apply rreflect_rteq, HT, Hs.
Qed.

(** Composition of related arguments. *)
Lemma vcom_rel s T T' r r' a t t' b b' :
  trel T T' -> vrel t t' -> vrel b b' ->
  req (vcom s T r r' a t b) (vcom s T' r r' a t' b').
Proof.
  intros HT Ht Hb; apply vcom_ext; intros tau; [| intros _ |];
    [apply HT | apply Ht | apply Hb]; apply seq_refl.
Qed.

Lemma erel_vren rho rho' : erel rho rho' -> erel (fun n => vren S (rho n)) (fun n => vren S (rho' n)).
Proof. intros H n; apply vrel_ren, H. Qed.

(** * Evaluation respects equality *)

Lemma eval_ext_all :
  (forall A rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     trel (evalty A rho delta) (evalty A rho' delta')) /\
  (forall t rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     vrel (eval t rho delta) (eval t rho' delta')).
Proof.
  apply ty_tm_mut; intros; intros s s' Hs; simpl; try reflexivity.
  - (* TPath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; apply H; [apply erel_venv | apply dscons_seq, dcomp_seq | apply seq_refl];
      auto.
  - (* var *) apply H, Hs.
  - (* tif *)
    apply if_req0; auto; apply H; auto using erel_econs, erel_vren, vrel_var0.
  - (* plam *)
    intros r; apply H; [apply erel_venv | apply dscons_seq, dcomp_seq | apply seq_refl];
      auto.
  - (* papp *)
    rewrite (dsubst_seq _ _ d H1), (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
  - (* com *)
    rewrite (dsubst_seq _ _ d H3), (dsubst_seq _ _ d0 H3), !(dsubst_seq _ _ _ Hs),
      (csubst_seq _ _ c (dcomp_seq _ _ _ _ Hs H3)).
    apply vcom_rel; [apply H | apply H0 | apply vrel_shift; [apply H1 |]]; auto;
      apply erel_venv || apply dup_seq, dcomp_seq; auto using erel_venv, seq_refl.
  - (* tsplit *)
    rewrite (csubst_seq _ _ c (dcomp_seq _ _ _ _ Hs H2)).
    destruct (decide [] _); [apply H | apply H0]; auto.
Qed.

Lemma evalty_ext A rho rho' delta delta' :
  erel rho rho' -> seq delta delta' -> trel (evalty A rho delta) (evalty A rho' delta').
Proof. apply eval_ext_all. Qed.

Lemma eval_ext t rho rho' delta delta' :
  erel rho rho' -> seq delta delta' -> vrel (eval t rho delta) (eval t rho' delta').
Proof. apply eval_ext_all. Qed.

Lemma env_ext Gamma xi : erel (env Gamma xi) (env Gamma xi).
Proof.
  revert xi; induction Gamma as [| A Gamma IH]; intros xi; simpl.
  - intros n s s' _; reflexivity.
  - apply erel_econs; auto.
    intros s s' Hs; apply rreflect_rteq, evalty_ext; auto using seq_refl.
Qed.

(** * Naturality in the stage *)

Lemma dsubst_dcomp sigma tau r : dsubst (dcomp sigma tau) r = dsubst sigma (dsubst tau r).
Proof. destruct r; reflexivity. Qed.

Lemma dcomp_assoc_seq sigma sigma' tau delta :
  seq sigma sigma' -> seq (dcomp (dcomp sigma tau) delta) (dcomp sigma' (dcomp tau delta)).
Proof.
  intros Hs n; unfold dcomp at 1 3 4; rewrite dsubst_dcomp; apply dsubst_seq, Hs.
Qed.

Lemma erel_venv_comp rho sigma sigma' tau :
  erel rho rho -> seq sigma sigma' ->
  erel (venv (dcomp sigma tau) rho) (venv sigma' (venv tau rho)).
Proof.
  intros H Hs n; eapply vrel_trans; [apply vshift_comp, H |].
  apply vrel_shift; [apply vrel_shift; [apply H | apply seq_refl] | exact Hs].
Qed.

Lemma vrel_shift_nat w w' sigma sigma' tau :
  vrel w w -> vrel (vshift tau w) w' -> seq sigma sigma' ->
  vrel (vshift (dcomp sigma tau) w) (vshift sigma' w').
Proof.
  intros W H Hs k k' Hk; unfold vshift.
  apply req_trans with (w (dcomp (dcomp k sigma) tau)).
  - apply W; intros n; symmetry; apply dcomp_assoc.
  - apply H, dcomp_seq; auto.
Qed.

Lemma eval_nat_all :
  (forall A rho delta tau, erel rho rho ->
     trel (tshift tau (evalty A rho delta)) (evalty A (venv tau rho) (dcomp tau delta))) /\
  (forall t rho delta tau, erel rho rho ->
     vrel (vshift tau (eval t rho delta)) (eval t (venv tau rho) (dcomp tau delta))).
Proof.
  apply ty_tm_mut; intros; intros s s' Hs; unfold tshift; simpl; try reflexivity.
  - (* TPath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; apply evalty_ext; [apply erel_venv_comp | apply dscons_seq, dcomp_assoc_seq
      | apply seq_refl]; auto.
  - (* var *) apply H, dcomp_seq; auto using seq_refl.
  - (* tif *)
    assert (Hb : erel (econs (eval t0 rho delta) rho) (econs (eval t0 rho delta) rho))
      by (apply erel_econs; [apply eval_ext; auto using seq_refl | auto]).
    assert (Hm : erel (econs vvar0 (fun n => vren S (rho n)))
                   (econs vvar0 (fun n => vren S (rho n))))
      by (apply erel_econs; [apply vrel_var0 | apply erel_vren; auto]).
    unfold vshift; apply (if_req _ _ _ _ _ _ _ _ _ _ _ _ _ tau); auto using seq_refl.
    + eapply trel_trans; [apply H, Hb |]; apply evalty_ext; [| apply seq_refl].
      intros [| n]; [apply H0; auto | apply vrel_shift; [apply H3 | apply seq_refl]].
    + eapply trel_trans; [apply H, Hm |]; apply evalty_ext; [| apply seq_refl].
      intros [| n]; [intros ? ? _; reflexivity |].
      apply vrel_ren, vrel_shift; [apply H3 | apply seq_refl].
    + apply evalty_ext; auto using seq_refl.
    + apply evalty_ext; auto using seq_refl.
    + apply eval_ext; auto using seq_refl.
    + apply eval_ext; auto using seq_refl.
  - (* plam *)
    intros r; apply eval_ext; [apply erel_venv_comp | apply dscons_seq, dcomp_assoc_seq
      | apply seq_refl]; auto.
  - (* papp *)
    unfold vshift; rewrite !dsubst_dcomp, (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
  - (* com *)
    unfold vshift at 1; rewrite !dsubst_dcomp, !(dsubst_seq _ _ _ Hs),
      (csubst_seq _ _ c (dcomp_assoc_seq _ _ _ _ Hs)).
    apply vcom_rel.
    + apply evalty_ext; [apply erel_venv; [apply erel_venv_comp |] |
        apply dup_seq, dcomp_assoc_seq]; auto using seq_refl.
    + apply eval_ext; [apply erel_venv; [apply erel_venv_comp |] |
        apply dup_seq, dcomp_assoc_seq]; auto using seq_refl.
    + apply vrel_shift_nat; auto; apply eval_ext; auto using seq_refl.
  - (* tsplit *)
    unfold vshift; rewrite (csubst_seq _ _ c (dcomp_assoc_seq _ _ _ _ Hs)).
    destruct (decide [] _); [apply H | apply H0]; auto.
Qed.

Lemma evalty_nat A rho delta tau :
  erel rho rho ->
  trel (tshift tau (evalty A rho delta)) (evalty A (venv tau rho) (dcomp tau delta)).
Proof. apply eval_nat_all. Qed.

Lemma eval_nat t rho delta tau :
  erel rho rho ->
  vrel (vshift tau (eval t rho delta)) (eval t (venv tau rho) (dcomp tau delta)).
Proof. apply eval_nat_all. Qed.
