(** C1b's evaluation commutes with substitution of dimensions, which it
    folds into the stage, and with renaming of term variables, which it
    folds into the environment.

    Source: Written here, following CartesianPaths_SNe's EvalSubst.v
    (C1b-SNe). Departure: a composition's line, tube and cofibration
    are substituted under its binder, at [dup] of the substitution.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.EvalLaws, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Export EvalLaws.
Import ListNotations.

(** * Substitution of dimensions *)

Lemma dcomp_dup_seq r sigma sigma' delta tau :
  seq sigma sigma' ->
  seq (dcomp (dscons r (dcomp sigma delta)) (dup tau))
    (dscons r (dcomp sigma' (dcomp delta tau))).
Proof.
  intros Hs [| n]; [reflexivity |]; unfold dcomp, dup; simpl.
  rewrite dscons_dshift; fold (dcomp sigma delta); rewrite dsubst_dcomp.
  apply dsubst_seq, Hs.
Qed.

Lemma dcomp_subst_seq sigma sigma' delta tau :
  seq sigma sigma' ->
  seq (fun n => dsubst (dcomp sigma delta) (tau n)) (dcomp sigma' (dcomp delta tau)).
Proof. intros Hs n; unfold dcomp at 2 3; rewrite dsubst_dcomp; apply dsubst_seq, Hs. Qed.

Lemma dup_dcomp_seq sigma sigma' delta tau :
  seq sigma sigma' ->
  seq (dcomp (dup (dcomp sigma delta)) (dup tau)) (dup (dcomp sigma' (dcomp delta tau))).
Proof.
  intros Hs n; unfold dcomp at 1; rewrite dup_comp.
  apply dup_seq, dcomp_subst_seq, Hs.
Qed.

Lemma eval_dsubst_all :
  (forall A rho delta tau, erel rho rho ->
     trel (evalty (ty_dsubst tau A) rho delta) (evalty A rho (dcomp delta tau))) /\
  (forall t rho delta tau, erel rho rho ->
     vrel (eval (tm_dsubst tau t) rho delta) (eval t rho (dcomp delta tau))).
Proof.
  apply ty_tm_mut; intros; intros s s' Hs; simpl; try reflexivity.
  - (* TPath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; eapply rteq_trans;
      [apply (H _ _ (dup tau)); [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply evalty_ext; [apply erel_venv | apply dcomp_dup_seq | apply seq_refl]; auto.
  - (* var *) apply H, Hs.
  - (* tif *)
    rewrite shape_of_dsubst; apply if_req0; auto.
    + eapply trel_trans; [apply H; apply erel_econs; [apply eval_ext |]; auto using seq_refl |].
      apply evalty_ext; [apply erel_econs; [apply H0 |] | apply seq_refl]; auto.
    + apply H; apply erel_econs; [apply vrel_var0 | apply erel_vren; auto].
  - (* plam *)
    intros r; eapply req_trans;
      [apply (H _ _ (dup tau)); [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply eval_ext; [apply erel_venv | apply dcomp_dup_seq | apply seq_refl]; auto.
  - (* papp *)
    rewrite dsubst_dcomp, (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
  - (* com *)
    rewrite shape_of_dsubst, !(dsubst_dcomp delta tau), !(dsubst_seq _ _ _ Hs),
      (csubst_comp (dcomp s delta) tau c), (csubst_seq _ _ c (dcomp_subst_seq _ _ _ _ Hs)).
    assert (Hr : erel (venv dshift (venv s rho)) (venv dshift (venv s' rho)))
      by (apply erel_venv; [apply erel_venv |]; auto using seq_refl).
    apply vcom_rel.
    + eapply trel_trans; [apply H; apply erel_venv; [apply erel_venv |]; auto using seq_refl |].
      apply evalty_ext; [exact Hr | apply dup_dcomp_seq, Hs].
    + eapply vrel_trans; [apply H0; apply erel_venv; [apply erel_venv |]; auto using seq_refl |].
      apply eval_ext; [exact Hr | apply dup_dcomp_seq, Hs].
    + apply vrel_shift; [apply H1 |]; auto.
  - (* tsplit *)
    rewrite (csubst_comp (dcomp s delta) tau c), (csubst_seq _ _ c (dcomp_subst_seq _ _ _ _ Hs)).
    destruct (decide [] _); [apply H | apply H0]; auto.
Qed.

Lemma evalty_dsubst A rho delta tau :
  erel rho rho -> trel (evalty (ty_dsubst tau A) rho delta) (evalty A rho (dcomp delta tau)).
Proof. apply eval_dsubst_all. Qed.

Lemma eval_dsubst t rho delta tau :
  erel rho rho -> vrel (eval (tm_dsubst tau t) rho delta) (eval t rho (dcomp delta tau)).
Proof. apply eval_dsubst_all. Qed.

(** * Renaming of term variables *)

Lemma erel_venv_ren xi rho sigma sigma' :
  erel rho rho -> seq sigma sigma' ->
  erel (fun n => venv dshift (venv sigma rho) (xi n))
    (venv dshift (venv sigma' (fun n => rho (xi n)))).
Proof. intros H Hs n; apply vrel_shift; [apply vrel_shift; [apply H | exact Hs] | apply seq_refl]. Qed.

Lemma eval_ren_all :
  (forall A xi rho delta, erel rho rho ->
     trel (evalty (ty_ren xi A) rho delta) (evalty A (fun n => rho (xi n)) delta)) /\
  (forall t xi rho delta, erel rho rho ->
     vrel (eval (tm_ren xi t) rho delta) (eval t (fun n => rho (xi n)) delta)).
Proof.
  apply ty_tm_mut; intros; intros s s' Hs; simpl; try reflexivity.
  - (* TPath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; eapply rteq_trans;
      [apply H; [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply evalty_ext; [intros n; apply vrel_shift; auto | apply dscons_seq, dcomp_seq
      | apply seq_refl]; auto using seq_refl.
  - (* var *) apply H, Hs.
  - (* tif *)
    rewrite shape_of_ren; apply if_req0; auto.
    + eapply trel_trans; [apply H; apply erel_econs; [apply eval_ext |]; auto using seq_refl |].
      apply evalty_ext; [| apply seq_refl].
      intros [| n]; [apply H0; auto | apply H3].
    + eapply trel_trans; [apply H; apply erel_econs; [apply vrel_var0 | apply erel_vren; auto] |].
      apply evalty_ext; [| apply seq_refl].
      intros [| n]; [apply vrel_var0 | apply vrel_ren, H3].
  - (* plam *)
    intros r; eapply req_trans;
      [apply H; [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply eval_ext; [intros n; apply vrel_shift; auto | apply dscons_seq, dcomp_seq
      | apply seq_refl]; auto using seq_refl.
  - (* papp *) rewrite (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
  - (* com *)
    rewrite shape_of_ren, !(dsubst_seq _ _ _ Hs), (csubst_seq _ _ c (dcomp_seq _ _ _ _ Hs (seq_refl _))).
    apply vcom_rel.
    + eapply trel_trans; [apply H; apply erel_venv; [apply erel_venv |]; auto using seq_refl |].
      apply evalty_ext; [apply erel_venv_ren | apply dup_seq, dcomp_seq]; auto using seq_refl.
    + eapply vrel_trans; [apply H0; apply erel_venv; [apply erel_venv |]; auto using seq_refl |].
      apply eval_ext; [apply erel_venv_ren | apply dup_seq, dcomp_seq]; auto using seq_refl.
    + apply vrel_shift; [apply H1 |]; auto.
  - (* tsplit *)
    rewrite (csubst_seq _ _ c (dcomp_seq _ _ _ _ Hs (seq_refl _))).
    destruct (decide [] _); [apply H | apply H0]; auto.
Qed.

Lemma evalty_ren A xi rho delta :
  erel rho rho -> trel (evalty (ty_ren xi A) rho delta) (evalty A (fun n => rho (xi n)) delta).
Proof. apply eval_ren_all. Qed.

Lemma eval_ren t xi rho delta :
  erel rho rho -> vrel (eval (tm_ren xi t) rho delta) (eval t (fun n => rho (xi n)) delta).
Proof. apply eval_ren_all. Qed.
