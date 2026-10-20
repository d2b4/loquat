(** C1b's evaluation commutes with renaming of the term variables of
    its values.

    Source: Written here, for EvalTmSubst.v: the motive of [if] is read
    with renamed values, so substitution under it needs evaluation to
    commute with renaming of values.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.EvalSubst, CartesianPaths.RenLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Export EvalSubst RenLaws.
Import ListNotations.

(** * Renaming of values *)

Lemma vren_app xi v sigma : vren xi v sigma = rd_ren xi (v sigma).
Proof. reflexivity. Qed.

(** The [if] of [eval] under renaming. *)
Lemma if_vren xi s T T' M M' b b' w1 w1' w2 w2' sigma sigma' :
  trel T (tren xi T') -> trel M (tren (up_ren xi) M') -> vrel b (vren xi b') ->
  vrel w1 (vren xi w1') -> vrel w2 (vren xi w2') -> seq sigma sigma' ->
  req (rif (b sigma) (w1 sigma) (w2 sigma) (fun e =>
         rreflect (T sigma)
           (tif (readback_ty s (tshift sigma M)) e
              (readback s (vshift sigma w1)) (readback s (vshift sigma w2)))))
      (rd_ren xi (rif (b' sigma') (w1' sigma') (w2' sigma') (fun e =>
         rreflect (T' sigma')
           (tif (readback_ty s (tshift sigma' M')) e
              (readback s (vshift sigma' w1')) (readback s (vshift sigma' w2')))))).
Proof.
  intros HT HM Hb H1 H2 Hs.
  apply req_trans with (rif (rd_ren xi (b' sigma')) (rd_ren xi (w1' sigma'))
    (rd_ren xi (w2' sigma')) (fun e =>
      rreflect (rty_ren xi (T' sigma'))
        (tif (ty_ren (up_ren xi) (readback_ty s (tshift sigma' M'))) e
           (tm_ren xi (readback s (vshift sigma' w1')))
           (tm_ren xi (readback s (vshift sigma' w2')))))).
  - apply rif_req; [apply Hb | apply H1 | apply H2 | ]; auto; intros e.
    rewrite <- readback_ty_ren, <- !readback_ren.
    rewrite (readback_ty_ext s (tshift sigma M) (tren (up_ren xi) (tshift sigma' M')))
      by (intros k; apply HM, dcomp_seq; auto using seq_refl).
    rewrite (readback_ext s (vshift sigma w1) (vren xi (vshift sigma' w1')))
      by (intros k; apply H1, dcomp_seq; auto using seq_refl).
    rewrite (readback_ext s (vshift sigma w2) (vren xi (vshift sigma' w2')))
      by (intros k; apply H2, dcomp_seq; auto using seq_refl).
    apply rreflect_rteq, HT, Hs.
  - apply req_sym, rif_ren; intros e; apply rreflect_ren.
Qed.

Lemma vrel_vren_up xi v :
  vrel v v -> vrel (vren S (vren xi v)) (vren (up_ren xi) (vren S v)).
Proof.
  intros H k k' Hk; unfold vren.
  eapply req_trans; [apply rd_ren_comp |]; eapply req_trans; [| apply req_sym, rd_ren_comp].
  eapply req_trans; [apply rd_ren_req, H, Hk |]; apply rd_ren_ext; reflexivity.
Qed.

Lemma eval_vren_all :
  (forall A xi rho delta, erel rho rho ->
     trel (evalty A (fun n => vren xi (rho n)) delta) (tren xi (evalty A rho delta))) /\
  (forall t xi rho delta, erel rho rho ->
     vrel (eval t (fun n => vren xi (rho n)) delta) (vren xi (eval t rho delta))).
Proof.
  apply ty_tm_mut; intros; intros s s' Hs; simpl; try reflexivity.
  - (* TPath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; eapply rteq_trans;
      [apply (H xi (venv s rho)); [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    unfold tren; apply rteq_ren, evalty_ext; [apply erel_venv | apply dscons_seq, dcomp_seq
      | apply seq_refl]; auto using seq_refl.
  - (* var *) apply rd_ren_req, H, Hs.
  - (* tif *)
    apply if_vren; auto.
    + eapply trel_trans; [| apply H; apply erel_econs; [apply eval_ext |]; auto using seq_refl].
      apply evalty_ext; [| apply seq_refl].
      intros [| n]; [apply H0; auto | apply vrel_ren, H3].
    + eapply trel_trans;
        [| apply H; apply erel_econs; [apply vrel_var0 | apply erel_vren; auto]].
      apply evalty_ext; [| apply seq_refl].
      intros [| n]; [intros ? ? _; reflexivity | apply vrel_vren_up, H3].
  - (* plam *)
    intros r; eapply req_trans;
      [apply (H xi (venv s rho)); [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply rd_ren_req, eval_ext; [apply erel_venv | apply dscons_seq, dcomp_seq
      | apply seq_refl]; auto using seq_refl.
  - (* papp *)
    rewrite vren_app, rapp_ren, (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
  - (* com *)
    rewrite vren_app; eapply req_trans; [| apply req_sym, vcom_ren].
    rewrite !(dsubst_seq _ _ _ Hs), (csubst_seq _ _ c (dcomp_seq _ _ _ _ Hs (seq_refl _))).
    assert (Hr : erel (venv dshift (venv s rho)) (venv dshift (venv s' rho)))
      by (apply erel_venv; [apply erel_venv |]; auto using seq_refl).
    apply vcom_rel.
    + eapply trel_trans; [apply (H xi (venv dshift (venv s rho))) |].
      * apply erel_venv; [apply erel_venv |]; auto using seq_refl.
      * apply trel_ren, evalty_ext; [exact Hr | apply dup_seq, dcomp_seq; auto using seq_refl].
    + eapply vrel_trans; [apply (H0 xi (venv dshift (venv s rho))) |].
      * apply erel_venv; [apply erel_venv |]; auto using seq_refl.
      * apply vrel_ren, eval_ext; [exact Hr | apply dup_seq, dcomp_seq; auto using seq_refl].
    + intros k k' Hk; apply H1, dcomp_seq; auto.
  - (* tsplit *)
    rewrite vren_app, (csubst_seq _ _ c (dcomp_seq _ _ _ _ Hs (seq_refl _))).
    destruct (decide [] _); [apply H | apply H0]; auto.
Qed.

Lemma evalty_vren A xi rho delta :
  erel rho rho ->
  trel (evalty A (fun n => vren xi (rho n)) delta) (tren xi (evalty A rho delta)).
Proof. apply eval_vren_all. Qed.

Lemma eval_vren t xi rho delta :
  erel rho rho ->
  vrel (eval t (fun n => vren xi (rho n)) delta) (vren xi (eval t rho delta)).
Proof. apply eval_vren_all. Qed.
