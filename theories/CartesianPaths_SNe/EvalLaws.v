(** Laws of C1b-SNe's evaluation: it respects pointwise equality and is
    natural in the stage. Its laws of substitution are in EvalSubst.v.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §5.3
    (p. 21), whose evaluation commutes with the modal transformations of
    its domain as this one does with substitutions of dimensions.
    Departure: each law holds up to pointwise equality of stages and
    readings (C1b's ReadingLaws.v).

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.Evaluation,
    CartesianPaths.ReadingLaws.

    License: MIT. *)

From Loquat.CartesianPaths Require Export ReadingLaws.
From Loquat.CartesianPaths_SNe Require Export Evaluation.

(** * Evaluation respects equality *)

(** The [if] of [eval], on values. *)
Lemma eval_if C u v1 v2 rho delta sigma :
  eval (tif C u v1 v2) rho delta sigma =
  let T := evalty C (econs vdummy rho) delta in
  rif (eval u rho delta sigma) (eval v1 rho delta sigma) (eval v2 rho delta sigma)
    (fun e => rreflect (T sigma)
       (tif (ty_ren S (readback_ty (shape_of C) (tshift sigma T))) e
          (readback (shape_of C) (vshift sigma (eval v1 rho delta)))
          (readback (shape_of C) (vshift sigma (eval v2 rho delta))))).
Proof. reflexivity. Qed.

(** The [if] case of each law below. *)
Lemma if_req s T T' b b' w1 w1' w2 w2' sigma sigma' tau tau' :
  trel (tshift tau T) T' -> vrel (vshift tau b) b' ->
  vrel (vshift tau w1) w1' -> vrel (vshift tau w2) w2' ->
  trel T T -> vrel w1 w1 -> vrel w2 w2 ->
  seq sigma sigma' -> seq tau tau' ->
  req (rif (b (dcomp sigma tau)) (w1 (dcomp sigma tau)) (w2 (dcomp sigma tau)) (fun e =>
         rreflect (T (dcomp sigma tau))
           (tif (ty_ren S (readback_ty s (tshift (dcomp sigma tau) T))) e
              (readback s (vshift (dcomp sigma tau) w1))
              (readback s (vshift (dcomp sigma tau) w2)))))
      (rif (b' sigma') (w1' sigma') (w2' sigma') (fun e =>
         rreflect (T' sigma')
           (tif (ty_ren S (readback_ty s (tshift sigma' T'))) e
              (readback s (vshift sigma' w1')) (readback s (vshift sigma' w2'))))).
Proof.
  intros HT Hb H1 H2 TT W1 W2 Hs Ht.
  apply rif_req; [apply Hb | apply H1 | apply H2 | ..]; auto; intros e.
  replace (readback_ty s (tshift (dcomp sigma tau) T)) with (readback_ty s (tshift sigma' T')).
  2:{ symmetry; apply readback_ty_ext; intros k.
      eapply rteq_trans; [apply (tshift_comp T sigma tau TT), seq_refl |].
      apply (trel_shift _ _ _ _ HT Hs), seq_refl. }
  replace (readback s (vshift (dcomp sigma tau) w1)) with (readback s (vshift sigma' w1')).
  2:{ symmetry; apply readback_ext; intros k.
      eapply req_trans; [apply (vshift_comp w1 sigma tau W1), seq_refl |].
      apply (vrel_shift _ _ _ _ H1 Hs), seq_refl. }
  replace (readback s (vshift (dcomp sigma tau) w2)) with (readback s (vshift sigma' w2')).
  2:{ symmetry; apply readback_ext; intros k.
      eapply req_trans; [apply (vshift_comp w2 sigma tau W2), seq_refl |].
      apply (vrel_shift _ _ _ _ H2 Hs), seq_refl. }
  apply rreflect_rteq, HT, Hs.
Qed.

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
    apply rif_req; [apply H0 | apply H1 | apply H2 | ..]; auto; intros e.
    assert (HT : trel (evalty t (econs vdummy rho) delta)
                   (evalty t (econs vdummy rho') delta'))
      by (apply H; auto using erel_econs, vrel_dummy).
    erewrite (readback_ty_trel _ _ _ s s' HT Hs),
      (readback_vrel _ _ _ s s' (H1 _ _ _ _ H3 H4) Hs),
      (readback_vrel _ _ _ s s' (H2 _ _ _ _ H3 H4) Hs).
    apply rreflect_rteq, HT, Hs.
  - (* plam *)
    intros r; apply H; [apply erel_venv | apply dscons_seq, dcomp_seq | apply seq_refl];
      auto.
  - (* papp *)
    rewrite (dsubst_seq _ _ d H1), (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
Qed.

Lemma evalty_ext A rho rho' delta delta' :
  erel rho rho' -> seq delta delta' -> trel (evalty A rho delta) (evalty A rho' delta').
Proof. apply eval_ext_all. Qed.

Lemma eval_ext t rho rho' delta delta' :
  erel rho rho' -> seq delta delta' -> vrel (eval t rho delta) (eval t rho' delta').
Proof. apply eval_ext_all. Qed.

(** The [if] of [eval] respects equality. *)
Lemma if_req0 s T T' b b' w1 w1' w2 w2' sigma sigma' :
  trel T T' -> vrel b b' -> vrel w1 w1' -> vrel w2 w2' -> seq sigma sigma' ->
  req (rif (b sigma) (w1 sigma) (w2 sigma) (fun e =>
         rreflect (T sigma)
           (tif (ty_ren S (readback_ty s (tshift sigma T))) e
              (readback s (vshift sigma w1)) (readback s (vshift sigma w2)))))
      (rif (b' sigma') (w1' sigma') (w2' sigma') (fun e =>
         rreflect (T' sigma')
           (tif (ty_ren S (readback_ty s (tshift sigma' T'))) e
              (readback s (vshift sigma' w1')) (readback s (vshift sigma' w2'))))).
Proof.
  intros HT Hb H1 H2 Hs.
  apply rif_req; [apply Hb | apply H1 | apply H2 | ..]; auto; intros e.
  erewrite (readback_ty_trel _ _ _ sigma sigma' HT Hs),
    (readback_vrel _ _ _ sigma sigma' H1 Hs), (readback_vrel _ _ _ sigma sigma' H2 Hs).
  apply rreflect_rteq, HT, Hs.
Qed.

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

Lemma eval_nat_all :
  (forall A rho delta tau, erel rho rho ->
     trel (tshift tau (evalty A rho delta)) (evalty A (venv tau rho) (dcomp tau delta))) /\
  (forall t rho delta tau, erel rho rho ->
     vrel (vshift tau (eval t rho delta)) (eval t (venv tau rho) (dcomp tau delta))).
Proof.
  apply ty_tm_mut; intros; intros s s' Hs; unfold vshift, tshift; simpl; try reflexivity.
  - (* TPath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; apply evalty_ext; [apply erel_venv_comp | apply dscons_seq, dcomp_assoc_seq
      | apply seq_refl]; auto.
  - (* var *) apply H, dcomp_seq; auto using seq_refl.
  - (* tif *)
    assert (HT : trel (tshift tau (evalty t (econs vdummy rho) delta))
                   (evalty t (econs vdummy (venv tau rho)) (dcomp tau delta))).
    { eapply trel_trans; [apply H; auto using erel_econs, vrel_dummy |].
      apply evalty_ext; [| apply seq_refl].
      intros [| n]; [intros ? ? _; reflexivity | apply vrel_shift; [apply H3 | apply seq_refl]]. }
    apply (if_req _ _ _ _ _ _ _ _ _ s s' tau tau HT (H0 _ _ _ H3) (H1 _ _ _ H3)
             (H2 _ _ _ H3)); auto using seq_refl.
    all: first [apply evalty_ext | apply eval_ext]; auto using erel_econs, vrel_dummy, seq_refl.
  - (* plam *)
    intros r; apply eval_ext; [apply erel_venv_comp | apply dscons_seq, dcomp_assoc_seq
      | apply seq_refl]; auto.
  - (* papp *)
    rewrite !dsubst_dcomp, (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
Qed.

Lemma evalty_nat A rho delta tau :
  erel rho rho ->
  trel (tshift tau (evalty A rho delta)) (evalty A (venv tau rho) (dcomp tau delta)).
Proof. apply eval_nat_all. Qed.

Lemma eval_nat t rho delta tau :
  erel rho rho ->
  vrel (vshift tau (eval t rho delta)) (eval t (venv tau rho) (dcomp tau delta)).
Proof. apply eval_nat_all. Qed.
