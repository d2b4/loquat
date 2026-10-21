(** C1b-SNe's evaluation commutes with substitution of dimensions,
    which it folds into the stage, and with renaming of term variables,
    which it folds into the environment.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §5.3
    (p. 21), whose evaluation commutes with the modal transformations of
    its domain as this one does with substitutions of dimensions.
    Departure: each law holds up to pointwise equality of stages and
    readings (C1b's ReadingLaws.v).

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.EvalLaws.

    License: MIT. *)

From Loquat.CartesianPaths_SNe Require Export EvalLaws.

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
    apply H; auto using erel_econs, vrel_dummy.
  - (* plam *)
    intros r; eapply req_trans;
      [apply (H _ _ (dup tau)); [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply eval_ext; [apply erel_venv | apply dcomp_dup_seq | apply seq_refl]; auto.
  - (* papp *)
    rewrite dsubst_dcomp, (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
Qed.

Lemma evalty_dsubst A rho delta tau :
  erel rho rho -> trel (evalty (ty_dsubst tau A) rho delta) (evalty A rho (dcomp delta tau)).
Proof. apply eval_dsubst_all. Qed.

Lemma eval_dsubst t rho delta tau :
  erel rho rho -> vrel (eval (tm_dsubst tau t) rho delta) (eval t rho (dcomp delta tau)).
Proof. apply eval_dsubst_all. Qed.

(** * Renaming of term variables *)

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
    eapply trel_trans; [apply H; auto using erel_econs, vrel_dummy |].
    apply evalty_ext; [intros [| n]; [apply vrel_dummy | apply H3] | apply seq_refl].
  - (* plam *)
    intros r; eapply req_trans;
      [apply H; [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply eval_ext; [intros n; apply vrel_shift; auto | apply dscons_seq, dcomp_seq
      | apply seq_refl]; auto using seq_refl.
  - (* papp *) rewrite (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
Qed.

Lemma evalty_ren A xi rho delta :
  erel rho rho -> trel (evalty (ty_ren xi A) rho delta) (evalty A (fun n => rho (xi n)) delta).
Proof. apply eval_ren_all. Qed.

Lemma eval_ren t xi rho delta :
  erel rho rho -> vrel (eval (tm_ren xi t) rho delta) (eval t (fun n => rho (xi n)) delta).
Proof. apply eval_ren_all. Qed.
