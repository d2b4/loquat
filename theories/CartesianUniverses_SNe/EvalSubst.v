(** Evaluation of C4-SNe under substitution of dimensions and renaming
    of term variables: the value of a substituted term is the value of
    the term at the composed stage, and that of a renamed term the
    value in the renamed environment.

    Source: Written here, following CartesianPaths_SNe.EvalSubst
    (C1b-SNe), with the cases of the universe, its codes and their
    decoding.

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.EvalLaws.

    License: MIT. *)

From Loquat.CartesianUniverses_SNe Require Export EvalLaws.

(** * Substitution of dimensions *)

Lemma eval_dsubst_all :
  (forall A rho delta tau, erel rho rho ->
     trel (evalty (ty_dsubst tau A) rho delta) (evalty A rho (dcomp delta tau))) /\
  (forall t rho delta tau, erel rho rho ->
     vrel (eval (tm_dsubst tau t) rho delta) (eval t rho (dcomp delta tau))).
Proof.
  apply ty_tm_mut; intros; intros s s' Hs; simpl; try exact I; try reflexivity.
  - (* TPath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; eapply rteq_trans;
      [apply (H _ _ (dup tau)); [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply evalty_ext; [apply erel_venv | apply dcomp_dup_seq | apply seq_refl]; auto.
  - (* TEl *) apply decode_req, H; auto.
  - (* var *) apply H, Hs.
  - (* tif *)
    apply rif_req; [apply H0 | apply H1 | apply H2 | ..]; auto; intros e.
    apply ifneu_req; auto.
    apply H; auto using erel_econs, vrel_dummy.
  - (* plam *)
    intros r; eapply req_trans;
      [apply (H _ _ (dup tau)); [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply eval_ext; [apply erel_venv | apply dcomp_dup_seq | apply seq_refl]; auto.
  - (* papp *)
    rewrite dsubst_dcomp, (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
  - (* cpath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; apply decode_req; eapply req_trans;
      [apply (H _ _ (dup tau)); [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply eval_ext; [apply erel_venv | apply dcomp_dup_seq | apply seq_refl]; auto.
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
  apply ty_tm_mut; intros; intros s s' Hs; simpl; try exact I; try reflexivity.
  - (* TPath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; eapply rteq_trans;
      [apply H; [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply evalty_ext; [intros n; apply vrel_shift; auto | apply dscons_seq, dcomp_seq
      | apply seq_refl]; auto using seq_refl.
  - (* TEl *) apply decode_req, H; auto.
  - (* var *) apply H, Hs.
  - (* tif *)
    apply rif_req; [apply H0 | apply H1 | apply H2 | ..]; auto; intros e.
    apply ifneu_req; auto.
    eapply trel_trans; [apply H; auto using erel_econs, vrel_dummy |].
    apply evalty_ext; [intros [| n]; [apply vrel_dummy | apply H3] | apply seq_refl].
  - (* plam *)
    intros r; eapply req_trans;
      [apply H; [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply eval_ext; [intros n; apply vrel_shift; auto | apply dscons_seq, dcomp_seq
      | apply seq_refl]; auto using seq_refl.
  - (* papp *) rewrite (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
  - (* cpath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; apply decode_req; eapply req_trans;
      [apply H; [apply erel_venv; auto using seq_refl | apply seq_refl] |].
    apply eval_ext; [intros n; apply vrel_shift; auto | apply dscons_seq, dcomp_seq
      | apply seq_refl]; auto using seq_refl.
Qed.

Lemma evalty_ren A xi rho delta :
  erel rho rho -> trel (evalty (ty_ren xi A) rho delta) (evalty A (fun n => rho (xi n)) delta).
Proof. apply eval_ren_all. Qed.

Lemma eval_ren t xi rho delta :
  erel rho rho -> vrel (eval (tm_ren xi t) rho delta) (eval t (fun n => rho (xi n)) delta).
Proof. apply eval_ren_all. Qed.
