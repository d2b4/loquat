(** Laws of C4-SNe's evaluation: it respects equality of environments
    and of stages, and it is natural in the stage, so that a value
    shifted by a substitution of dimensions is the value at the
    composed stage.

    Source: Written here, following CartesianPaths_SNe.EvalLaws
    (C1b-SNe), with the cases of the universe, its codes and their
    decoding, and the neutral [if] read back with the fuel of its
    readings, which equal readings share.

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.DomainLaws,
    CartesianUniverses_SNe.Evaluation.

    License: MIT. *)

From Loquat.CartesianUniverses_SNe Require Export DomainLaws Evaluation.

(** * The neutral [if] *)

Lemma ifneu_req T T' w1 w1' w2 w2' sigma sigma' e :
  trel T T' -> vrel w1 w1' -> vrel w2 w2' -> seq sigma sigma' ->
  req (ifneu T w1 w2 sigma e) (ifneu T' w1' w2' sigma' e).
Proof.
  intros HT H1 H2 Hs; unfold ifneu.
  rewrite (rdepth_rteq _ _ (HT _ _ Hs)), (vdepth_req _ _ (H1 _ _ Hs)),
    (vdepth_req _ _ (H2 _ _ Hs)), (readback_ty_trel _ _ _ _ _ HT Hs),
    (readback_vrel _ _ _ _ _ _ _ HT H1 Hs), (readback_vrel _ _ _ _ _ _ _ HT H2 Hs).
  apply rreflect_rteq, HT, Hs.
Qed.

Lemma ifneu_shift T w1 w2 sigma tau e :
  trel T T -> vrel w1 w1 -> vrel w2 w2 ->
  req (ifneu T w1 w2 (dcomp sigma tau) e)
    (ifneu (tshift tau T) (vshift tau w1) (vshift tau w2) sigma e).
Proof.
  intros HT H1 H2; unfold ifneu, tshift at 1 3 4 5 6, vshift at 1 2 4 6.
  rewrite (readback_ty_ext _ _ _ (fun k => tshift_comp T sigma tau HT k k (seq_refl k))),
    (readback_ext _ _ _ _ _ (fun k => tshift_comp T sigma tau HT k k (seq_refl k))
       (fun k => vshift_comp w1 sigma tau H1 k k (seq_refl k))),
    (readback_ext _ _ _ _ _ (fun k => tshift_comp T sigma tau HT k k (seq_refl k))
       (fun k => vshift_comp w2 sigma tau H2 k k (seq_refl k))).
  apply req_refl.
Qed.

(** * Evaluation respects equality *)

Lemma eval_ext_all :
  (forall A rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     trel (evalty A rho delta) (evalty A rho' delta')) /\
  (forall t rho rho' delta delta', erel rho rho' -> seq delta delta' ->
     vrel (eval t rho delta) (eval t rho' delta')).
Proof.
  apply ty_tm_mut; intros; intros s s' Hs; simpl; try exact I; try reflexivity.
  - (* TPath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; apply H; [apply erel_venv | apply dscons_seq, dcomp_seq | apply seq_refl];
      auto.
  - (* TEl *) apply decode_req, H; auto.
  - (* var *) apply H, Hs.
  - (* tif *)
    apply rif_req; [apply H0 | apply H1 | apply H2 | ..]; auto; intros e.
    apply ifneu_req; auto.
    apply H; auto using erel_econs, vrel_dummy.
  - (* plam *)
    intros r; apply H; [apply erel_venv | apply dscons_seq, dcomp_seq | apply seq_refl];
      auto.
  - (* papp *)
    rewrite (dsubst_seq _ _ d H1), (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
  - (* cpath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; apply decode_req, H;
      [apply erel_venv | apply dscons_seq, dcomp_seq | apply seq_refl]; auto.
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

Lemma eval_nat_all :
  (forall A rho delta tau, erel rho rho ->
     trel (tshift tau (evalty A rho delta)) (evalty A (venv tau rho) (dcomp tau delta))) /\
  (forall t rho delta tau, erel rho rho ->
     vrel (vshift tau (eval t rho delta)) (eval t (venv tau rho) (dcomp tau delta))).
Proof.
  apply ty_tm_mut; intros; intros s s' Hs; unfold vshift, tshift; simpl;
    try exact I; try reflexivity.
  - (* TPath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; apply evalty_ext; [apply erel_venv_comp | apply dscons_seq, dcomp_assoc_seq
      | apply seq_refl]; auto.
  - (* TEl *) apply decode_req, H; auto.
  - (* var *) apply H, dcomp_seq; auto using seq_refl.
  - (* tif *)
    assert (HT : trel (tshift tau (evalty t (econs vdummy rho) delta))
                   (evalty t (econs vdummy (venv tau rho)) (dcomp tau delta))).
    { eapply trel_trans; [apply H; auto using erel_econs, vrel_dummy |].
      apply evalty_ext; [| apply seq_refl].
      intros [| n]; [intros ? ? _; reflexivity | apply vrel_shift; [apply H3 | apply seq_refl]]. }
    apply rif_req; [apply (H0 _ _ _ H3) | apply (H1 _ _ _ H3) | apply (H2 _ _ _ H3) | ];
      auto; intros e.
    eapply req_trans; [apply ifneu_shift | apply ifneu_req; auto].
    + apply evalty_ext; auto using erel_econs, vrel_dummy, seq_refl.
    + apply eval_ext; auto using seq_refl.
    + apply eval_ext; auto using seq_refl.
  - (* plam *)
    intros r; apply eval_ext; [apply erel_venv_comp | apply dscons_seq, dcomp_assoc_seq
      | apply seq_refl]; auto.
  - (* papp *)
    rewrite !dsubst_dcomp, (dsubst_seq _ _ _ Hs); apply rapp_req, H; auto.
  - (* cpath *)
    split; [| split; [apply H0 | apply H1]; auto].
    intros r; apply decode_req, eval_ext; [apply erel_venv_comp
      | apply dscons_seq, dcomp_assoc_seq | apply seq_refl]; auto.
Qed.

Lemma evalty_nat A rho delta tau :
  erel rho rho ->
  trel (tshift tau (evalty A rho delta)) (evalty A (venv tau rho) (dcomp tau delta)).
Proof. apply eval_nat_all. Qed.

Lemma eval_nat t rho delta tau :
  erel rho rho ->
  vrel (vshift tau (eval t rho delta)) (eval t (venv tau rho) (dcomp tau delta)).
Proof. apply eval_nat_all. Qed.
