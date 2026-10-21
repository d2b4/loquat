(** Idempotence of C1b-SNe's normalization function: a well-shaped
    normal form is its own normal form, and so is a well-shaped normal
    type. Evaluation reads a neutral form, under a renaming of its
    dimensions, as itself reflected.

    Source: Written here, following Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Lemma 44
    (idempotence of normalization, p. 12), for the soundness of
    normalization (Decision.v), which Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP 33,
    2023, §7, prove by a Kripke gluing model instead. Departures:
    - Normal forms here are raw terms, so idempotence holds of those
      whose variables are used at their shapes (WellShaped.v).
    - C1b-SNe has a Tait normalization proof already
      (Normalization.v), which gives each term an equal normal form;
      with completeness and this file, that normal form is the one the
      function computes.

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.Completeness, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths_SNe Require Export Completeness.
Import ListNotations.

(** * Readings of the shape of a type *)

Fixpoint rshape (s : shape) (A : rty) : Prop :=
  match s, A with
  | SBool, RTBool => True
  | SPath s, RTPath L _ _ => forall r, rshape s (L r)
  | _, _ => False
  end.

Lemma evalty_rshape A rho delta sigma : rshape (shape_of A) (evalty A rho delta sigma).
Proof. revert rho delta sigma; induction A; simpl; auto. Qed.

(** * Renamings of dimensions *)

Definition isren (delta : stage) : Prop := forall n, exists m, delta n = dvar m.

Lemma isren_dvar : isren dvar.
Proof. intros n; eauto. Qed.

Lemma isren_dcomp sigma delta : isren sigma -> isren delta -> isren (dcomp sigma delta).
Proof. intros Hs Hd n; destruct (Hd n) as [m E]; unfold dcomp; rewrite E; apply Hs. Qed.

Lemma isren_dup delta : isren delta -> isren (dup delta).
Proof.
  intros Hd [| n]; [exists 0; reflexivity |].
  destruct (Hd n) as [m E]; unfold dup; simpl; rewrite E; exists (S m); reflexivity.
Qed.

Lemma dup_stage_seq kappa delta :
  seq (dscons (kappa 0) (dcomp (dcomp kappa dshift) delta)) (dcomp kappa (dup delta)).
Proof.
  intros [| n]; [reflexivity |]; unfold dcomp, dup; simpl.
  rewrite <- dsubst_dcomp; reflexivity.
Qed.

(** * Environments of reflected variables *)

Definition reflects (D : list shape) (rho : nat -> val) : Prop :=
  forall n s, nth_error D n = Some s ->
  exists T : tval, (forall sigma, rshape s (T sigma)) /\
    forall sigma, rho n sigma = rreflect (T sigma) (var n).

Lemma reflects_venv D rho tau : reflects D rho -> reflects D (venv tau rho).
Proof.
  intros H n s Hn; destruct (H n s Hn) as (T & HT & Hr).
  exists (tshift tau T); split; intros sigma; [apply HT | apply Hr].
Qed.

Lemma env_reflects Gamma xi n s :
  nth_error (map shape_of Gamma) n = Some s ->
  exists T : tval, (forall sigma, rshape s (T sigma)) /\
    forall sigma, env Gamma xi n sigma = rreflect (T sigma) (var (xi n)).
Proof.
  revert xi n; induction Gamma as [| A Gamma IH]; intros xi [| n] Hn; simpl in Hn;
    try discriminate.
  - injection Hn as <-; eexists; split; [intros; apply evalty_rshape | intros; reflexivity].
  - apply (IH (fun n => xi (S n)) n Hn).
Qed.

(** * Syntax *)

Lemma ren_id_all :
  (forall A, ty_ren (fun n => n) A = A) /\ (forall t, tm_ren (fun n => n) t = t).
Proof.
  apply ty_tm_mut; intros; simpl; f_equal; auto.
  rewrite (ty_ren_ext _ _ (fun n => n)); [auto | intros []; reflexivity].
Qed.

Lemma ty_ren_S_inj A B : ty_ren S A = ty_ren S B -> A = B.
Proof.
  intros H; apply (f_equal (ty_ren pred)) in H; rewrite !ty_ren_comp in H.
  now rewrite !(ty_ren_ext _ _ (fun n => n)), !(proj1 ren_id_all) in H.
Qed.

Lemma rif_ne e X a1 a2 n : ne e -> rif (RNf (tm_dsubst X e)) a1 a2 n = n (tm_dsubst X e).
Proof. intros H; destruct H; reflexivity. Qed.

(** * Idempotence *)

Theorem eval_normal :
  (forall e, ne e -> forall D s, wsh D e s ->
     forall rho delta sigma, erel rho rho -> reflects D rho -> isren delta -> isren sigma ->
     exists A, rshape s A /\
       req (eval e rho delta sigma) (rreflect A (tm_dsubst (dcomp sigma delta) e))) /\
  (forall s v, nf s v -> forall D, wsh D v s ->
     forall rho delta, erel rho rho -> reflects D rho -> isren delta ->
     readback s (eval v rho delta) = tm_dsubst delta v) /\
  (forall A, nfty A -> forall D, wshty D A ->
     forall rho delta, erel rho rho -> reflects D rho -> isren delta ->
     readback_ty (shape_of A) (evalty A rho delta) = ty_dsubst delta A).
Proof.
  apply normal_mut.
  - (* ne_var *)
    intros n D s Hw rho delta sigma He Hr Hd Hs.
    inversion Hw as [? ? Hn | | | | |]; subst.
    destruct (Hr _ _ Hn) as (T & HT & Hrho).
    exists (T sigma); split; [apply HT |]; simpl; rewrite Hrho; apply req_refl.
  - (* ne_papp *)
    intros e i Hne IH D s Hw rho delta sigma He Hr Hd Hs.
    inversion Hw as [| | | | | ? ? ? Hw']; subst.
    destruct (IH _ _ Hw' _ _ _ He Hr Hd Hs) as ([| L a0 a1] & HA & Heq); [contradiction |].
    destruct (isren_dcomp _ _ Hs Hd i) as [j Ej].
    exists (L (dvar j)); split; [apply HA |].
    simpl; fold (dcomp sigma delta i); rewrite Ej.
    eapply req_trans; [apply rapp_req, Heq |]; apply req_refl.
  - (* ne_if *)
    intros C e v1 v2 HC IHC Hne IHe H1 IH1 H2 IH2 D s Hw rho delta sigma He Hr Hd Hs.
    inversion Hw as [| | | C0 ? ? ? HC0 Hwe Hw1 Hw2 E0 | |]; subst.
    apply ty_ren_S_inj in E0; subst.
    pose proof (isren_dcomp _ _ Hs Hd) as HX.
    pose proof (erel_venv _ _ sigma sigma He (seq_refl _)) as He'.
    destruct (IHe _ _ Hwe _ _ _ He Hr Hd Hs) as ([| L a0 a1] & HA & Heq); [| destruct HA].
    destruct (eval e rho delta sigma) as [e' |] eqn:Ee; simpl in Heq;
      [subst e' | contradiction].
    rewrite eval_if; cbv zeta; rewrite Ee, rif_ne by exact Hne.
    exists (evalty (ty_ren S C) (econs vdummy rho) delta sigma).
    split; [rewrite <- (shape_of_ren S C); apply evalty_rshape |].
    rewrite shape_of_ren.
    (* The motive and the branches are read at the stage as themselves. *)
    replace (readback_ty (shape_of C) (tshift sigma (evalty (ty_ren S C) (econs vdummy rho) delta)))
      with (ty_dsubst (dcomp sigma delta) C).
    2:{ rewrite <- (IHC _ HC0 _ _ He' (reflects_venv _ _ _ Hr) HX); apply readback_ty_ext.
        intros k; apply rteq_sym.
        eapply rteq_trans;
          [apply (evalty_nat _ _ _ _ (erel_econs _ _ _ _ vrel_dummy He)), seq_refl |].
        eapply rteq_trans; [apply evalty_ext; [| apply seq_refl | apply seq_refl] |].
        2: apply evalty_motive, He'.
        intros [| n]; [intros ? ? _; reflexivity | apply vrel_shift; [apply He | apply seq_refl]]. }
    replace (readback (shape_of C) (vshift sigma (eval v1 rho delta)))
      with (tm_dsubst (dcomp sigma delta) v1).
    2:{ rewrite <- (IH1 _ Hw1 _ _ He' (reflects_venv _ _ _ Hr) HX); apply readback_ext; intros k.
        apply req_sym, (eval_nat v1 rho delta sigma He), seq_refl. }
    replace (readback (shape_of C) (vshift sigma (eval v2 rho delta)))
      with (tm_dsubst (dcomp sigma delta) v2).
    2:{ rewrite <- (IH2 _ Hw2 _ _ He' (reflects_venv _ _ _ Hr) HX); apply readback_ext; intros k.
        apply req_sym, (eval_nat v2 rho delta sigma He), seq_refl. }
    simpl; rewrite ty_dsubst_ren; apply req_refl.
  - (* nf_true *) reflexivity.
  - (* nf_false *) reflexivity.
  - (* nf_ne *)
    intros e Hne IHe D Hw rho delta He Hr Hd.
    destruct (IHe _ _ Hw _ _ dvar He Hr Hd isren_dvar) as ([| L a0 a1] & HA & Heq);
      [| destruct HA].
    simpl; destruct (eval e rho delta dvar) as [e' |]; simpl in Heq; [subst e' | contradiction].
    apply tm_dsubst_ext, dcomp_id_l.
  - (* nf_plam *)
    intros s t Hnf IH D Hw rho delta He Hr Hd.
    inversion Hw as [| | | | ? ? Hw' |]; subst.
    simpl; f_equal.
    pose proof (erel_venv _ _ dshift dshift He (seq_refl _)) as He'.
    rewrite <- (IH _ Hw' _ _ He' (reflects_venv _ _ _ Hr) (isren_dup _ Hd)).
    apply readback_ext; intros k; apply req_sym.
    eapply req_trans; [apply eval_stage, He' |].
    apply eval_ext; [| apply seq_sym, dup_stage_seq | apply seq_refl].
    intros n; apply vrel_sym, erel_venv_comp; [exact He | apply seq_refl].
  - (* nfty_bool *) reflexivity.
  - (* nfty_path *)
    intros A a0 a1 HA IHA H0 IH0 H1 IH1 D Hw rho delta He Hr Hd.
    inversion Hw as [| ? ? ? HwA Hw0 Hw1]; subst.
    simpl; f_equal.
    + pose proof (erel_venv _ _ dshift dshift He (seq_refl _)) as He'.
      rewrite <- (IHA _ HwA _ _ He' (reflects_venv _ _ _ Hr) (isren_dup _ Hd)).
      apply readback_ty_ext; intros k; apply rteq_sym.
      eapply rteq_trans; [apply evalty_stage, He' |].
      apply evalty_ext; [| apply seq_sym, dup_stage_seq | apply seq_refl].
      intros n; apply vrel_sym, erel_venv_comp; [exact He | apply seq_refl].
    + apply (IH0 _ Hw0 _ _ He Hr Hd).
    + apply (IH1 _ Hw1 _ _ He Hr Hd).
Qed.

Lemma reflects_env Gamma : reflects (map shape_of Gamma) (env Gamma (fun n => n)).
Proof. intros n s Hn; apply (env_reflects Gamma (fun n => n) n s Hn). Qed.

Theorem norm_nf Gamma A v :
  wsh (map shape_of Gamma) v (shape_of A) -> nf (shape_of A) v -> norm Gamma A v = v.
Proof.
  intros Hw Hv; unfold norm; transitivity (tm_dsubst dvar v); [| apply tm_dsubst_id].
  apply (proj1 (proj2 eval_normal) _ _ Hv _ Hw); auto using env_ext, reflects_env, isren_dvar.
Qed.

Theorem normty_nf Gamma N : wshty (map shape_of Gamma) N -> nfty N -> normty Gamma N = N.
Proof.
  intros Hw HN; unfold normty; transitivity (ty_dsubst dvar N); [| apply ty_dsubst_id].
  apply (proj2 (proj2 eval_normal) _ HN _ Hw); auto using env_ext, reflects_env, isren_dvar.
Qed.
