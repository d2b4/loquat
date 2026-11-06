(** What the clauses of C4's gluing family (Gluing.v) read of two closures
    at pointwise equal environments and equal stages: the type's reading,
    a glued term's base and universe clauses, and an argument at a part;
    those at the parts of a type former are instances of the agreement
    (GluingAgreePair.v, GluingAgreeGlue.v). Part (n4b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, for the clauses of Gluing.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingInversion,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeGlueCodes.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export GluingInversion.
From Loquat.CartesianUniverses Require Import NbeSemDsubst NbeGlueCodes.

(** * Readings *)

Lemma rnormal_req a b : req a b -> rnormal a -> rnormal b.
Proof. intros [H1 H2]; destruct a, b; cbn in *; easy. Qed.

Lemma gnf_ext Gamma T u c c' : comp_eq c c' -> gnf Gamma T u c -> gnf Gamma T u c'.
Proof.
  intros E H m; destruct (H m) as [Hn Ht]; split; [exact (rnormal_req _ _ (E m dvar) Hn) |].
  intros t Ht'; apply Ht; rewrite (rnfo_req _ _ (E m dvar)); exact Ht'.
Qed.

Lemma tyof_ext A rho rho' delta delta' Gamma T : ceenv rho rho' -> seq delta delta' ->
  tyof A rho delta Gamma T -> tyof A rho' delta' Gamma T.
Proof.
  intros Er Ed (N & (m & Hm) & H); exists N; split; [exists m | exact H].
  rewrite <- (readback_ty_ext m A (cat rho m) (cat rho' m) delta delta'); [exact Hm | | exact Ed].
  intros k s; apply Er.
Qed.

Lemma tyof_iff A rho rho' delta delta' Gamma T : ceenv rho rho' -> seq delta delta' ->
  tyof A rho delta Gamma T <-> tyof A rho' delta' Gamma T.
Proof.
  intros Er Ed; split; apply tyof_ext; [exact Er | exact Ed | exact (ceenv_sym _ _ Er) | exact (seq_sym _ _ Ed)].
Qed.

(** Σ's clause asks the first projection at every renaming; the family at
    it reads the identity's. *)
Lemma gsigma_guard A rho delta c : cereg rho -> creg c ->
  (forall xi, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) (cren xi (cfst c)) (cren xi (cfst c))) ->
  cper A (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta) (cfst c) (cfst c).
Proof.
  intros Gr Rc H.
  exact (cper_ext _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) (comp_eq_ren_id _) (comp_eq_ren_id _)
    (creg_fst _ Rc) (creg_fst _ Rc) (H _)).
Qed.

(** * The clauses, between two closures *)

Lemma gty_same_sym P Q : gty_same P Q -> gty_same Q P.
Proof. intros H Gamma T; symmetry; apply H. Qed.

Lemma gtm_same_sym E F : gtm_same E F -> gtm_same F E.
Proof. intros H Gamma T u c; symmetry; apply H. Qed.

Lemma gty_same_by P P' Q Q' : gty_same P Q -> gty_same P' Q' -> gty_same Q Q' -> gty_same P P'.
Proof. intros H H' S Gamma T; rewrite (H Gamma T), (H' Gamma T); apply S. Qed.

Lemma gtm_same_by E E' F F' : gtm_same E F -> gtm_same E' F' -> gtm_same F F' -> gtm_same E E'.
Proof. intros H H' S Gamma T u c; rewrite (H Gamma T u c), (H' Gamma T u c); apply S. Qed.

Section Move.
  Variables (rho rho' : cenv) (delta delta' : stage).
  Hypothesis Gr : cereg rho.
  Hypothesis Gr' : cereg rho'.
  Hypothesis Er : ceenv rho rho'.
  Hypothesis Ed : seq delta delta'.

  Lemma gbase_move A Gamma T u c :
    gbase A rho delta Gamma T u c -> gbase A rho' delta' Gamma T u c.
  Proof.
    intros (Rc & Hu & Ht); split; [exact Rc | split; [exact Hu |]].
    exact (tyof_ext _ _ _ _ _ _ _ Er Ed Ht).
  Qed.

  Lemma cper_part A xi s x :
    cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
    cper A (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') x x.
  Proof.
    apply cper_eenv.
    - exact (cereg_ren _ _ (cereg_shift _ _ Gr)).
    - exact (cereg_ren _ _ (cereg_shift _ _ Gr')).
    - exact (ceenv_ren _ _ _ (ceenv_shift _ _ _ Er)).
    - exact (dcomp_seq _ _ _ _ (seq_refl _) Ed).
  Qed.

  Lemma guniv_move G j Gamma T u c :
    guniv_tm G j rho delta Gamma T u c -> guniv_tm G j rho' delta' Gamma T u c.
  Proof.
    intros (Hb0 & H1 & H2); split; [exact (gbase_move _ _ _ _ _ Hb0) | split; [| exact H2]].
    intros m t Hr; apply (H1 m t); rewrite <- Hr; apply readback_ext.
    - intros k s; apply Er.
    - exact Ed.
    - intros s; apply req_refl.
  Qed.
End Move.

