(** The clauses of C4's gluing family (GluingClauses.v) under a renaming
    of term variables into a well-formed context: what a clause reads of
    the renamed environment, the parts of a Π or Σ type, whose relations
    are those of the renaming's composite, and the universes'. The
    family's closure under renaming (GluingFamilyRen.v) reads them.
    Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingRenaming.v and
    GluingTypesRen.v (CartesianCircle).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingRenaming,
    CartesianUniverses.NfOfRen,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.EvalRen,
    CartesianUniverses.RenLaws, CartesianUniverses.Renaming,
    CartesianUniverses.ContextLaws, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.NbeSemDsubst, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingRenaming.
From Loquat.CartesianUniverses Require Import NfOfRen NbeRenLaws EvalRen RenLaws Renaming
  ContextLaws SyntaxLaws NbeSemDsubst.
Import ListNotations.

Lemma gbase_ren xi A rho delta Gamma Delta T u c : ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  gbase A rho delta Gamma T u c ->
  gbase A (cenv_ren xi rho) delta Delta (ty_ren xi T) (tm_ren xi u) (cren xi c).
Proof.
  intros Hxi HD (Rc & Hu & Ht); split; [exact (creg_ren _ _ Rc) | split].
  - exact (has_ty_ren _ _ _ _ _ _ Hxi HD Hu).
  - exact (tyof_ren _ _ _ _ _ _ _ Hxi HD Ht).
Qed.

(** The closure of a Π or Σ type's part, renamed once and then again, is
    the part at the composite. *)
Lemma ceenv_part_ren xi z s rho :
  ceenv (cenv_ren (fun n => z (xi n)) (cenv_shift s rho)) (cenv_ren z (cenv_shift s (cenv_ren xi rho))).
Proof. exact (ceenv_sym _ _ (ceenv_ren_comp z xi (cenv_shift s rho))). Qed.

(** An argument at the renamed part is one at the composite. *)
Lemma cper_part_ren xi z s A rho delta x : cereg rho ->
  cper A (cenv_ren z (cenv_shift s (cenv_ren xi rho))) (dcomp s delta) x x ->
  cper A (cenv_ren (fun n => z (xi n)) (cenv_shift s rho)) (dcomp s delta) x x.
Proof.
  intros Gr; apply cper_eenv.
  - exact (cereg_ren _ _ (cereg_shift _ _ (cereg_ren _ _ Gr))).
  - exact (cereg_ren _ _ (cereg_shift _ _ Gr)).
  - exact (ceenv_sym _ _ (ceenv_part_ren xi z s rho)).
  - apply seq_refl.
Qed.

Lemma gfam_ren xi A rho delta PA EA PB Gamma Delta T1 T2 : cereg rho -> ren_ok xi Gamma Delta ->
  gfam A rho delta PA EA PB Gamma T1 T2 ->
  gfam A (cenv_ren xi rho) delta (fun z => PA (fun n => z (xi n))) (fun z => EA (fun n => z (xi n)))
    (fun z => PB (fun n => z (xi n))) Delta (ty_ren xi T1) (ty_ren (up_ren xi) T2).
Proof.
  intros Gr Hxi [Ht H]; split; [exact (gty_rel_ren _ _ _ _ _ _ _ Gr Hxi Ht) |]; intros s z Theta Hz HT.
  destruct (H s (fun n => z (xi n)) Theta (ren_ok_comp _ _ _ _ _ (ren_ok_dsubst s _ _ _ Hxi) Hz) HT) as [H1 H2].
  rewrite ty_dsubst_ren, ty_ren_comp; split; [exact H1 |].
  intros b x Hx Hb Hy.
  rewrite ty_dsubst_ren, ty_ren_comp, (ty_ren_ext (ty_dsubst s T2) _ (up_ren (fun n => z (xi n))))
    by (intros [| n]; reflexivity).
  exact (H2 b x (cper_part_ren _ _ _ _ _ _ _ Gr Hx) Hb Hy).
Qed.

Section Universe.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.
  Hypothesis Gren : forall j, j < l -> forall A rho delta Gamma Delta T xi,
    cereg rho -> ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    G j A rho delta Gamma T -> G j A (cenv_ren xi rho) delta Delta (ty_ren xi T).

  Lemma guniv_ren xi j rho delta Gamma Delta T u c : j < l ->
    ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    guniv_tm G j rho delta Gamma T u c ->
    guniv_tm G j (cenv_ren xi rho) delta Delta (ty_ren xi T) (tm_ren xi u) (cren xi c).
  Proof.
    intros Hj Hxi HD (Hb & H1 & H2 & H3); pose proof (proj1 Hb) as Rc.
    split; [exact (gbase_ren _ _ _ _ _ _ _ _ _ Hxi HD Hb) | split; [| split]].
    - intros m t Hr.
      change (readback m (TU j) (renv xi (cat rho m)) delta (vren xi (c m)) = Some t) in Hr.
      rewrite readback_vren in Hr.
      destruct (readback m (TU j) (cat rho m) delta (c m)) as [t0 |] eqn:E; cbn in Hr; [| discriminate].
      injection Hr as <-; exact (nf_of_ren _ _ _ _ _ _ Hxi HD (H1 m t0 E)).
    - intros A' delta' Hc.
      refine (Gext j Hj _ _ _ _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_code_ren xi c dvar)) (seq_refl _)
        (Gren j Hj _ _ _ _ _ _ _ _ Hxi HD (H2 _ _ (proj1 (ccode_ren _ _ _ _ _) Hc)))).
      + exact (cereg_ren _ _ (cereg_code _ _ Rc)).
      + exact (cereg_code _ _ (creg_ren _ _ Rc)).
      + exact (cereg_code _ _ Rc).
    - intros e He; destruct (ccne_ren_inv _ _ _ _ He) as (e0 & Hc & ->); rewrite unlift_ren.
      exact (proj1 (proj2 (proj2 nf_of_ren_all)) _ _ _ (H3 e0 Hc) _ _ Hxi HD).
  Qed.
End Universe.
