(** C1c's gluing relation (Gluing.v) under similarity of readings
    (Similarity.v), and the glued judgments of terms (GluingSemantic.v)
    closed under substitution of dimensions and renaming. A term glued
    to a reading is glued to every reading similar to it, either way,
    since application, path application and the projections preserve
    similarity and similar readings have the same normal form. The
    value of a term substituted by [σ] is similar to the term's value
    at the stage composed with [σ] (EvalSimilar.v), and a glued
    substitution of a context substituted by [σ] glues the context at
    that stage; and so for renaming.

    Source: Written here, toward Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §7.5
    (Theorem 7.4, the fundamental theorem, p. 36, whose proof the paper
    leaves to its Agda development), for the substitutions of
    dimensions in C1c's rules of [com] at path types. C1b's gluing needs
    no such lemma, since its readings of a substituted term are equal,
    not similar, to the substituted readings.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingSemantic,
    CartesianPiSigma.EvalSimilar, CartesianPiSigma.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export GluingSemantic.
From Loquat.CartesianPiSigma Require Import EvalSimilar ContextLaws.
Import ListNotations.

(** * Similar readings *)

Lemma rnormal_sim a b : rsim a b -> rnormal a <-> rnormal b.
Proof.
  destruct a, b; simpl; try (intros []; fail); try (intros E; discriminate E); easy.
Qed.

(** Gluing is invariant under similarity, both ways. *)
Theorem rglue_sim s : forall Delta T u a b, rsim a b ->
  (rglue s Delta T u a <-> rglue s Delta T u b).
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1]; intros Delta T u a b Hab;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1]; simpl; try tauto.
  - rewrite (rnormal_sim _ _ Hab), (rnfo_sim _ _ Hab); tauto.
  - assert (Hs : forall xi x n, rsim (vapp n (rd_ren xi a) x) (vapp n (rd_ren xi b) x))
      by (intros xi x n; exact (proj1 (proj2 (eval_sim n)) _ _ _ _ (rsim_ren xi _ _ Hab) (vsim_refl x))).
    split; intros [Hu H]; split; try exact Hu; intros xi D' Hxi HD b0 x Hx Hb0 n;
      specialize (H xi D' Hxi HD b0 x Hx Hb0 n);
      [exact (proj1 (IH2 _ _ _ _ _ (Hs xi x n)) H) | exact (proj2 (IH2 _ _ _ _ _ (Hs xi x n)) H)].
  - assert (Hs : forall xi x, rsim (vsnd (rd_ren xi a) x) (vsnd (rd_ren xi b) x))
      by (intros xi x; exact (rsim_snd _ _ _ _ (rsim_ren xi _ _ Hab) (vsim_refl x))).
    pose proof (IH1 Delta T1 (fst u) _ _ (rsim_fst _ _ Hab)) as E1.
    split; intros (Hu & H1 & H); split; try exact Hu; split; try tauto;
      intros xi D' Hxi HD x Hx Hb0; specialize (H xi D' Hxi HD x Hx Hb0);
      [exact (proj1 (IH2 _ _ _ _ _ (Hs xi x)) H) | exact (proj2 (IH2 _ _ _ _ _ (Hs xi x)) H)].
  - assert (Hs : forall r n, rsim (vpapp n a r) (vpapp n b r))
      by (intros r n; exact (proj1 (proj2 (proj2 (eval_sim n))) _ _ r Hab)).
    split; intros [Hu H]; split; try exact Hu; intros r n; specialize (H r n);
      [exact (proj1 (IH1 _ _ _ _ _ (Hs r n)) H) | exact (proj2 (IH1 _ _ _ _ _ (Hs r n)) H)].
Qed.

Corollary glue_sim s Delta T u v w : vsim v w -> glue s Delta T u w -> glue s Delta T u v.
Proof. intros Hvw H sigma; exact (proj2 (rglue_sim _ _ _ _ _ _ (Hvw sigma)) (H sigma)). Qed.

(** * Substitution of dimensions *)

(** A glued substitution of a context substituted by [σ] glues the
    context at the stage composed with [σ]. *)
Lemma glue_env_unsubst sigma phi Gamma Delta tau rho delta :
  glue_env (map (csubst sigma) phi) (dctx sigma Gamma) Delta tau rho delta ->
  glue_env phi Gamma Delta tau rho (dcomp delta sigma).
Proof.
  intros (Hs & HD & Hr & H); split; [| split; [exact HD | split; [exact Hr |]]].
  - intros c Hc; unfold dcomp; rewrite <- csubst_comp.
    apply Hs, in_map, Hc.
  - intros n A HA; pose proof (H n _ (in_ctx_dsubst sigma _ _ _ HA)) as G.
    rewrite shape_of_dsubst, ty_dsubst_comp in G; exact G.
Qed.

Theorem glued_has_ty_dsubst sigma phi Gamma t A :
  glued_has_ty phi Gamma t A ->
  glued_has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
Proof.
  intros H Delta tau rho delta Hg n.
  pose proof (H _ _ _ _ (glue_env_unsubst _ _ _ _ _ _ _ Hg) n) as G.
  rewrite shape_of_dsubst, ty_dsubst_comp, tm_dsubst_comp.
  exact (glue_sim _ _ _ _ _ _ (eval_dsubst_sim n t sigma rho delta) G).
Qed.

(** * Renaming *)

(** A glued substitution of a context renamed by [ξ] glues the
    context read through [ξ]. *)
Lemma glue_env_unren xi phi Gamma Gamma' Delta tau rho delta :
  glue_env phi Gamma' Delta tau rho delta -> ren_ok xi Gamma Gamma' ->
  glue_env phi Gamma Delta (fun n => tau (xi n)) (fun n => rho (xi n)) delta.
Proof.
  intros (Hs & HD & Hr & H) Hxi; split; [exact Hs | split; [exact HD | split; [intros k; apply Hr |]]].
  intros n A HA; pose proof (H _ _ (Hxi n A HA)) as G.
  rewrite shape_of_ren, ty_dsubst_ren, ty_subst_ren in G; exact G.
Qed.

Theorem glued_has_ty_ren xi phi Gamma Gamma' t A :
  glued_has_ty phi Gamma t A -> ren_ok xi Gamma Gamma' ->
  glued_has_ty phi Gamma' (tm_ren xi t) (ty_ren xi A).
Proof.
  intros H Hxi Delta tau rho delta Hg n.
  pose proof (H _ _ _ _ (glue_env_unren _ _ _ _ _ _ _ _ Hg Hxi) n) as G.
  rewrite shape_of_ren, ty_dsubst_ren, ty_subst_ren, tm_dsubst_ren, tm_subst_ren.
  exact (glue_sim _ _ _ _ _ _ (eval_ren_sim n t xi rho delta) G).
Qed.
