(** C2's gluing relation (Gluing.v) under similarity of readings
    (Similarity.v), and the glued judgments of terms (GluingSemantic.v)
    closed under substitution of dimensions and renaming. A term glued
    to a reading is glued to every reading similar to it, either way,
    since application, path application, the projections and [unglue]
    preserve similarity and similar readings have the same normal form.
    The value of a term substituted by [σ] is similar to the term's
    value at the stage composed with [σ] (EvalSimilar.v), and a glued
    substitution of a context substituted by [σ] glues the context at
    that stage; and so for renaming. Part (d6c6a) of C2's Dec
    (docs/plans/c2-dec.md).

    Source: Written here, following C1c's GluingSim.v (CartesianPiSigma),
    and through it Hu, Jang and Pientka, Normalization by evaluation for
    modal dependent type theory, JFP 33, 2023, §7.5 (Theorem 7.4, the
    fundamental theorem, p. 36). Departures: the clause of a Glue type
    is preserved through [rsim_unglue], and a substituted type's shape,
    which keeps the substituted cofibrations, has the type's skeleton
    ([rglued_skel]). The paper has no dimensions, so neither their
    substitution nor similarity of readings: its counterpart is the
    monotonicity of its model in restricted weakenings (Lemma 7.1,
    p. 33), as for renaming here.

    System: CartesianGlue. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue Require Export GluingSemantic.
From Loquat.CartesianGlue Require Import EvalSimilar ContextLaws.
Import ListNotations.

(** * Similar readings *)

Lemma rnormal_sim a b : rsim a b -> rnormal a <-> rnormal b.
Proof.
  destruct a, b; simpl; try (intros []; fail); try (intros E; discriminate E); easy.
Qed.

(** Gluing is invariant under similarity, both ways. *)
Theorem rglued_sim s : forall Delta T u a b, rsim a b ->
  (rglued s Delta T u a <-> rglued s Delta T u b).
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c s1 IH1 s2 IH2];
    intros Delta T u a b Hab;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | d T1 f B]; cbn [rglued]; try tauto;
    apply and_iff_compat_l.
  - rewrite (rnormal_sim _ _ Hab), (rnfo_sim _ _ Hab); tauto.
  - assert (Hs : forall xi x n, rsim (vapp n (rd_ren xi a) x) (vapp n (rd_ren xi b) x))
      by (intros xi x n;
          exact (proj1 (proj2 (proj2 (eval_sim n))) _ _ _ _ (rsim_ren xi _ _ Hab) (vsim_refl x))).
    split; intros H xi D' Hxi HD b0 x Hxr Hx n; specialize (H xi D' Hxi HD b0 x Hxr Hx n);
      [exact (proj1 (IH2 _ _ _ _ _ (Hs xi x n)) H) | exact (proj2 (IH2 _ _ _ _ _ (Hs xi x n)) H)].
  - assert (Hs : forall xi x, rsim (vsnd (rd_ren xi a) x) (vsnd (rd_ren xi b) x))
      by (intros xi x; exact (rsim_snd _ _ _ _ (rsim_ren xi _ _ Hab) (vsim_refl x))).
    rewrite (IH1 Delta T1 (fst u) _ _ (rsim_fst _ _ Hab)); apply and_iff_compat_l.
    split; intros H xi D' Hxi HD x Hxr Hx; specialize (H xi D' Hxi HD x Hxr Hx);
      [exact (proj1 (IH2 _ _ _ _ _ (Hs xi x)) H) | exact (proj2 (IH2 _ _ _ _ _ (Hs xi x)) H)].
  - assert (Hs : forall r n, rsim (vpapp n a r) (vpapp n b r))
      by (intros r n; exact (proj1 (proj2 (proj2 (proj2 (eval_sim n)))) _ _ r Hab)).
    split; intros H r n; specialize (H r n);
      [exact (proj1 (IH1 _ _ _ _ _ (Hs r n)) H) | exact (proj2 (IH1 _ _ _ _ _ (Hs r n)) H)].
  - destruct (decide [] d); [exact (IH1 _ _ _ _ _ Hab) |].
    exact (IH2 _ _ _ _ _ (rsim_unglue _ _ Hab)).
Qed.

Corollary glued_sim s Delta T u v w : vsim v w -> glued s Delta T u w -> glued s Delta T u v.
Proof. intros Hvw H sigma; exact (proj2 (rglued_sim _ _ _ _ _ _ (Hvw sigma)) (H sigma)). Qed.

(** * Substitution of dimensions *)

(** A glued substitution of a context substituted by [σ] glues the
    context at the stage composed with [σ]. *)
Lemma glued_env_unsubst sigma phi Gamma Delta tau rho delta :
  glued_env (map (csubst sigma) phi) (dctx sigma Gamma) Delta tau rho delta ->
  glued_env phi Gamma Delta tau rho (dcomp delta sigma).
Proof.
  intros (Hs & HD & Hr & H); split; [| split; [exact HD | split; [exact Hr |]]].
  - intros c Hc; unfold dcomp; rewrite <- csubst_comp.
    apply Hs, in_map, Hc.
  - intros n A HA; pose proof (H n _ (in_ctx_dsubst sigma _ _ _ HA)) as G.
    rewrite ty_dsubst_comp in G; intros sigma'.
    refine (proj1 (rglued_skel _ _ _ _ _ _ _) (G sigma')); apply shape_skel_of_dsubst.
Qed.

Theorem glued_has_ty_dsubst sigma phi Gamma t A :
  glued_has_ty phi Gamma t A ->
  glued_has_ty (map (csubst sigma) phi) (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
Proof.
  intros H Delta tau rho delta Hg n.
  pose proof (H _ _ _ _ (glued_env_unsubst _ _ _ _ _ _ _ Hg) n) as G.
  rewrite ty_dsubst_comp, tm_dsubst_comp.
  refine (glued_sim _ _ _ _ _ _ (eval_dsubst_sim n t sigma rho delta) _); intros sigma'.
  refine (proj1 (rglued_skel _ _ _ _ _ _ _) (G sigma')); symmetry; apply shape_skel_of_dsubst.
Qed.

(** * Renaming *)

(** A glued substitution of a context renamed by [ξ] glues the
    context read through [ξ]. *)
Lemma glued_env_unren xi phi Gamma Gamma' Delta tau rho delta :
  glued_env phi Gamma' Delta tau rho delta -> ren_ok xi Gamma Gamma' ->
  glued_env phi Gamma Delta (fun n => tau (xi n)) (fun n => rho (xi n)) delta.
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
  pose proof (H _ _ _ _ (glued_env_unren _ _ _ _ _ _ _ _ Hg Hxi) n) as G.
  rewrite shape_of_ren, ty_dsubst_ren, ty_subst_ren, tm_dsubst_ren, tm_subst_ren.
  exact (glued_sim _ _ _ _ _ _ (eval_ren_sim n t xi rho delta) G).
Qed.
