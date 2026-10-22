(** The Kan predicate of C1c's completeness model at a line valid at
    judgment level: compositions in [A[τ]] under [ρ] and [A'[τ']] under
    [ρ'] satisfy [ckan_at] when [τ] and [τ'] are related at the line's
    context at every point of the line. The predicate is proved by
    induction on the size of the line, from its case at each type
    former (NbeKan.v, NbeKanPath.v, NbeKanSigma.v, NbeKanPi.v), which
    ask it at lines whose dimensions are substituted (the line's
    dimensions exchanged, at path types; a dimension inserted, at the
    domain of Π and the first component of Σ). The semantic judgments
    are not closed under substitutions of dimensions, since the terms
    of a related substitution may use a dimension the type does not,
    so the induction takes the validity of the line, and of its
    components, at every substitution of dimensions ([ckv]); the
    typing rules have it, since typing is closed under them
    (DimStability.v's [judg_dsubst]). This file states the predicate,
    the validity, the hypotheses of the predicate moved along a step of
    the line, a renaming and a weakening, its case at a line with a
    dimension inserted, and the cases at [bool], at path types and at
    Σ; NbeKanLinePi.v proves the case at Π, and NbeKanLineAll.v the
    predicate at every valid line.

    Source: Written here, following C1c's OpenKan.v, whose Kan property
    of every type ([kan_comp]) is proved by induction on the type, after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19 (1) (p. 23), read in the completeness model of
    NbePer.v at judgment level (NbeSemJudg.v).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeKanPath, CartesianPiSigma.NbeKanSigma,
    CartesianPiSigma.NbeSemPath,
    CartesianPiSigma.SubstLaws, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianPiSigma Require Export NbeKanPath.
From Loquat.CartesianPiSigma Require Import NbeSemPath NbeKanSigma SubstLaws.
Import ListNotations.

(** * Validity at every substitution of dimensions *)

(** [ckv φ Γ A A']: [A] and [A'] are equal types in [Γ] under [φ] at
    every substitution of dimensions, and so are their components, the
    family of Π and Σ in the context extended by the left domain. *)
Fixpoint ckv (phi : list cof) (Gamma : list ty) (A A' : ty) {struct A} : Prop :=
  (forall zeta, csem_ty_eq (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma)
     (ty_dsubst zeta A) (ty_dsubst zeta A')) /\
  match A, A' with
  | TBool, TBool => True
  | TPi A B, TPi A' B' => ckv phi Gamma A A' /\ ckv phi (A :: Gamma) B B'
  | TSigma A B, TSigma A' B' => ckv phi Gamma A A' /\ ckv phi (A :: Gamma) B B'
  | TPath A _ _, TPath A' _ _ => ckv (cshift_ctx phi) (dshift_ctx Gamma) A A'
  | _, _ => False
  end.

(** The left side of a valid pair is valid. *)
Lemma ckv_l A : forall phi Gamma A', ckv phi Gamma A A' -> ckv phi Gamma A A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    intros phi Gamma A' (H & K); (split; [intros zeta; exact (csem_ty_wf_l _ _ _ _ (H zeta)) |]);
    destruct A'; simpl in K; try contradiction; try exact I.
  - split; [exact (IHA _ _ _ (proj1 K)) | exact (IHB _ _ _ (proj2 K))].
  - split; [exact (IHA _ _ _ (proj1 K)) | exact (IHB _ _ _ (proj2 K))].
  - exact (IHA _ _ _ K).
Qed.

(** * The predicate *)

(** [ckan_line φ Γ A A']: [A[τ]] under [ρ] and [A'[τ']] under [ρ'] are
    Kan at [δ] when [φ] holds and [τ] and [τ'] are related at [Γ] at
    every point of the line, at every stage after [δ]. *)
Definition ckan_line (phi : list cof) (Gamma : list ty) (A A' : ty) : Prop :=
  forall delta tau rho tau' rho', cereg rho -> cereg rho' ->
  (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi) ->
  (forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
     tau' (cenv_shift sigma rho')) ->
  ckan_at (ty_subst tau A) (ty_subst tau' A') rho rho' delta.

(** * The case at [bool] *)

Lemma ckan_line_bool phi Gamma A' : ckan_line phi Gamma TBool A'.
Proof. intros delta tau rho tau' rho' G G' _ _; exact (ckan_bool _ _ _ _ G G'). Qed.

(** * The hypotheses moved along the line *)

(** Substitutions related at every point of a line under shifted
    environments stay related under environments shifted twice. *)
Lemma csub_per_line_shift Gamma delta tau rho tau' rho' sigma s x : cereg rho -> cereg rho' ->
  (forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
     tau' (cenv_shift sigma rho')) ->
  csub_per Gamma (dscons x (dcomp (dcomp s sigma) delta)) tau (cenv_shift s (cenv_shift sigma rho))
    tau' (cenv_shift s (cenv_shift sigma rho')).
Proof.
  intros G G' Ht.
  exact (csub_per_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ (cereg_shift _ _ G))
    (cereg_shift _ _ G') (cereg_shift _ _ (cereg_shift _ _ G'))
    (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G'))
    (seq_refl _) (Ht (dcomp s sigma) x)).
Qed.

(** The hypotheses of [ckan_line] hold along a step [σ] of the line
    and a renaming [ξ]. *)
Lemma sat_line_comp phi delta sigma :
  (forall s x, Instances.sat (dscons x (dcomp s delta)) phi) ->
  forall s x, Instances.sat (dscons x (dcomp s (dcomp sigma delta))) phi.
Proof.
  intros Hs s x.
  exact (InstanceLaws.sat_seq _ _ _ (dscons_seq _ _ _ (dcomp_assoc s sigma delta)) (Hs (dcomp s sigma) x)).
Qed.

Lemma csub_per_line_kripke Gamma delta tau rho tau' rho' xi sigma : cereg rho -> cereg rho' ->
  (forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau (cenv_shift s rho) tau' (cenv_shift s rho')) ->
  forall s x, csub_per Gamma (dscons x (dcomp s (dcomp sigma delta))) tau
    (cenv_shift s (cenv_ren xi (cenv_shift sigma rho))) tau' (cenv_shift s (cenv_ren xi (cenv_shift sigma rho'))).
Proof.
  intros G G' Ht s x.
  assert (G1 : cereg (cenv_shift (dcomp s sigma) rho)) by apply cereg_shift, G.
  assert (G1' : cereg (cenv_shift (dcomp s sigma) rho')) by apply cereg_shift, G'.
  refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dcomp_id_dscons_seq x s sigma delta)
    (csub_per_kripke _ _ _ _ _ _ xi dvar G1 G1' (Ht (dcomp s sigma) x))).
  all: try (apply cereg_ren, cereg_shift; assumption).
  all: try (apply cereg_shift, cereg_ren, cereg_shift; assumption).
  - exact (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_shift_id _ G1)) (ceenv_ren_shift xi s sigma rho G)).
  - exact (ceenv_trans _ _ _ (ceenv_ren _ _ _ (ceenv_shift_id _ G1')) (ceenv_ren_shift xi s sigma rho' G')).
Qed.

(** And under environments extended by any computations, the
    substitutions renamed past them. *)
Lemma csub_per_line_wk Gamma delta tau rho tau' rho' e e' : cereg rho -> cereg rho' -> creg e -> creg e' ->
  (forall s x, csub_per Gamma (dscons x (dcomp s delta)) tau (cenv_shift s rho) tau' (cenv_shift s rho')) ->
  forall s x, csub_per Gamma (dscons x (dcomp s delta)) (fun k => tm_ren S (tau k)) (cenv_shift s (ccons e rho))
    (fun k => tm_ren S (tau' k)) (cenv_shift s (ccons e' rho')).
Proof.
  intros G G' R R' Ht s x.
  assert (G1 : cereg (cenv_shift s rho)) by apply cereg_shift, G.
  assert (G1' : cereg (cenv_shift s rho')) by apply cereg_shift, G'.
  refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ _ _ _ (ceenv_shift_ccons s e rho) (ceenv_shift_ccons s e' rho')
    (seq_refl _) (csub_per_wk _ _ _ _ _ _ _ _ G1 G1' (creg_shift _ _ R) (creg_shift _ _ R') (Ht s x))).
  all: apply cereg_ccons || apply cereg_shift, cereg_ccons; auto using creg_shift.
Qed.

(** * The case at a line with a dimension inserted *)

(** The line [A] with a dimension inserted at index 1 is Kan, at every
    step of a line and point of the new dimension, where [A] with the
    dimension inserted is Kan as a line. *)
Lemma ckan_line_dup phi Gamma A A' :
  ckan_line (map (csubst (dup dshift)) phi) (map (ty_dsubst (dup dshift)) Gamma)
    (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A') ->
  forall delta tau rho tau' rho', cereg rho -> cereg rho' ->
  (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi) ->
  (forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
     tau' (cenv_shift sigma rho')) ->
  forall sigma y, ckan_at (ty_dsubst (dup dshift) (ty_subst tau A)) (ty_dsubst (dup dshift) (ty_subst tau' A'))
    (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta)).
Proof.
  intros KA1 delta tau rho tau' rho' G G' Hs Ht sigma y; rewrite !ty_dsubst_subst.
  apply KA1; [apply cereg_shift, G | apply cereg_shift, G' | |]; intros s x.
  - apply InstanceLaws.sat_map_csubst.
    exact (InstanceLaws.sat_seq _ _ _ (seq_dcomp_dup_dshift_assoc x y s sigma delta)
      (Hs (dcomp s sigma) x)).
  - apply (csub_per_dsubst _ _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ G))
      (cereg_shift _ _ (cereg_shift _ _ G')) (seq_dcomp_dup_dshift_assoc x y s sigma delta)).
    exact (csub_per_line_shift _ _ _ _ _ _ _ _ _ G G' Ht).
Qed.


(** * The cases at path types and Σ *)

(** A path type is Kan where its line, with the dimensions of the line
    and of the path exchanged, is. *)
Lemma ckan_line_path phi Gamma A A' a0 a1 a0' a1' :
  ckan_line (map (csubst dswap) (cshift_ctx phi)) (map (ty_dsubst dswap) (dshift_ctx Gamma))
    (ty_dsubst dswap A) (ty_dsubst dswap A') ->
  ckan_line phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros IH delta tau rho tau' rho' G G' Hs Ht; cbn [ty_subst].
  apply ckan_at_path; [exact G | exact G' |]; intros sigma y.
  rewrite !ty_dsubst_subst.
  apply IH; [apply cereg_shift, G | apply cereg_shift, G' | |]; intros s x.
  - apply InstanceLaws.sat_map_csubst.
    exact (InstanceLaws.sat_seq _ _ _ (seq_dcomp_dswap x y s sigma delta)
      (Instances.sat_shift _ (dsubst s y) _ (Hs (dcomp s sigma) x))).
  - assert (G1 : cereg (cenv_shift s (cenv_shift sigma rho))) by (apply cereg_shift, cereg_shift, G).
    assert (G1' : cereg (cenv_shift s (cenv_shift sigma rho'))) by (apply cereg_shift, cereg_shift, G').
    apply (csub_per_dsubst _ _ _ _ _ _ _ _ G1 G1' (seq_dcomp_dswap x y s sigma delta)).
    exact (csub_per_dlift _ _ _ _ _ _ _ G1 G1' (csub_per_line_shift _ _ _ _ _ _ _ _ _ G G' Ht)).
Qed.


(** A Σ type is Kan where its first component is, also with a
    dimension inserted, and its family is, the family valid on each
    side. *)
Lemma ckan_line_sigma phi Gamma A B A' B' :
  ckan_line phi Gamma A A' ->
  ckan_line (map (csubst (dup dshift)) phi) (map (ty_dsubst (dup dshift)) Gamma)
    (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A') ->
  ckan_line phi (A :: Gamma) B B' ->
  csem_wf_ty phi (A :: Gamma) B -> csem_wf_ty phi (A' :: Gamma) B' ->
  ckan_line phi Gamma (TSigma A B) (TSigma A' B').
Proof.
  intros KA KA1 KB HB HB' delta tau rho tau' rho' G G' Hs Ht; cbn [ty_subst].
  apply ckan_at_sigma; [exact G | exact G' | exact (KA _ _ _ _ _ G G' Hs Ht) | | | |].
  - exact (ckan_line_dup _ _ _ _ KA1 _ _ _ _ _ G G' Hs Ht).
  - intros u u' Hu; rewrite !ty_subst1_up.
    apply KB; [exact G | exact G' | exact Hs |]; intros sigma x; split; [apply Ht | apply Hu].
  - intros u sigma x E D Hu; rewrite ty_subst1_up; apply cteq_sym.
    assert (GE : cereg E) by apply cereg_shift, G.
    assert (GE' : cereg (cenv_shift sigma rho')) by apply cereg_shift, G'.
    refine (csem_motive _ _ _ _ _ _ _ _ _ _ _ _ HB (Hs sigma x) GE GE _ Hu).
    exact (csub_per_refl_l _ _ _ _ _ _ (proj1 (proj1 HB D (Hs sigma x))) GE GE' (Ht sigma x)).
  - intros u sigma x E D Hu; rewrite ty_subst1_up; apply cteq_sym.
    assert (GE : cereg (cenv_shift sigma rho)) by apply cereg_shift, G.
    assert (GE' : cereg E) by apply cereg_shift, G'.
    refine (csem_motive _ _ _ _ _ _ _ _ _ _ _ _ HB' (Hs sigma x) GE' GE' _ Hu).
    exact (csub_per_refl_r _ _ _ _ _ _ (proj1 (proj1 HB' D (Hs sigma x))) GE GE' (Ht sigma x)).
Qed.
