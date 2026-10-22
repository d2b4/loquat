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
    (DimStability.v's [judg_dsubst]). This file states the predicate, the validity and the
    cases at [bool] and at path types.

    Source: Written here, following C1c's OpenKan.v, whose Kan property
    of every type ([kan_comp]) is proved by induction on the type, after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19 (1) (p. 23), read in the completeness model of
    NbePer.v at judgment level (NbeSemJudg.v).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeKanPath, CartesianPiSigma.NbeSemPath,
    CartesianPiSigma.SubstLaws, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianPiSigma Require Export NbeKanPath.
From Loquat.CartesianPiSigma Require Import NbeSemPath SubstLaws.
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

(** * The case at path types *)

(** Cofibrations hold after a substitution of dimensions where they
    hold at the stage that reads it. *)
Lemma sat_map_csubst D zeta phi :
  Instances.sat (dcomp D zeta) phi -> Instances.sat D (map (csubst zeta) phi).
Proof.
  intros H c Hc; apply in_map_iff in Hc; destruct Hc as (c0 & <- & Hc0).
  rewrite csubst_comp; exact (H c0 Hc0).
Qed.

(** The stage of the line of a path type, read with the dimensions of
    the line and of the path exchanged. *)
Lemma seq_dswap_stage x y s sigma delta :
  seq (dscons (dsubst s y) (dscons x (dcomp (dcomp s sigma) delta)))
    (dcomp (dscons x (dcomp s (dscons y (dcomp sigma delta)))) dswap).
Proof. intros [| [| n]]; try reflexivity; exact (dsubst_dcomp s sigma (delta n)). Qed.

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
  - apply sat_map_csubst.
    exact (InstanceLaws.sat_seq _ _ _ (seq_dswap_stage x y s sigma delta)
      (Instances.sat_shift _ (dsubst s y) _ (Hs (dcomp s sigma) x))).
  - assert (G1 : cereg (cenv_shift s (cenv_shift sigma rho))) by (apply cereg_shift, cereg_shift, G).
    assert (G1' : cereg (cenv_shift s (cenv_shift sigma rho'))) by (apply cereg_shift, cereg_shift, G').
    apply (csub_per_dsubst _ _ _ _ _ _ _ _ G1 G1' (seq_dswap_stage x y s sigma delta)).
    apply (csub_per_dlift _ _ _ _ _ _ _ G1 G1').
    exact (csub_per_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G1 (cereg_shift _ _ G') G1'
      (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G'))
      (seq_refl _) (Ht (dcomp s sigma) x)).
Qed.
