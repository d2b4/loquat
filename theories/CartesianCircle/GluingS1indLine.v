(** The line of the composition that [s1ind] evaluates on a stuck
    composition in the circle (S1indReadings.v's [s1ind_comt]), in
    C3's glued types (GluingTypes.v): a motive glued at every glued
    environment is glued at that line, its motive at the filler's term
    under the environment of [s1ind_comt], where GluingS1indFill.v
    glues it at the filler's value. Part (d6d4b3b3) of C3's Dec
    (docs/plans/c3-dec.md), with GluingSubstOrder.v.

    Source: Written here, from C3's GluingSubstOrder.v, whose glued
    types pass down the order up to a substitution, applied to the
    substitution of the filler's term for the motive's variable, and
    C3's GluingS1indFill.v, whose [glued_fill_s1] glues the filler's
    value at every fuel and [glued_ty_motive_fill] the motive at it,
    for the line of Sterling and Angiuli's composition for [ind_S1] on
    [fhcom] (Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 11, p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingSubstOrder,
    CartesianCircle.GluingS1indFill, CartesianCircle.Fuel,
    CartesianCircle.SubstLaws, CartesianCircle.SyntaxLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export GluingSubstOrder GluingS1indFill.
From Loquat.CartesianCircle Require Import Fuel SubstLaws SyntaxLaws.
Import ListNotations.

(** * The line as a substitution *)

(** The line of [s1ind_comt] at a motive read at the stage [δ]: the
    motive under the stage [dshift ∘ δ], with the filler's term for its
    variable and the environment's variables past [s1ind_comt]'s four. *)
Lemma s1ind_line_subst r c delta C :
  ty_subst1 (fill TS1 r c (papp (var 1) (dvar 0)) (var 0))
    (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta C)))
  = ty_subst (scons (fill TS1 r c (papp (var 1) (dvar 0)) (var 0)) (fun k => var (4 + k)))
      (ty_dsubst (dcomp dshift delta) C).
Proof.
  unfold ty_subst1, ty_dshift; rewrite ty_dsubst_ren, ty_dsubst_comp, ty_subst_ren.
  apply ty_subst_ext; intros [| k]; reflexivity.
Qed.

Lemma seq_dup_dshift delta : seq (dcomp (dup dvar) (dcomp dshift delta)) (dcomp dshift delta).
Proof.
  intros i; change (dsubst (dup dvar) (dsubst dshift (delta i)) = dsubst dshift (delta i)).
  rewrite <- dsubst_dcomp; apply dsubst_seq; intros j; reflexivity.
Qed.

(** * The motive at the filler's term *)

(** Under the environment of [s1ind_comt], holding the base [bv], the
    tube [tv] as a path and the branches [wb] and [wl], at the stage of
    the line's direction, the line is glued to the motive at the
    filler of the composition's tube and base, when the motive is glued
    at every glued environment, the tube is glued where the
    cofibration holds and the base at every stage. *)
Theorem glued_ty_s1ind_line phi Gamma C Delta tau rho delta r r' c t b tv bv wb wl :
  glued_wf_ty phi (TS1 :: Gamma) C -> glued_env phi Gamma Delta tau rho delta ->
  kan_ok [] Delta TS1 r r' c t b -> vrel tv tv -> vrel bv bv -> vrel wb wb -> vrel wl wl ->
  (forall theta, decide [] (csubst theta (cshift c)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (tv theta)) ->
  (forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (bv sigma)) ->
  glued_ty (shape_of C) (dshift_ctx Delta)
    (ty_subst (scons (fill TS1 r c t b) (fun k => tm_dshift (tau k))) (ty_dsubst (dcomp dshift delta) C))
    (ty_subst1 (fill TS1 r c (papp (var 1) (dvar 0)) (var 0))
       (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta C))))
    (venv dshift (econs bv (econs (vtube tv) (econs wb (econs wl rho))))) (dup dvar).
Proof.
  intros GC Hg HK Rt Rb Rwb Rwl Ht Hb; rewrite s1ind_line_subst.
  set (u := fill TS1 r c (papp (var 1) (dvar 0)) (var 0)).
  set (R := econs wb (econs wl rho)).
  assert (RR : erel R R)
    by (apply erel_econs; [exact Rwb | apply erel_econs; [exact Rwl | exact (proj1 (proj2 (proj2 Hg)))]]).
  assert (RL : erel (venv dshift (econs bv (econs (vtube tv) R)))
                 (venv dshift (econs bv (econs (vtube tv) R))))
    by (apply erel_venv; [apply erel_econs; [exact Rb | apply erel_econs; [apply vrel_tube, Rt | exact RR]]
                         | apply seq_refl]).
  apply glued_ty_sub with (delta' := dcomp dshift delta); [exact RL | apply seq_dup_dshift |].
  exists 0; intros m _.
  exists (econs (eval m u (venv dshift (econs bv (econs (vtube tv) R))) (dup dvar)) (venv dshift rho)).
  split.
  - apply env_sub_scons.
    + intros j sigma Hj; apply rsub_of_rle, eval_le; [exact Hj | apply env_le_refl].
    + intros k j sigma _.
      destruct (eval_var_cases j (4 + k) (venv dshift (econs bv (econs (vtube tv) R))) (dup dvar) sigma)
        as [-> | ->]; [apply rsub_bot | apply rsub_refl].
  - apply (glued_ty_motive_fill _ _ _ _ _ _ _ _ _ GC Hg); [apply eval_reg, RL |].
    exact (glued_fill_s1 _ _ _ _ _ _ _ _ _ m HK Rt Rb RR Ht Hb).
Qed.
