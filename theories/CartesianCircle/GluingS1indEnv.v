(** The parts of the glued [s1ind] that the case of a stuck
    composition (part (d6d4b3d2) of C3's Dec) reads under a glued
    environment: GluingS1indNf.v's [rglued_s1ind_nf] at the motive
    glued at every glued environment (GluingSemantic.v's
    [glued_wf_ty]) and at a glued environment of its context, with the
    motive at [base], at [loop] at a fresh dimension and at the
    scrutinee from the environment's instances; the motive at an
    environment shifted past a dimension as a single substitution; and
    the loop branch of [s1ind_comt], the path abstraction of a path
    variable applied at a fresh dimension, glued where the path is.
    Part (d6d4b3d1) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C3's GluingS1indNf.v, whose
    section's hypotheses the instances discharge, GluingS1Rules.v's
    [glued_T_base] and [glued_T_loop], and GluingS1indFill.v's
    [glued_ty_motive_fill], for the elimination of the circle of
    Sterling and Angiuli, Normalization for Cubical Type Theory, LICS
    2021, arXiv 2101.11479v2, Figs. 10 and 11 (p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAtAll,
    CartesianCircle.GluingS1indNf, CartesianCircle.GluingS1indFill,
    CartesianCircle.GluingEnv, CartesianCircle.GluingSemantic,
    CartesianCircle.Plain, CartesianCircle.SubstOrder,
    CartesianCircle.SyntaxLaws, CartesianCircle.EvalStageExt, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingComAtAll.
From Loquat.CartesianCircle Require Import GluingS1indNf GluingS1indFill GluingEnv GluingSemantic Plain
  SubstOrder SyntaxLaws EvalStageExt.
Import ListNotations.

(** * The motive under a shifted environment *)

(** The motive of an [s1ind] under a glued environment, its
    environment and stage shifted past a dimension and its variable
    instantiated, as a single substitution of the motive at the
    environment. *)
Lemma motive_dshift_subst1 u tau delta C :
  ty_subst (scons u (fun k => tm_dshift (tau k))) (ty_dsubst (dcomp dshift delta) C)
  = ty_subst1 u (ty_dshift (ty_subst (up tau) (ty_dsubst delta C))).
Proof.
  unfold ty_subst1, ty_dshift; rewrite ty_dsubst_subst, ty_dsubst_comp, ty_subst_comp.
  apply ty_subst_ext; intros [| k]; [reflexivity |].
  cbn [up scons]; unfold tm_dshift; rewrite tm_dsubst_ren, tm_subst_ren; cbn [scons].
  rewrite tm_subst_id; reflexivity.
Qed.

(** * [base] and [loop] *)

Lemma glued_vbase Delta : wf_ctx [] Delta -> glued SS1 Delta TS1 tbase vbase.
Proof.
  intros HD sigma; pose proof (wf_ctx_dsubst sigma _ HD) as HD'.
  split; [apply T_base, HD' |]; apply gs1_nf; [exact I |]; apply NfOf.nf_base, E_refl, T_base, HD'.
Qed.

Lemma vrel_vloop0 : vrel vloop0 vloop0.
Proof. intros s s' Hs; unfold vloop0; rewrite (Hs 0); destruct (s' 0); cbn; easy. Qed.

(** [loop] at the fresh dimension [0]. *)
Lemma glued_vloop0 Delta : wf_ctx [] Delta -> glued SS1 (dshift_ctx Delta) TS1 (tloop (dvar 0)) vloop0.
Proof.
  intros HD sigma; pose proof (wf_ctx_dsubst sigma _ (wf_ctx_dshift _ _ HD)) as HD'.
  split; [apply T_loop, HD' |]; unfold vloop0; cbn [tm_dsubst dsubst].
  destruct (sigma 0) as [| | j]; cbn [rloop];
    [| | apply gs1_nf; [exact I |]; apply NfOf.nf_loop, E_refl, T_loop, HD'].
  all: apply gs1_nf; [exact I |]; apply NfOf.nf_base, E_loop_end; [exact HD' |].
  - apply Entailment.E_or_l, Entailment.E_refl.
  - apply Entailment.E_or_r, Entailment.E_refl.
Qed.

(** * Readings other than a stuck composition *)

(** GluingS1indNf.v's [rglued_s1ind_nf] at a motive glued at every
    glued environment, read under a glued environment. *)
Lemma rglued_s1ind_nf_env phi Gamma C Delta tau rho delta b0 l0 wb wl n x0 x :
  glued_wf_ty phi (TS1 :: Gamma) C -> gfree C -> glued_env phi Gamma Delta tau rho delta ->
  has_ty [] Delta b0 (ty_subst1 tbase (ty_subst (up tau) (ty_dsubst delta C))) ->
  has_ty [] (dshift_ctx Delta) l0
    (ty_subst1 (tloop (dvar 0)) (ty_dshift (ty_subst (up tau) (ty_dsubst delta C)))) ->
  tm_eq [] Delta (tm_dsubst1 d0 l0) b0 (ty_subst1 tbase (ty_subst (up tau) (ty_dsubst delta C))) ->
  tm_eq [] Delta (tm_dsubst1 d1 l0) b0 (ty_subst1 tbase (ty_subst (up tau) (ty_dsubst delta C))) ->
  glued (shape_of C) Delta (ty_subst1 tbase (ty_subst (up tau) (ty_dsubst delta C))) b0 wb -> vrel wb wb ->
  glued (SPath (shape_of C)) Delta
    (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift (ty_subst (up tau) (ty_dsubst delta C)))) b0 b0)
    (plam l0) wl ->
  vrel wl wl -> glued SS1 Delta TS1 x0 x -> vrel x x ->
  (forall r r' a t u, x dvar <> RHcom r r' a t u) ->
  rglued (shape_of C) Delta (ty_subst1 x0 (ty_subst (up tau) (ty_dsubst delta C)))
    (s1ind (ty_subst (up tau) (ty_dsubst delta C)) b0 l0 x0) (vs1ind n C rho delta wb wl x).
Proof.
  intros GC Hfree Hg Hb Hl Hl0 Hl1 Gb Rb Gl Rl Gx Rx Hx.
  pose proof (proj1 (proj2 Hg)) as HD.
  pose proof (GC _ _ _ _ (glued_env_motive_s1 _ _ _ _ _ _ Hg)) as GCv.
  apply (rglued_s1ind_nf (shape_of C) Delta _ b0 l0 C rho delta wb wl); try assumption.
  - rewrite shape_of_subst, shape_skel_of_dsubst; reflexivity.
  - rewrite gfree_subst, gfree_dsubst; exact Hfree.
  - exact (glued_ty_line_wf _ _ _ _ _ _ GCv).
  - rewrite ty_subst1_up.
    exact (GC _ _ _ _ (glued_env_cons _ _ _ _ _ _ TS1 tbase vbase Hg (vrel_nf _) (glued_vbase _ HD))).
  - rewrite <- motive_dshift_subst1.
    exact (glued_ty_motive_fill _ _ _ _ _ _ _ _ _ GC Hg vrel_vloop0 (glued_vloop0 _ HD)).
  - rewrite ty_subst1_up; exact (GC _ _ _ _ (glued_env_cons _ _ _ _ _ _ TS1 x0 x Hg Rx Gx)).
Qed.

(** * The loop branch of [s1ind_comt] *)

(** The loop branch of [s1ind_comt], the path abstraction of the
    variable [3] applied at a fresh dimension, is glued where the path
    the variable holds is: the eta-expansion of a glued path. *)
Lemma glued_plam_eta s D P0 P1 l0 w E m :
  E 3 = w -> vrel w w -> glued (SPath s) D (TPath P0 P1 P1) (plam l0) w ->
  glued (SPath s) D (TPath P0 P1 P1) (plam l0) (eval m (plam (papp (var 3) (dvar 0))) E dvar).
Proof.
  intros HE Rw Gl sigma.
  destruct m as [| m]; [refine (rglued_le _ _ _ _ _ _ _ (Gl sigma)); cbn; easy |].
  destruct (Gl sigma) as [Hp H]; split; [exact Hp |].
  intros q [| k]; [refine (rglued_le _ _ _ _ _ _ _ (H q 0)); cbn; easy |].
  cbn [vpapp eval]; cbn [ty_dsubst] in H.
  destruct m as [| m]; [refine (rglued_le _ _ _ _ _ _ _ (H q 0)); cbn; easy |].
  change (eval (S m) (papp (var 3) (dvar 0)) (venv sigma E) (dscons q (dcomp sigma dvar)) dvar)
    with (vpapp m (eval m (var 3) (venv sigma E) (dscons q (dcomp sigma dvar)) dvar) (dsubst dvar q)).
  rewrite dsubst_id.
  destruct (eval_var_cases m 3 (venv sigma E) (dscons q (dcomp sigma dvar)) dvar) as [-> | ->].
  { refine (rglued_le _ _ _ _ _ _ _ (H q 0)); destruct m; cbn; easy. }
  refine (rglued_req _ _ _ _ _ _ (rrel_req _ _ (proj1 (proj2 (proj2 (proj2 (eval_vrel m)))) _ _ _ _)) (H q m)).
  unfold venv, vshift; rewrite HE; apply Rw; intros i; unfold dcomp; apply dsubst_id.
Qed.

(** * Examples *)

(** The motive [bool] at a shifted environment. *)
Example motive_dshift_subst1_bool u tau delta :
  ty_subst (scons u (fun k => tm_dshift (tau k))) (ty_dsubst (dcomp dshift delta) TBool)
  = ty_subst1 u (ty_dshift (ty_subst (up tau) (ty_dsubst delta TBool))).
Proof. exact (motive_dshift_subst1 u tau delta TBool). Qed.
