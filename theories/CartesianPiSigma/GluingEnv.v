(** Glued substitutions of C1c's gluing relation (Gluing.v), toward the
    semantic judgments of GluingSemantic.v. A substitution of terms is
    glued to an environment of values at a stage that satisfies the
    cofibration hypotheses when the values are regular and each
    variable's term is glued to its value. At a glued substitution the
    judgments of the context hold at its instances; glued substitutions
    are closed under substitution of dimensions and renaming, and
    extend by a glued value.

    Source: Written here, following C1b's GluingSemantic.v
    (CartesianPaths), and through it Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP
    33, 2023, §7.4 (Definition 7.4, the gluing of substitutions and
    environments, p. 35). Split from C1c's GluingSemantic.v.
    Departures from the paper:
    - A substitution is glued at a stage of the dimensions of its
      judgment that satisfies the judgment's cofibrations, and its
      terms are judged under no cofibration hypotheses.
    - C1b's glued environments are in NbE's model; C1c's need only be
      regular, since its glued types are closures (GluingTypes.v), not
      values whose equality the model would give.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingTypes, CartesianPiSigma.OpenSubst,
    CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianPiSigma Require Export GluingTypes.
From Loquat.CartesianPiSigma Require Import OpenSubst.
Import ListNotations.

(** * Glued substitutions *)

(** [glue_env φ Γ Δ τ ρ δ]: the stage [δ] satisfies [φ], [ρ] is
    regular, and [τ] sends each variable of [Γ] at [δ] to a term of
    [Δ] glued to its value. *)
Definition glue_env (phi : list cof) (Gamma Delta : list ty) (tau : nat -> tm)
  (rho : nat -> val) (delta : stage) : Prop :=
  Instances.sat delta phi /\ wf_ctx [] Delta /\ erel rho rho /\
  forall n A, in_ctx Gamma n A ->
    glue (shape_of A) Delta (ty_subst tau (ty_dsubst delta A)) (tau n) (rho n).

Lemma glue_env_ok phi Gamma Delta tau rho delta :
  glue_env phi Gamma Delta tau rho delta -> subst_ok [] tau (dctx delta Gamma) Delta.
Proof.
  intros (_ & _ & _ & H) n B Hn; apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
  exact (glue_typed _ _ _ _ _ (H n A HA)).
Qed.

(** ** Judgments at a glued substitution *)

Section Instances.

Variables (phi : list cof) (Gamma Delta : list ty) (tau : nat -> tm)
  (rho : nat -> val) (delta : stage).
Hypothesis (Hg : glue_env phi Gamma Delta tau rho delta).

Lemma glue_env_wf_ty A :
  wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst delta A)).
Proof. apply wf_ty_os; [apply Hg | exact (glue_env_ok _ _ _ _ _ _ Hg) | apply Hg]. Qed.

Lemma glue_env_has_ty t A :
  has_ty phi Gamma t A ->
  has_ty [] Delta (tm_subst tau (tm_dsubst delta t)) (ty_subst tau (ty_dsubst delta A)).
Proof. apply has_ty_os; [apply Hg | exact (glue_env_ok _ _ _ _ _ _ Hg) | apply Hg]. Qed.

Lemma glue_env_ty_eq A B :
  ty_eq phi Gamma A B ->
  ty_eq [] Delta (ty_subst tau (ty_dsubst delta A)) (ty_subst tau (ty_dsubst delta B)).
Proof. apply ty_eq_os; [apply Hg | exact (glue_env_ok _ _ _ _ _ _ Hg) | apply Hg]. Qed.

Lemma glue_env_tm_eq t u A :
  tm_eq phi Gamma t u A ->
  tm_eq [] Delta (tm_subst tau (tm_dsubst delta t)) (tm_subst tau (tm_dsubst delta u))
    (ty_subst tau (ty_dsubst delta A)).
Proof. apply tm_eq_os; [apply Hg | exact (glue_env_ok _ _ _ _ _ _ Hg) | apply Hg]. Qed.

(** Under the binder of a type of [Γ]. *)
Lemma glue_env_wf_ty_up A B :
  wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
  wf_ty [] (ty_subst tau (ty_dsubst delta A) :: Delta) (ty_subst (up tau) (ty_dsubst delta B)).
Proof.
  intros HA HB; pose proof (C_cons _ _ _ (proj1 (proj2 Hg)) (glue_env_wf_ty _ HA)) as HD.
  exact (wf_ty_subst _ _ _ _ _ (wf_ty_inst _ _ _ _ HB (proj1 Hg))
    (subst_ok_up _ _ _ _ _ (glue_env_ok _ _ _ _ _ _ Hg) HD) HD).
Qed.

Lemma glue_env_has_ty_up A t B :
  wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B ->
  has_ty [] (ty_subst tau (ty_dsubst delta A) :: Delta) (tm_subst (up tau) (tm_dsubst delta t))
    (ty_subst (up tau) (ty_dsubst delta B)).
Proof.
  intros HA Ht; pose proof (C_cons _ _ _ (proj1 (proj2 Hg)) (glue_env_wf_ty _ HA)) as HD.
  exact (has_ty_subst _ _ _ _ _ _ (has_ty_inst _ _ _ _ _ Ht (proj1 Hg))
    (subst_ok_up _ _ _ _ _ (glue_env_ok _ _ _ _ _ _ Hg) HD) HD).
Qed.

End Instances.

(** ** Closure *)

Lemma glue_env_dsubst sigma phi Gamma Delta tau rho delta :
  glue_env phi Gamma Delta tau rho delta ->
  glue_env phi Gamma (dctx sigma Delta) (fun n => tm_dsubst sigma (tau n)) (venv sigma rho)
    (dcomp sigma delta).
Proof.
  intros (Hs & HD & Hr & H); split; [| split; [| split]].
  - exact (Instances.sat_comp _ _ _ Hs).
  - exact (wf_ctx_dsubst sigma _ HD).
  - exact (erel_venv _ _ _ _ Hr (seq_refl sigma)).
  - intros n A Hn; pose proof (glue_dsubst sigma _ _ _ _ _ (H n A Hn)) as G.
    rewrite ty_dsubst_subst, ty_dsubst_comp in G; exact G.
Qed.

Lemma glue_env_ren xi Delta' phi Gamma Delta tau rho delta :
  glue_env phi Gamma Delta tau rho delta -> ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
  glue_env phi Gamma Delta' (fun n => tm_ren xi (tau n)) (renv xi rho) delta.
Proof.
  intros (Hs & _ & Hr & H) Hxi HD; split; [exact Hs | split; [exact HD | split]].
  - exact (erel_renv xi _ _ Hr).
  - intros n A Hn; pose proof (glue_ren xi _ _ _ _ _ _ Hxi HD (H n A Hn)) as G.
    rewrite ty_ren_subst in G; exact G.
Qed.

(** By a glued value. *)
Lemma glue_env_cons phi Gamma Delta tau rho delta A b x :
  glue_env phi Gamma Delta tau rho delta -> vrel x x ->
  glue (shape_of A) Delta (ty_subst tau (ty_dsubst delta A)) b x ->
  glue_env phi (A :: Gamma) Delta (scons b tau) (econs x rho) delta.
Proof.
  intros (Hs & HD & Hr & H) Hx Hb; split; [exact Hs | split; [exact HD | split]].
  - exact (erel_econs _ _ _ _ Hx Hr).
  - intros n B Hn; inversion Hn; subst; simpl;
      rewrite shape_of_ren, ty_dsubst_ren, ty_subst_ren; erewrite ty_subst_ext;
      [exact Hb | reflexivity | apply H; assumption | reflexivity].
Qed.
