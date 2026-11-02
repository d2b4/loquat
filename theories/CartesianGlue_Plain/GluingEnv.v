(** Glued substitutions for C2-Plain's gluing relation (Gluing.v): a
    stage that satisfies the cofibrations of the source, regular values
    for its variables, and a substitution of terms of the target, each
    glued to its variable's value at the variable's type there. The
    judgments of the source hold of their instances, under no
    cofibration hypotheses. A glued substitution is closed under
    substitution of dimensions and renaming, and is extended by a glued
    value. Part (q5) of the experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's GluingEnv.v (CartesianGlue)
    for the fragment, with the judgments at an instance and a typed
    substitution of C2's Restriction.v and OpenSubst.v, after Hu, Jang
    and Pientka, Normalization by evaluation for modal dependent type
    theory, JFP 33, 2023, §7.4 (glued substitutions, p. 35).

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.GluingTypes,
    CartesianGlue_Plain.Functionality, CartesianGlue_Plain.Stability,
    CartesianGlue.ContextLaws, CartesianGlue.SyntaxLaws,
    CartesianGlue.SubstLaws, CartesianInterval.Instances,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianGlue_Plain Require Export GluingTypes.
From Loquat.CartesianGlue_Plain Require Import Functionality Stability.
From Loquat.CartesianGlue Require Import ContextLaws SyntaxLaws SubstLaws.
Import ListNotations.

(** * Judgments at an instance *)

Section Inst.

Variables (phi : list cof) (Gamma : list ty) (delta : nat -> dim).
Hypothesis (Hs : Instances.sat delta phi).

Lemma wf_ty_inst A : wf_ty phi Gamma A -> wf_ty [] (dctx delta Gamma) (ty_dsubst delta A).
Proof.
  intros H; exact (proj1 (proj2 judg_cof_le) _ _ _
    (proj1 (proj2 judg_dsubst) _ _ _ H delta) _ (Instances.sat_le _ _ Hs)).
Qed.

Lemma has_ty_inst t A :
  has_ty phi Gamma t A -> has_ty [] (dctx delta Gamma) (tm_dsubst delta t) (ty_dsubst delta A).
Proof.
  intros H; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _
    (has_ty_dsubst delta _ _ _ _ H) _ (Instances.sat_le _ _ Hs)).
Qed.

Lemma ty_eq_inst A B :
  ty_eq phi Gamma A B -> ty_eq [] (dctx delta Gamma) (ty_dsubst delta A) (ty_dsubst delta B).
Proof.
  intros H; exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _
    (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H delta) _ (Instances.sat_le _ _ Hs)).
Qed.

Lemma tm_eq_inst t u A :
  tm_eq phi Gamma t u A ->
  tm_eq [] (dctx delta Gamma) (tm_dsubst delta t) (tm_dsubst delta u) (ty_dsubst delta A).
Proof.
  intros H; exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _
    (tm_eq_dsubst delta _ _ _ _ _ H) _ (Instances.sat_le _ _ Hs)).
Qed.

End Inst.

(** * Glued substitutions *)

(** [glued_env φ Γ Δ τ ρ δ]: the stage [δ] satisfies [φ], [ρ] is
    regular, and [τ] sends each variable of [Γ] at [δ] to a term of
    [Δ] glued to its value. *)
Definition glued_env (phi : list cof) (Gamma Delta : list ty) (tau : nat -> tm)
  (rho : nat -> val) (delta : stage) : Prop :=
  Instances.sat delta phi /\ wf_ctx [] Delta /\ erel rho rho /\
  forall n A, in_ctx Gamma n A -> glued Delta (ty_subst tau (ty_dsubst delta A)) (tau n) (rho n).

Lemma glued_env_ok phi Gamma Delta tau rho delta :
  glued_env phi Gamma Delta tau rho delta -> subst_ok [] tau (dctx delta Gamma) Delta.
Proof.
  intros (_ & _ & _ & H) n B Hn; apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
  exact (glued_typed _ _ _ _ (H n A HA)).
Qed.

(** ** Judgments at a glued substitution *)

Section Instances.

Variables (phi : list cof) (Gamma Delta : list ty) (tau : nat -> tm)
  (rho : nat -> val) (delta : stage).
Hypothesis (Hg : glued_env phi Gamma Delta tau rho delta).

Lemma glued_env_wf_ty A :
  wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst delta A)).
Proof.
  intros H; exact (wf_ty_subst _ _ _ _ _ (wf_ty_inst _ _ _ (proj1 Hg) _ H)
    (glued_env_ok _ _ _ _ _ _ Hg) (proj1 (proj2 Hg))).
Qed.

Lemma glued_env_has_ty t A :
  has_ty phi Gamma t A ->
  has_ty [] Delta (tm_subst tau (tm_dsubst delta t)) (ty_subst tau (ty_dsubst delta A)).
Proof.
  intros H; exact (has_ty_subst _ _ _ _ _ _ (has_ty_inst _ _ _ (proj1 Hg) _ _ H)
    (glued_env_ok _ _ _ _ _ _ Hg) (proj1 (proj2 Hg))).
Qed.

Lemma glued_env_ty_eq A B :
  ty_eq phi Gamma A B ->
  ty_eq [] Delta (ty_subst tau (ty_dsubst delta A)) (ty_subst tau (ty_dsubst delta B)).
Proof.
  intros H; exact (ty_eq_subst _ _ _ _ _ _ (ty_eq_inst _ _ _ (proj1 Hg) _ _ H)
    (glued_env_ok _ _ _ _ _ _ Hg) (proj1 (proj2 Hg))).
Qed.

Lemma glued_env_tm_eq t u A :
  tm_eq phi Gamma t u A ->
  tm_eq [] Delta (tm_subst tau (tm_dsubst delta t)) (tm_subst tau (tm_dsubst delta u))
    (ty_subst tau (ty_dsubst delta A)).
Proof.
  intros H; exact (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _
    (tm_eq_inst _ _ _ (proj1 Hg) _ _ _ H) _ _ (glued_env_ok _ _ _ _ _ _ Hg) (proj1 (proj2 Hg))).
Qed.

End Instances.

(** ** Closure *)

Lemma glued_env_dsubst sigma phi Gamma Delta tau rho delta :
  glued_env phi Gamma Delta tau rho delta ->
  glued_env phi Gamma (dctx sigma Delta) (fun n => tm_dsubst sigma (tau n)) (venv sigma rho)
    (dcomp sigma delta).
Proof.
  intros (Hs & HD & Hr & H); split; [| split; [| split]].
  - exact (Instances.sat_comp _ _ _ Hs).
  - exact (wf_ctx_dsubst0 sigma _ HD).
  - exact (erel_venv _ _ _ _ Hr (seq_refl sigma)).
  - intros n A Hn; pose proof (glued_dsubst sigma _ _ _ _ (H n A Hn)) as G.
    rewrite ty_dsubst_subst, ty_dsubst_comp in G; exact G.
Qed.

Lemma glued_env_ren xi Delta' phi Gamma Delta tau rho delta :
  glued_env phi Gamma Delta tau rho delta -> ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
  glued_env phi Gamma Delta' (fun n => tm_ren xi (tau n)) (renv xi rho) delta.
Proof.
  intros (Hs & _ & Hr & H) Hxi HD; split; [exact Hs | split; [exact HD | split]].
  - exact (erel_renv xi _ _ Hr).
  - intros n A Hn; pose proof (glued_ren xi _ _ _ _ _ Hxi HD (H n A Hn)) as G.
    rewrite ty_ren_subst in G; exact G.
Qed.

(** By a glued value. *)
Lemma glued_env_cons phi Gamma Delta tau rho delta A b x :
  glued_env phi Gamma Delta tau rho delta -> vrel x x ->
  glued Delta (ty_subst tau (ty_dsubst delta A)) b x ->
  glued_env phi (A :: Gamma) Delta (scons b tau) (econs x rho) delta.
Proof.
  intros (Hs & HD & Hr & H) Hx Hb; split; [exact Hs | split; [exact HD | split]].
  - exact (erel_econs _ _ _ _ Hx Hr).
  - intros n B Hn; inversion Hn; subst; simpl; rewrite ty_dsubst_ren, ty_subst_ren;
      erewrite ty_subst_ext; [exact Hb | reflexivity | apply H; assumption | reflexivity].
Qed.

(** At a stage that satisfies one more cofibration. *)
Lemma glued_env_cof a phi Gamma Delta tau rho delta :
  glued_env phi Gamma Delta tau rho delta -> decide [] (csubst delta a) = true ->
  glued_env (a :: phi) Gamma Delta tau rho delta.
Proof.
  intros (Hs & H) Hd; exact (conj (Instances.sat_cons _ _ _ Hs (decide_sound _ _ Hd)) H).
Qed.

(** * Examples *)

(** The empty substitution is glued at the identity stage. *)
Example glued_env_nil : glued_env [] [] [] var (fun _ => vtrue) dvar.
Proof.
  split; [intros c Hc; destruct Hc | split; [constructor | split]].
  - intros k; apply vrel_nf.
  - intros n A Hn; inversion Hn.
Qed.
