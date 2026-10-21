(** The semantic judgments of C1b's gluing relation (Gluing.v), toward
    the soundness of normalization by evaluation, and the rules of
    C1b's judgments that need no type former: variables, booleans and
    conversion. A substitution of terms is glued to an environment of
    values at a stage that satisfies the cofibration hypotheses when
    the environment is one of NbE's model (NbeSemantic.v) and each
    variable's term is glued to its value; a type is then glued to its
    evaluation, and a term to its value, at every glued substitution.
    Glued substitutions are stable under the binder of a dimension, and
    extend under the binder of [if]'s motive and by a glued boolean.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.4
    (Definition 7.4, the gluing of substitutions and environments,
    pp. 35–36; Definition 7.5, the semantic judgments, p. 36), with the
    instances of OpenFundamental.v. Departures from the paper:
    - Only types and terms have semantic judgments here, without
      universes; judgmental equalities enter through the closure of the
      gluing relation under them, and the equality of their values
      comes from NbE's model, which a glued environment is in.
    - A substitution is glued at a stage of the dimensions of its
      judgment that satisfies the judgment's cofibrations, as the
      instances of OpenFundamental.v are, and its terms are judged
      under no cofibration hypotheses.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Gluing, CartesianPaths.GluingReflection,
    CartesianPaths.GluingRenaming, CartesianPaths.OpenSubst,
    CartesianPaths.NbeSemPaths, CartesianPaths.NbeSemIf, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Import Gluing GluingReflection GluingRenaming OpenSubst
  NbeSemPaths NbeSemIf.
Import ListNotations.

(** * Glued substitutions *)

(** [glue_env φ Γ Δ τ ρ δ]: the stage [δ] satisfies [φ], [ρ] is an
    environment of NbE's model over [Γ] at [δ], and [τ] sends each
    variable of [Γ] at [δ] to a term of [Δ] glued to its value. *)
Definition glue_env (phi : list cof) (Gamma Delta : list ty) (tau : nat -> tm)
  (rho : nat -> val) (delta : stage) : Prop :=
  Fundamental.sat delta phi /\ wf_ctx [] Delta /\ nbe_env phi Gamma rho delta /\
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

End Instances.

(** ** Under binders *)

(** Under the binder of a dimension [r], after a substitution [σ] of
    dimensions, as evaluation reads a path's body. *)
Lemma glue_env_dshift phi Gamma Delta tau rho delta sigma r :
  glue_env phi Gamma Delta tau rho delta ->
  glue_env (cshift_ctx phi) (dshift_ctx Gamma) (dctx sigma Delta)
    (fun n => tm_dsubst sigma (tau n)) (venv sigma rho) (dscons r (dcomp sigma delta)).
Proof.
  intros (Hs & HD & He & H); split; [| split; [| split]].
  - now apply Fundamental.sat_shift, Fundamental.sat_comp.
  - exact (wf_ctx_dsubst sigma _ HD).
  - exact (nbe_env_dshift _ _ _ _ _ _ He).
  - intros n B Hn; apply in_ctx_dshift_inv in Hn as (A & HA & ->).
    unfold ty_dshift at 1; rewrite shape_of_dsubst, ty_dsubst_dscons_dshift.
    unfold dcomp; rewrite <- ty_dsubst_comp, <- ty_dsubst_subst.
    apply glue_dsubst; [apply He | exact (H n A HA)].
Qed.

(** Under the binder of [if]'s motive, whose variable evaluation reads
    as the neutral [var 0], with every value renamed past it. *)
Lemma glue_env_motive phi Gamma Delta tau rho delta :
  glue_env phi Gamma Delta tau rho delta ->
  glue_env phi (TBool :: Gamma) (TBool :: Delta) (up tau)
    (econs vvar0 (fun n => vren S (rho n))) delta.
Proof.
  intros (Hs & HD & He & H).
  assert (HD' : wf_ctx [] (TBool :: Delta)) by now apply wf_ctx_cons_bool.
  split; [exact Hs | split; [exact HD' | split; [exact (nbe_env_motive _ _ _ _ He) |]]].
  intros n B Hn; inversion Hn; subst; simpl.
  - split; [apply T_var; [exact HD' | constructor] |].
    intros sigma; apply E_refl, T_var; [exact (wf_ctx_dsubst sigma _ HD') |].
    exact (in_ctx_dsubst sigma _ _ _ (in_here Delta TBool)).
  - rewrite shape_of_ren, ty_dsubst_ren, ty_subst_up_shift.
    exact (glue_ren _ _ _ _ _ _ _ (ren_ok_shift _ _) HD' (H _ _ H4)).
Qed.

(** By a glued boolean, as [if]'s motive is read at its scrutinee. *)
Lemma glue_env_scrutinee phi Gamma Delta tau rho delta u b :
  glue_env phi Gamma Delta tau rho delta -> nbe_env phi (TBool :: Gamma) (econs b rho) delta ->
  glue SBool Delta TBool u b ->
  glue_env phi (TBool :: Gamma) Delta (scons u tau) (econs b rho) delta.
Proof.
  intros (Hs & HD & _ & H) He Hu; split; [exact Hs | split; [exact HD | split; [exact He |]]].
  intros n B Hn; inversion Hn; subst; simpl; [exact Hu |].
  rewrite shape_of_ren, ty_dsubst_ren, ty_subst_ren; erewrite ty_subst_ext; [apply H, H4 |].
  reflexivity.
Qed.

(** * Semantic judgments *)

Definition glued_wf_ty phi Gamma A : Prop :=
  forall Delta tau rho delta, glue_env phi Gamma Delta tau rho delta ->
  glue_ty (shape_of A) Delta (ty_subst tau (ty_dsubst delta A)) (evalty A rho delta).

Definition glued_has_ty phi Gamma t A : Prop :=
  forall Delta tau rho delta, glue_env phi Gamma Delta tau rho delta ->
  glue (shape_of A) Delta (ty_subst tau (ty_dsubst delta A))
    (tm_subst tau (tm_dsubst delta t)) (eval t rho delta).

(** * Variables, booleans and conversion *)

Lemma glued_T_var phi Gamma n A : in_ctx Gamma n A -> glued_has_ty phi Gamma (var n) A.
Proof. intros Hn Delta tau rho delta (_ & _ & _ & H); exact (H n A Hn). Qed.

Lemma glued_W_bool phi Gamma : glued_wf_ty phi Gamma TBool.
Proof.
  intros Delta tau rho delta (_ & HD & _); split; [apply W_bool, HD | intros sigma; exact I].
Qed.

Lemma glued_T_true phi Gamma : glued_has_ty phi Gamma ttrue TBool.
Proof.
  intros Delta tau rho delta (_ & HD & _); split; [apply T_true, HD |].
  intros sigma; apply E_refl, T_true, wf_ctx_dsubst, HD.
Qed.

Lemma glued_T_false phi Gamma : glued_has_ty phi Gamma tfalse TBool.
Proof.
  intros Delta tau rho delta (_ & HD & _); split; [apply T_false, HD |].
  intros sigma; apply E_refl, T_false, wf_ctx_dsubst, HD.
Qed.

(** Under hypotheses that a stage satisfies, equal types have one
    shape, which [glue_shape] reads off the converted gluing. *)
Lemma glued_T_conv phi Gamma t A B :
  glued_has_ty phi Gamma t A -> ty_eq phi Gamma A B -> glued_has_ty phi Gamma t B.
Proof.
  intros Ht HAB Delta tau rho delta Hg.
  pose proof (glue_conv _ _ _ _ _ _ (Ht _ _ _ _ Hg) (glue_env_ty_eq _ _ _ _ _ _ Hg _ _ HAB))
    as G.
  rewrite (glue_shape _ _ _ _ _ G), shape_of_subst, shape_of_dsubst in G; exact G.
Qed.
