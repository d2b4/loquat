(** The model of C1b-SNe's judgments in the domain of Evaluation.v: a
    value is well typed when its readings are at every stage, in the
    sense of C1b's TypedReadings.v; and the semantic counterparts of
    the rules that the fundamental lemma (Completeness.v) uses.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §6.1
    (the PER model, pp. 23–26) and the realizability of reflected
    neutrals in §6.2 (p. 27). Departures:
    - Two values are related when their readings are equal at every
      stage, so the model needs no partial equivalence of its own: it
      only says which readings are well typed and which types well
      formed (TypedReadings.v), stage by stage.
    - Types depend on terms only through the endpoints of path types,
      so the model is indexed by a type's shape, not by a semantic
      universe.

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.EvalSubst,
    CartesianPaths.TypedReadings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export TypedReadings.
From Loquat.CartesianPaths_SNe Require Export EvalSubst.
Import ListNotations.

(** * Well-typed values *)

Definition typed (s : shape) (T : tval) (v : val) : Prop :=
  forall sigma, rtyped s (T sigma) (v sigma).

Definition wf (s : shape) (T : tval) : Prop := forall sigma, rwf s (T sigma).

(** An environment fits [Γ] when its values read pointwise equal
    stages alike and each is well typed at its variable's type. *)
Definition good (Gamma : list ty) (rho : nat -> val) (delta : stage) : Prop :=
  erel rho rho /\
  forall n A, in_ctx Gamma n A -> typed (shape_of A) (evalty A rho delta) (rho n).

(** * Evaluation at a stage *)

Lemma eval_stage t rho delta sigma :
  erel rho rho -> req (eval t rho delta sigma) (eval t (venv sigma rho) (dcomp sigma delta) dvar).
Proof.
  intros H; eapply req_trans; [| apply (eval_nat t rho delta sigma H), seq_refl].
  apply eval_ext; [exact H | apply seq_refl | intros n; symmetry; apply dsubst_id].
Qed.

Lemma evalty_stage A rho delta sigma :
  erel rho rho ->
  rteq (evalty A rho delta sigma) (evalty A (venv sigma rho) (dcomp sigma delta) dvar).
Proof.
  intros H; eapply rteq_trans; [| apply (evalty_nat A rho delta sigma H), seq_refl].
  apply evalty_ext; [exact H | apply seq_refl | intros n; symmetry; apply dsubst_id].
Qed.

Lemma eval_dsubst1 t r rho delta sigma :
  erel rho rho ->
  req (eval (tm_dsubst1 r t) rho delta sigma)
    (eval t (venv sigma rho) (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)) dvar).
Proof.
  intros H; eapply req_trans; [apply (eval_dsubst t rho delta _ H), seq_refl |].
  eapply req_trans; [apply eval_stage, H |].
  apply eval_ext; [apply erel_venv; auto using seq_refl | apply dsubst1_seq | apply seq_refl].
Qed.

Lemma evalty_dsubst1 A r rho delta sigma :
  erel rho rho ->
  rteq (evalty (ty_dsubst1 r A) rho delta sigma)
    (evalty A (venv sigma rho) (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)) dvar).
Proof.
  intros H; eapply rteq_trans; [apply (evalty_dsubst A rho delta _ H), seq_refl |].
  eapply rteq_trans; [apply evalty_stage, H |].
  apply evalty_ext; [apply erel_venv; auto using seq_refl | apply dsubst1_seq | apply seq_refl].
Qed.

(** * Environments under a binder of a dimension *)

Lemma good_dshift Gamma rho delta sigma r :
  good Gamma rho delta -> good (dshift_ctx Gamma) (venv sigma rho) (dscons r (dcomp sigma delta)).
Proof.
  intros [He Hg]; split; [apply erel_venv; auto using seq_refl |].
  intros n B HB k; destruct (in_ctx_dshift_inv _ _ _ HB) as (A & HA & ->).
  unfold ty_dshift; rewrite shape_of_dsubst.
  eapply rtyped_rteq; [apply (Hg _ _ HA (dcomp k sigma)) |].
  eapply rteq_trans; [apply (evalty_nat A rho delta sigma He), seq_refl |].
  apply rteq_sym; eapply rteq_trans; [apply (evalty_dsubst A _ _ _ (erel_venv _ _ _ _ He
    (seq_refl _))), seq_refl |].
  apply evalty_ext; [apply erel_venv; auto using seq_refl | apply dshift_seq | apply seq_refl].
Qed.
