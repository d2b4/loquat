(** Evaluation of C1b at a stage: a value read at a stage [σ] over
    [δ] is the value of the same term evaluated at [σ] after [δ] and
    read at the identity, and a substitution of one dimension for the
    variable [0] is evaluated by extending the stage.

    Source: Written here, following CartesianPaths_SNe's Model.v
    (C1b-SNe), where these lemmas sit beside the model, from the
    naturality and substitution laws of EvalLaws.v and EvalSubst.v.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.EvalTmSubst, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export EvalTmSubst.

(** * Evaluation at a stage *)

Lemma eval_stage t rho delta sigma :
  erel rho rho ->
  req (eval t rho delta sigma)
    (eval t (venv sigma rho) (dcomp sigma delta) dvar).
Proof.
  intros H; eapply req_trans;
    [| apply (eval_nat t rho delta sigma H), seq_refl].
  apply eval_ext;
    [exact H | apply seq_refl | intros n; symmetry; apply dsubst_id].
Qed.

Lemma evalty_stage A rho delta sigma :
  erel rho rho ->
  rteq (evalty A rho delta sigma)
    (evalty A (venv sigma rho) (dcomp sigma delta) dvar).
Proof.
  intros H; eapply rteq_trans;
    [| apply (evalty_nat A rho delta sigma H), seq_refl].
  apply evalty_ext;
    [exact H | apply seq_refl | intros n; symmetry; apply dsubst_id].
Qed.

Lemma dsubst1_seq r sigma delta :
  seq (dcomp sigma (dcomp delta (dscons r dvar)))
    (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)).
Proof. intros [| n]; reflexivity. Qed.

Lemma eval_dsubst1 t r rho delta sigma :
  erel rho rho ->
  req (eval (tm_dsubst1 r t) rho delta sigma)
    (eval t (venv sigma rho)
       (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)) dvar).
Proof.
  intros H; eapply req_trans; [apply (eval_dsubst t rho delta _ H), seq_refl |].
  eapply req_trans; [apply eval_stage, H |].
  apply eval_ext;
    [apply erel_venv; auto using seq_refl | apply dsubst1_seq | apply seq_refl].
Qed.

Lemma evalty_dsubst1 A r rho delta sigma :
  erel rho rho ->
  rteq (evalty (ty_dsubst1 r A) rho delta sigma)
    (evalty A (venv sigma rho)
       (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)) dvar).
Proof.
  intros H; eapply rteq_trans;
    [apply (evalty_dsubst A rho delta _ H), seq_refl |].
  eapply rteq_trans; [apply evalty_stage, H |].
  apply evalty_ext;
    [apply erel_venv; auto using seq_refl | apply dsubst1_seq | apply seq_refl].
Qed.

Lemma dshift_seq r D : seq (dcomp (dscons r D) dshift) D.
Proof. intros n; reflexivity. Qed.
