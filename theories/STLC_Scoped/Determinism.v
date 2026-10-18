(** Call-by-value reduction of scope-indexed terms is deterministic, and
    the facts about reduction sequences that the normalization proof
    uses.

    Source: Written here, following Software Foundations volume 2,
    chapters Smallstep and Norm (Pierce et al.), as `STLC/Determinism.v`
    does.

    System: STLC_Scoped. Layer: syntactic metatheory.
    Dependencies: STLC_Scoped.Syntax, STLC_Scoped.Typing,
    STLC_Scoped.Safety, Stdlib.

    License: MIT. *)

From Stdlib Require Import Relations.
From Loquat.STLC_Scoped Require Import Syntax Typing Safety.

(** * Values are normal *)

Lemma value_no_step v t : value v -> ~ step v t.
Proof. intros Hv Hs; inversion Hv; subst; inversion Hs. Qed.

(** * Determinism *)

Theorem step_deterministic t t1 t2 : step t t1 -> step t t2 -> t1 = t2.
Proof.
  intros H1. revert t2.
  induction H1; intros t2 H2; inversion H2; subst;
    try reflexivity; try solve [f_equal; auto];
    exfalso;
    match goal with
    | H : step ?v _ |- _ =>
        eapply (value_no_step v); [first [assumption | constructor] | exact H]
    end.
Qed.

(** * Reduction sequences *)

Lemma steps_trans t u v : steps t u -> steps u v -> steps t v.
Proof.
  intros H1 H2. apply clos_rt_rt1n.
  eapply rt_trans; apply clos_rt1n_rt; eassumption.
Qed.

Lemma steps_app2 f u v : value f -> steps u v -> steps (app f u) (app f v).
Proof.
  intros Hf. induction 1; [constructor |].
  econstructor 2; [apply S_app2; eassumption | assumption].
Qed.

Lemma steps_ite c c' t e : steps c c' -> steps (ite c t e) (ite c' t e).
Proof.
  induction 1; [constructor |].
  econstructor 2; [apply S_ite; eassumption | assumption].
Qed.

Lemma steps_preservation (G : ctx 0) t t' A :
  steps t t' -> has_type G t A -> has_type G t' A.
Proof. induction 1; eauto using preservation. Qed.

(** * Halting is invariant under a step *)

Lemma halts_step t t' :
  step t t' -> (exists v, steps t v /\ value v) ->
  exists v, steps t' v /\ value v.
Proof.
  intros Hs [v [Hv Hval]]. inversion Hv; subst.
  - exfalso. eapply value_no_step; eauto.
  - exists v. split; [|assumption].
    match goal with H : step t ?y |- _ =>
      rewrite (step_deterministic _ _ _ Hs H); assumption end.
Qed.

Lemma halts_step_back t t' :
  step t t' -> (exists v, steps t' v /\ value v) ->
  exists v, steps t v /\ value v.
Proof.
  intros Hs [v [Hv Hval]]. exists v. split; [econstructor 2; eauto | auto].
Qed.
