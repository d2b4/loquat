(** Call-by-value reduction in the graded λ-calculus is deterministic,
    and the facts about reduction sequences that the normalization
    proof uses.

    Source: Written here, following Software Foundations volume 2,
    chapters Smallstep and Norm (Pierce et al.), as in
    `SystemT/Determinism.v`.

    System: Graded. Layer: syntactic metatheory.
    Dependencies: Graded.Semiring, Graded.Syntax, Graded.Typing,
    Graded.Safety, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.Graded Require Import Semiring Syntax Typing Safety.
Import ListNotations.

Section Determinism.
Context {R : semiring}.
Implicit Types (t u v : @tm R).

(** * Values are normal *)

Lemma value_no_step v : value v -> forall t, ~ step v t.
Proof.
  induction 1; intros t' Hs; inversion Hs; subst;
    match goal with
    | IH : forall t, ~ step ?v t, H : step ?v _ |- _ => exact (IH _ H)
    end.
Qed.

(** * Determinism *)

Theorem step_deterministic t t1 t2 : step t t1 -> step t t2 -> t1 = t2.
Proof.
  intros H1. revert t2.
  induction H1; intros t2 H2; inversion H2; subst;
    try reflexivity; try solve [f_equal; auto];
    exfalso;
    match goal with
    | H : step ?v _ |- _ =>
        eapply (value_no_step v); [solve [eauto using value] | exact H]
    end.
Qed.

(** * Reduction sequences *)

Lemma steps_step t t' u : step t t' -> steps t' u -> steps t u.
Proof. intros Hs H; econstructor 2; eassumption. Qed.

Lemma steps_preservation t t' A :
  steps t t' -> has_type [] t A -> has_type [] t' A.
Proof. induction 1; eauto using preservation. Qed.

(** A term that steps reaches each of its values through that step. *)
Lemma steps_step_value t t' v :
  step t t' -> steps t v -> value v -> steps t' v.
Proof.
  intros Hs Hv Hval. inversion Hv; subst.
  - exfalso. eapply value_no_step; eauto.
  - match goal with H : step t ?y |- _ =>
      rewrite (step_deterministic _ _ _ Hs H); assumption end.
Qed.

End Determinism.
