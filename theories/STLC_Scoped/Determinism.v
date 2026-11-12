(** Call-by-value reduction of scope-indexed terms is deterministic, and
    the facts about reduction sequences that the normalization proof
    uses.

    Source: Written here, following Software Foundations volume 2,
    Programming Language Foundations (Pierce et al.), version 7.1 of
    2026-08-24: the lemmas step_deterministic (§Determinism),
    value__normal (§Reduction), step_preserves_halting (§Normalization)
    and multistep_App2 (§Congruence Lemmas on Multistep) of chapter
    Norm, for this file's language, and the congruence multistep_congr_1
    of chapter Smallstep (§Normal Forms Again), here at the condition of
    [ite]; [steps_preservation], where present, is written here; as
    `STLC/Determinism.v` does.

    System: STLC_Scoped. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import Relations.
From Loquat.LibSteps Require Steps.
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

Lemma steps_app2 f u v : value f -> steps u v -> steps (app f u) (app f v).
Proof.
  intros Hf. apply (Steps.steps_cong (app f)). intros ? ? ?. now apply S_app2.
Qed.

Lemma steps_ite c c' t e : steps c c' -> steps (ite c t e) (ite c' t e).
Proof.
  apply (Steps.steps_cong (fun c => ite c t e)). intros ? ? ?. now apply S_ite.
Qed.

Lemma steps_preservation (G : ctx 0) t t' A :
  steps t t' -> has_type G t A -> has_type G t' A.
Proof. induction 1; eauto using preservation. Qed.

(** * Halting is invariant under a step *)

Lemma halts_step t t' :
  step t t' -> (exists v, steps t v /\ value v) ->
  exists v, steps t' v /\ value v.
Proof.
  intros Hs [v [Hv Hval]]. exists v. split; [|assumption].
  exact (Steps.steps_step_value value step_deterministic
    (fun v Hv t => value_no_step v t Hv) _ _ _ Hs Hv Hval).
Qed.

Lemma halts_step_back t t' :
  step t t' -> (exists v, steps t' v /\ value v) ->
  exists v, steps t v /\ value v.
Proof.
  intros Hs [v [Hv Hval]]. exists v. split; [econstructor 2; eauto | auto].
Qed.
