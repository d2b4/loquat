(** Call-by-value reduction in the intrinsically typed simply typed
    λ-calculus is deterministic, and the facts about reduction sequences
    that the normalization proof uses.

    Source: Written here, following Software Foundations volume 2,
    Programming Language Foundations (Pierce et al.), version 7.1 of
    2026-08-24: the lemmas step_deterministic (§Determinism),
    value__normal (§Reduction), step_preserves_halting (§Normalization)
    and multistep_App2 (§Congruence Lemmas on Multistep) of chapter
    Norm, for this file's language, and the congruence multistep_congr_1
    of chapter Smallstep (§Normal Forms Again), here at the condition of
    [ite]; [steps_preservation], where present, is written here; as in
    `STLC/Determinism.v`. Inverting a reduction between indexed terms
    yields equalities of dependent pairs, removed with the decidable
    equality of types (Hedberg, A Coherence Theorem for Martin-Löf's
    Type Theory, JFP 8(4), 1998, as [Eqdep_dec] in the Rocq standard
    library), so no axiom is used.

    System: STLC_Intrinsic. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List Relations Eqdep_dec.
From Loquat.LibSteps Require Steps.
From Loquat.STLC_Intrinsic Require Import Syntax Safety.
Import ListNotations.

(** Remove the equalities of dependent pairs that [inversion] leaves. *)
Ltac inj_pairs :=
  repeat match goal with
  | H : existT _ _ _ = existT _ _ _ |- _ =>
      apply (inj_pair2_eq_dec _ ty_eq_dec) in H; subst
  end.

(** * Values are normal *)

Lemma value_no_step G A (v t : tm G A) : value v -> ~ step v t.
Proof. intros Hv Hs; destruct Hv; inversion Hs. Qed.

(** * Determinism *)

Theorem step_deterministic G A (t t1 t2 : tm G A) :
  step t t1 -> step t t2 -> t1 = t2.
Proof.
  intros H1. revert t2.
  induction H1; intros t2 H2; inversion H2; inj_pairs;
    try reflexivity; try solve [f_equal; auto];
    exfalso;
    match goal with
    | H : step ?v _ |- _ =>
        eapply (value_no_step _ _ v); [solve [eauto using value] | exact H]
    end.
Qed.

(** * Reduction sequences *)

Lemma steps_app2 G A B (f : tm G (TArr A B)) (u v : tm G A) :
  value f -> steps u v -> steps (app f u) (app f v).
Proof.
  intros Hf. induction 1; [constructor |].
  econstructor 2; [apply S_app2; eassumption | assumption].
Qed.

Lemma steps_ite G A (c c' : tm G TBool) (t e : tm G A) :
  steps c c' -> steps (ite c t e) (ite c' t e).
Proof.
  induction 1; [constructor |].
  econstructor 2; [apply S_ite; eassumption | assumption].
Qed.

(** * Halting is invariant under a step *)

Definition halts {G A} (t : tm G A) : Prop := exists v, steps t v /\ value v.

Lemma halts_step G A (t t' : tm G A) : step t t' -> halts t -> halts t'.
Proof.
  intros Hs [v [Hv Hval]]. exists v. split; [|assumption].
  exact (Steps.steps_step_value value (step_deterministic G A)
    (fun v Hv t => value_no_step G A v t Hv) _ _ _ Hs Hv Hval).
Qed.

Lemma halts_step_back G A (t t' : tm G A) : step t t' -> halts t' -> halts t.
Proof.
  intros Hs [v [Hv Hval]]. exists v. split; [econstructor 2; eauto | auto].
Qed.
