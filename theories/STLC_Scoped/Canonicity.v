(** Canonicity of the scope-indexed simply typed λ-calculus with
    booleans: every closed term of type [TBool] evaluates to [tru] or to
    [fls].

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002: canonicity is derived from normalization (chapter
    12) and the canonical-forms lemma (lemma 9.3.4), as
    `STLC/Canonicity.v` does.

    System: STLC_Scoped. Layer: semantic metatheory.
    Dependencies: STLC_Scoped.Syntax, STLC_Scoped.Typing,
    STLC_Scoped.Safety, STLC_Scoped.Determinism,
    STLC_Scoped.Normalization, LibSteps.Steps, Stdlib.

    License: MIT. *)

From Stdlib Require Import Relations.
From Loquat.LibSteps Require Import Steps.
From Loquat.STLC_Scoped Require Import
  Syntax Typing Safety Determinism Normalization.

(** * Evaluation to a canonical value *)

(** A closed well-typed term reduces to a value of the same type. *)
Lemma eval_typed t A :
  has_type empty t A ->
  exists v, steps t v /\ value v /\ has_type empty v A.
Proof.
  intros Ht. destruct (normalization _ _ Ht) as [v [Hs Hv]].
  exists v. eauto using steps_preservation.
Qed.

(** * Canonicity *)

Theorem canonicity t :
  has_type empty t TBool -> steps t tru \/ steps t fls.
Proof.
  intros Ht. destruct (eval_typed _ _ Ht) as [v [Hs [Hv Hvt]]].
  destruct (canonical_bool _ _ Hvt Hv) as [-> | ->]; auto.
Qed.

(** At function type the canonical forms are abstractions, whose bodies
    live in the scope with one variable. *)
Theorem canonicity_arr t A B :
  has_type empty t (TArr A B) ->
  exists t0 : tm 1, steps t (lam A t0) /\ has_type (scons A empty) t0 B.
Proof.
  intros Ht. destruct (eval_typed _ _ Ht) as [v [Hs [Hv Hvt]]].
  destruct (canonical_arr _ _ _ _ Hvt Hv) as [t0 ->].
  inversion Hvt; subst. eauto.
Qed.

(** A term reduces to at most one value (LibSteps), so the two
    boolean results of [canonicity] exclude each other. *)
Corollary canonicity_unique t : steps t tru -> steps t fls -> False.
Proof.
  intros H1 H2.
  discriminate (steps_value_unique value step_deterministic
    (fun v Hv t => value_no_step v t Hv) _ _ _ H1 v_tru H2 v_fls).
Qed.

Example canonicity_example :
  steps (app (lam TBool (ite (var here) fls tru)) fls) tru.
Proof.
  econstructor 2; [apply S_beta; constructor |].
  econstructor 2; [apply S_ite_fls | constructor].
Qed.
