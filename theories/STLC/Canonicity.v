(** Canonicity of the simply typed λ-calculus with booleans: every
    closed term of type [TBool] evaluates to [tru] or to [fls], and to
    only one of them; a closed term of function type evaluates to an
    abstraction.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002: canonicity is derived from normalization (chapter
    12) and the canonical-forms lemma (lemma 9.3.4).

    System: STLC. Layer: semantic metatheory.
    Dependencies: STLC.Syntax, STLC.Typing, STLC.Safety,
    STLC.Determinism, STLC.Normalization, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.STLC Require Import
  Syntax Typing Safety Determinism Normalization.
Import ListNotations.

(** * Evaluation to a canonical value *)

(** A closed well-typed term reduces to a value of the same type. *)
Lemma eval_typed t A :
  has_type [] t A -> exists v, steps t v /\ value v /\ has_type [] v A.
Proof.
  intros Ht. destruct (normalization _ _ Ht) as [v [Hs Hv]].
  exists v. eauto using steps_preservation.
Qed.

(** * Canonicity *)

Theorem canonicity t :
  has_type [] t TBool -> steps t tru \/ steps t fls.
Proof.
  intros Ht. destruct (eval_typed _ _ Ht) as [v [Hs [Hv Hvt]]].
  destruct (canonical_bool _ Hvt Hv) as [-> | ->]; auto.
Qed.

(** At function type the canonical forms are abstractions. *)
Theorem canonicity_arr t A B :
  has_type [] t (TArr A B) ->
  exists t0, steps t (lam A t0) /\ has_type [A] t0 B.
Proof.
  intros Ht. destruct (eval_typed _ _ Ht) as [v [Hs [Hv Hvt]]].
  destruct (canonical_arr _ _ _ Hvt Hv) as [t0 ->].
  inversion Hvt; subst. eauto.
Qed.

(** A term reduces to at most one value, so the two boolean results of
    [canonicity] exclude each other. *)
Lemma steps_value_unique t v1 v2 :
  steps t v1 -> value v1 -> steps t v2 -> value v2 -> v1 = v2.
Proof.
  intros H1 Hv1. revert v2. induction H1 as [t | t t' u Hs H1 IH];
    intros v2 H2 Hv2; inversion H2 as [| y ? Hy Hy']; subst; auto.
  - exfalso. exact (value_no_step _ _ Hv1 Hy).
  - exfalso. exact (value_no_step _ _ Hv2 Hs).
  - apply IH; auto. rewrite (step_deterministic _ _ _ Hs Hy). exact Hy'.
Qed.

Corollary canonicity_unique t : steps t tru -> steps t fls -> False.
Proof.
  intros H1 H2.
  discriminate (steps_value_unique _ _ _ H1 v_tru H2 v_fls).
Qed.

Example canonicity_example :
  steps (app (lam TBool (ite (var 0) fls tru)) fls) tru.
Proof.
  econstructor 2; [apply S_beta; constructor |].
  econstructor 2; [apply S_ite_fls | constructor].
Qed.
