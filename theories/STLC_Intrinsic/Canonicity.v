(** Canonicity of the intrinsically typed simply typed λ-calculus with
    booleans: every closed term of type [TBool] evaluates to [tru] or to
    [fls], and not to both.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002: canonicity is derived from normalization (chapter
    12) and the canonical-forms lemma (lemma 9.3.4), as in
    `STLC/Canonicity.v`.

    System: STLC_Intrinsic. Layer: semantic metatheory.
    Dependencies: STLC_Intrinsic.Syntax, STLC_Intrinsic.Safety,
    STLC_Intrinsic.Determinism, STLC_Intrinsic.Normalization, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.STLC_Intrinsic Require Import
  Syntax Safety Determinism Normalization.
Import ListNotations.

(** * Canonicity *)

(** Every closed term reduces to a canonical value of its type. The
    value's type needs no preservation lemma: it is the term's type. *)
Lemma eval_canonical A (t : tm [] A) :
  exists v, steps t v /\ value v /\ canonical A v.
Proof.
  destruct (normalization _ t) as [v [Hs Hv]].
  eauto using canonical_forms.
Qed.

Theorem canonicity (t : tm [] TBool) : steps t tru \/ steps t fls.
Proof.
  destruct (eval_canonical _ t) as [v [Hs [_ [-> | ->]]]]; auto.
Qed.

(** At function type the canonical forms are abstractions. *)
Theorem canonicity_arr A B (t : tm [] (TArr A B)) :
  exists t0 : tm [A] B, steps t (lam t0).
Proof.
  destruct (eval_canonical _ t) as [v [Hs [_ [t0 ->]]]]. eauto.
Qed.

(** A term reduces to at most one value, so the two boolean results of
    [canonicity] exclude each other. *)
Lemma steps_value_unique G A (t v1 v2 : tm G A) :
  steps t v1 -> value v1 -> steps t v2 -> value v2 -> v1 = v2.
Proof.
  intros H1 Hv1. revert v2. induction H1 as [t | t t' u Hs H1 IH];
    intros v2 H2 Hv2; inversion H2 as [| y ? Hy Hy']; subst; auto.
  - exfalso. exact (value_no_step _ _ _ _ Hv1 Hy).
  - exfalso. exact (value_no_step _ _ _ _ Hv2 Hs).
  - apply IH; auto. rewrite (step_deterministic _ _ _ _ _ Hs Hy). exact Hy'.
Qed.

Corollary canonicity_unique (t : tm [] TBool) :
  steps t tru -> steps t fls -> False.
Proof.
  intros H1 H2.
  discriminate (steps_value_unique _ _ _ _ _ H1 v_tru H2 v_fls).
Qed.

Example canonicity_example : steps (app neg fls) tru.
Proof.
  econstructor 2; [apply S_beta; constructor | cbn].
  econstructor 2; [apply S_ite_fls | constructor].
Qed.
