(** Normalization of the intrinsically typed simply typed λ-calculus
    with booleans: every closed term reduces to a value under
    call-by-value.

    Source: Written here, by Tait's method (Intensional Interpretations
    of Functionals of Finite Type I, JSL 32(2), 1967, cited from memory,
    without locator), in the arrangement of chapter Norm of Software
    Foundations volume 2, Programming Language Foundations (Pierce et
    al.), version 7.1 of 2026-08-24: the relation of its §The N
    relation, named [R] here, its invariance under reduction in both
    directions (§Membership in N_T Is Invariant Under Reduction), and
    its lemma typable_N and Theorem normalization (§Completed Proof
    using N). The fundamental lemma substitutes in parallel for de
    Bruijn indices, where Norm closes named variables by a
    multi-substitution and an instantiation whose terms are values; here
    the substituted terms are related closed terms, as in
    `STLC/Normalization.v`. Its terms are intrinsically typed, so the
    relation has no typing conjunct.

    System: STLC_Intrinsic. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.LibSteps Require Import Steps.
From Loquat.STLC_Intrinsic Require Import Syntax Sigma Safety Determinism.
Import ListNotations.

(** * The logical relation *)

(** [R A t]: the closed term [t] of type [A] halts and, at function
    type, sends related arguments to related results. Unlike in
    `STLC/Normalization.v`, the relation is indexed by the type of its
    terms, so it needs no typing conjunct. *)
Fixpoint R (A : ty) : tm [] A -> Prop :=
  match A with
  | TBool => fun t => halts t
  | TArr A1 A2 => fun t => halts t /\ forall u, R A1 u -> R A2 (app t u)
  end.

Lemma R_halts A t : R A t -> halts t.
Proof. destruct A; simpl; tauto. Qed.

(** * Closure of the relation under reduction *)

Lemma R_step_forward A : forall t t', step t t' -> R A t -> R A t'.
Proof.
  induction A as [| A1 _ A2 IH]; intros t t' Hs; simpl.
  - apply halts_step, Hs.
  - intros [Hh Hr]. split; [eapply halts_step; eauto |].
    intros u Hu. apply (IH (app t u)); [now constructor | exact (Hr u Hu)].
Qed.

Lemma R_step_backward A : forall t t', step t t' -> R A t' -> R A t.
Proof.
  induction A as [| A1 _ A2 IH]; intros t t' Hs; simpl.
  - apply halts_step_back, Hs.
  - intros [Hh Hr]. split; [eapply halts_step_back; eauto |].
    intros u Hu. apply (IH (app t u) (app t' u)); [now constructor |].
    exact (Hr u Hu).
Qed.

Lemma R_steps_forward A t t' : steps t t' -> R A t -> R A t'.
Proof. induction 1; eauto using R_step_forward. Qed.

Lemma R_steps_backward A t t' : steps t t' -> R A t' -> R A t.
Proof. induction 1; eauto using R_step_backward. Qed.

(** * The fundamental lemma *)

(** A closed substitution whose terms are related. Its terms are closed
    by its type, so no closedness conjunct is needed. *)
Definition R_subst {G} (sigma : substitution G []) : Prop :=
  forall A x, R A (sigma A x).

Lemma R_subst_cons G (sigma : substitution G []) A (v : tm [] A) :
  R_subst sigma -> R A v -> R_subst (scons v sigma).
Proof. intros Hs Hv B [e | y]; simpl; [destruct e; exact Hv | apply Hs]. Qed.

Lemma fundamental G A (t : tm G A) :
  forall sigma : substitution G [], R_subst sigma -> R A (subst sigma t).
Proof.
  induction t as [G A x | G A B t IH | G A B t IHt u IHu | G | G
                 | G A c IHc t IHt e IHe];
    intros sigma Hs; simpl.
  - apply Hs.
  - split; [exists (lam (subst (up sigma) t)); split; constructor |].
    intros u Hu. destruct (R_halts _ _ Hu) as [v [Huv Hv]].
    assert (HRv : R A v) by eauto using R_steps_forward.
    eapply R_steps_backward.
    + eapply steps_trans; [apply steps_app2; [constructor | exact Huv] |].
      econstructor 2; [apply S_beta; exact Hv | constructor].
    + rewrite subst1_up. apply IH, R_subst_cons; assumption.
  - destruct (IHt sigma Hs) as [_ Happ]. apply Happ, IHu, Hs.
  - exists tru. split; constructor.
  - exists fls. split; constructor.
  - destruct (IHc sigma Hs) as [v [Hcv Hv]].
    destruct (canonical_forms _ _ _ Hv) as [-> | ->].
    + eapply R_steps_backward; [| apply IHt, Hs].
      eapply steps_trans; [apply steps_ite, Hcv |].
      econstructor 2; [constructor | constructor].
    + eapply R_steps_backward; [| apply IHe, Hs].
      eapply steps_trans; [apply steps_ite, Hcv |].
      econstructor 2; [constructor | constructor].
Qed.

(** * Normalization *)

Theorem normalization A (t : tm [] A) : halts t.
Proof.
  assert (Hs : R_subst (@ids [])) by (intros B []).
  pose proof (fundamental _ _ t _ Hs) as HR.
  rewrite subst_ids in HR. exact (R_halts _ _ HR).
Qed.
