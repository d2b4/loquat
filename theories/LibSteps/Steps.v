(** Facts about reduction sequences that hold for any reduction
    relation: a sequence of steps, [clos_refl_trans_1n] of a relation,
    is transitive, a function that maps each step to a step maps each
    sequence to a sequence, and, for a deterministic relation whose
    values do not step, a step out of a term that reaches a value
    still reaches it, and a term reaches at most one value. The
    non-dependent systems define [steps] as this closure of their
    [step] and use these facts.

    Source: Written here, following Software Foundations volume 2,
    Programming Language Foundations (Pierce et al.), version 7.1 of
    2026-08-24: the theorem multi_trans of chapter Smallstep
    (§Multi-Step Reduction) and its multistep_congr_1 and
    multistep_congr_2 (§Normal Forms Again), here one congruence for any
    function that preserves a step; its normal_forms_unique (§Normal
    Forms Again), here [steps_value_unique], for a deterministic
    relation and values that do not step; and the forward direction of
    the step_preserves_halting of chapter Norm (§Normalization), here
    [steps_step_value]. They collect the lemmas the systems' copies
    in their [Determinism.v] stated until 2026-10-19 (and, for
    [steps_step_value], until 2026-10-20), and the
    [steps_value_unique] that the [Canonicity.v] of STLC, STLC_Scoped,
    STLC_Intrinsic and SystemT stated until 2026-10-20.

    System: LibSteps. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import Relations.

Section Steps.

Context {A : Type} {R : relation A}.

Lemma steps_trans t u v :
  clos_refl_trans_1n A R t u -> clos_refl_trans_1n A R u v ->
  clos_refl_trans_1n A R t v.
Proof.
  intros H1 H2. apply clos_rt_rt1n.
  eapply rt_trans; apply clos_rt1n_rt; eassumption.
Qed.

(** Reduction under the evaluation context [F]. *)
Lemma steps_cong (F : A -> A) :
  (forall t t', R t t' -> R (F t) (F t')) ->
  forall t t', clos_refl_trans_1n A R t t' ->
  clos_refl_trans_1n A R (F t) (F t').
Proof.
  intros HF. induction 1; [constructor | econstructor 2; eauto].
Qed.

(** A term that steps reaches each of its values through that step,
    when [R] is deterministic and the terms in [V] do not step. *)
Lemma steps_step_value (V : A -> Prop) :
  (forall t u1 u2, R t u1 -> R t u2 -> u1 = u2) ->
  (forall v, V v -> forall t, ~ R v t) ->
  forall t t' v, R t t' -> clos_refl_trans_1n A R t v -> V v ->
  clos_refl_trans_1n A R t' v.
Proof.
  intros Hdet Hval t t' v Hs Hv HV. destruct Hv as [|u w Hu Huv].
  - exfalso. exact (Hval _ HV _ Hs).
  - rewrite (Hdet _ _ _ Hs Hu). exact Huv.
Qed.

(** A term reaches at most one value, under the same hypotheses. *)
Lemma steps_value_unique (V : A -> Prop) :
  (forall t u1 u2, R t u1 -> R t u2 -> u1 = u2) ->
  (forall v, V v -> forall t, ~ R v t) ->
  forall t v1 v2, clos_refl_trans_1n A R t v1 -> V v1 ->
  clos_refl_trans_1n A R t v2 -> V v2 -> v1 = v2.
Proof.
  intros Hdet Hval t v1 v2 H1 Hv1. revert v2.
  induction H1 as [t | t t' u Hs H1 IH]; intros v2 H2 Hv2.
  - destruct H2 as [| u w Hu _]; [reflexivity |].
    exfalso. exact (Hval _ Hv1 _ Hu).
  - apply IH; [exact Hv1 | | exact Hv2].
    exact (steps_step_value V Hdet Hval _ _ _ Hs H2 Hv2).
Qed.

End Steps.
