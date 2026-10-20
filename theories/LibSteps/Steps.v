(** Facts about reduction sequences that hold for any reduction
    relation: a sequence of steps, [clos_refl_trans_1n] of a relation,
    is transitive, and a function that maps each step to a step maps
    each sequence to a sequence. The non-dependent systems define
    [steps] as this closure of their [step] and use both facts.

    Source: Written here, following Software Foundations volume 2,
    chapter Smallstep (Pierce et al.), the lemmas the systems' copies
    in their [Determinism.v] stated until 2026-10-19.

    System: LibSteps. Layer: syntactic metatheory.
    Dependencies: Stdlib.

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

End Steps.
