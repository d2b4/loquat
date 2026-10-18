(** Pure call-by-value reduction in the λ-calculus with a cost monad is
    deterministic and values do not reduce; with the lemmas on
    reduction and execution sequences that the normalization proof
    uses.

    Source: Written here, following Software Foundations volume 2,
    chapters Smallstep and Norm (Pierce et al.), as in
    `Fuzz/Determinism.v`.

    System: Cost. Layer: syntactic metatheory.
    Dependencies: Cost.Syntax, Cost.Typing, Cost.Safety, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations Arith.
From Loquat.Cost Require Import Syntax Typing Safety.
Import ListNotations.

Implicit Types (t u v : tm).

(** Reflexive-transitive closure of pure reduction. *)
Definition steps : tm -> tm -> Prop := clos_refl_trans_1n tm step.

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

(** A term that reduces purely executes only by that reduction. *)
Lemma exec_step_det t t' k t'' : step t t' -> exec k t t'' -> k = 0 /\ t'' = t'.
Proof.
  intros Hs He. destruct He as [t0 t1 Hs' | v u Hv | k t0 t1 u He | t0].
  - split; [reflexivity | eapply step_deterministic; eauto].
  - inversion Hs.
  - inversion Hs.
  - inversion Hs.
Qed.

(** * Reduction sequences *)

Lemma steps_trans t u v : steps t u -> steps u v -> steps t v.
Proof.
  intros H1 H2. apply clos_rt_rt1n.
  eapply rt_trans; apply clos_rt1n_rt; eassumption.
Qed.

Lemma steps_step t t' u : step t t' -> steps t' u -> steps t u.
Proof. intros Hs H; econstructor 2; eassumption. Qed.

(** Reduction under the evaluation context [F]. *)
Lemma steps_cong (F : tm -> tm) :
  (forall t t', step t t' -> step (F t) (F t')) ->
  forall t t', steps t t' -> steps (F t) (F t').
Proof.
  intros HF. induction 1; [constructor | econstructor 2; eauto].
Qed.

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

(** * Execution sequences *)

Lemma execs_trans k k' t u v :
  execs k t u -> execs k' u v -> execs (k + k') t v.
Proof.
  induction 1 as [t | k1 k2 t t' t'' He Hs IH]; intros H; [exact H |].
  rewrite <- Nat.add_assoc. econstructor; eauto.
Qed.

Lemma steps_execs t t' : steps t t' -> execs 0 t t'.
Proof.
  induction 1; [constructor |].
  eapply (execs_step 0 0); [apply E_pure; eassumption | auto].
Qed.

Lemma execs_bind k t t' u : execs k t t' -> execs k (bind t u) (bind t' u).
Proof.
  induction 1; [constructor | econstructor; [apply E_bind |]; eauto].
Qed.

(** A term that reduces purely reaches each returned value through that
    reduction, counting the same steps. *)
Lemma execs_step_ret t t' k v :
  step t t' -> execs k t (ret v) -> value v -> execs k t' (ret v).
Proof.
  intros Hs He Hv. inversion He as [t0 E | k1 k2 t0 t1 t2 He1 Hs2]; subst.
  - exfalso. eapply value_no_step; [constructor; exact Hv | exact Hs].
  - destruct (exec_step_det _ _ _ _ Hs He1) as [-> ->]. exact Hs2.
Qed.
