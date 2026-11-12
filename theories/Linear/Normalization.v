(** Normalization of the multiplicative linear λ-calculus: every closed
    well-typed term reduces to a value under call-by-value, because
    every step shrinks it.

    Source: Written here. No logical relation is needed: by
    `Linear/Bound.v` each step of a closed linear term decreases its
    size, as cut elimination shrinks multiplicative proofs (Girard,
    Linear Logic, TCS 50, 1987, §II.3, p. 5: without structural rules
    "the proofs diminish in size during normalization"), and by
    progress a term that cannot step is a value.

    System: Linear. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Relations Lia.
From Loquat.Linear Require Import Syntax Typing Safety Bound.
Import ListNotations.

Definition halts (t : tm) : Prop := exists v, steps t v /\ value v.

(** By induction on a bound for the size. *)
Lemma halts_size n : forall t A,
  size t <= n -> has_type [] t A -> halts t.
Proof.
  induction n as [| n IH]; intros t A Hn Ht.
  - destruct t; simpl in Hn; lia.
  - destruct (progress _ _ Ht) as [Hv | [t' Hs]].
    + exists t. split; [constructor | exact Hv].
    + pose proof (step_size _ _ _ Ht Hs).
      destruct (IH t' A ltac:(lia) (preservation _ _ _ Ht Hs))
        as [v [Hv Hval]].
      exists v. split; [econstructor 2; eassumption | exact Hval].
Qed.

Theorem normalization t A : has_type [] t A -> halts t.
Proof. intros Ht. eapply halts_size; [apply le_n | exact Ht]. Qed.
