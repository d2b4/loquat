(** The Tait relation of System T with products and sums: closed terms
    of a type that reduce to a value, related componentwise at product
    and sum type, and its closure under reduction and at the recursor.
    `Normalization.v` proves every closed well-typed term related.

    Source: Written here, by Tait's method (Intensional Interpretations
    of Functionals of Finite Type I, JSL 32(2), 1967, cited from memory,
    without locator), in the arrangement of chapter Norm of Software
    Foundations volume 2, Programming Language Foundations (Pierce et
    al.), version 7.1 of 2026-08-24: the relation of its §The N
    relation, named [R] here, and its invariance under reduction in
    both directions (§Membership in N_T Is Invariant Under Reduction).
    The clauses for products, sums and the recursor are written here,
    where Norm leaves products as its exercise N_products and has no
    sums: at product and sum type the relation names the value a term
    reduces to, and the recursor case is an induction on the numeral.

    System: SystemT. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibSteps Require Import Steps.
From Loquat.SystemT Require Import Syntax Typing Safety Determinism.
Import ListNotations.

(** * The logical relation *)

Definition halts (t : tm) : Prop := exists v, steps t v /\ value v.

(** [R A t]: [t] is a closed term of type [A] that reduces to a value
    and, at function type, sends related arguments to related results.
    At product and sum type the value's components are related. *)
Fixpoint R (A : ty) (t : tm) : Prop :=
  has_type [] t A /\
  match A with
  | TNat => halts t
  | TArr A1 A2 => halts t /\ forall u, R A1 u -> R A2 (app t u)
  | TProd A1 A2 => exists v1 v2, steps t (tup v1 v2) /\
      value v1 /\ value v2 /\ R A1 v1 /\ R A2 v2
  | TSum A1 A2 =>
      (exists v, steps t (inj1 A2 v) /\ value v /\ R A1 v) \/
      (exists v, steps t (inj2 A1 v) /\ value v /\ R A2 v)
  end.

Lemma R_typed A t : R A t -> has_type [] t A.
Proof. destruct A; simpl; tauto. Qed.

Lemma R_halts A t : R A t -> halts t.
Proof.
  destruct A; simpl; [tauto | tauto | |];
    intros [_ H]; [destruct H as [v1 [v2 [H [H1 [H2 _]]]]] |
                   destruct H as [[v [H [Hv _]]] | [v [H [Hv _]]]]];
    eexists; split; eauto using value.
Qed.

(** * Closure of the relation under reduction *)

Lemma R_step_forward A : forall t t', step t t' -> R A t -> R A t'.
Proof.
  induction A as [| A1 _ A2 IH | A1 _ A2 _ | A1 _ A2 _];
    intros t t' Hs [Ht Hr]; (split; [eapply preservation; eauto |]).
  - destruct Hr as [v [Hv Hval]]. exists v. eauto using steps_step_value.
  - destruct Hr as [[v [Hv Hval]] Hr].
    split; [exists v; eauto using steps_step_value |].
    intros u Hu. apply (IH (app t u)); [now constructor | exact (Hr u Hu)].
  - destruct Hr as [v1 [v2 [Hv [H1 [H2 HR]]]]].
    exists v1, v2. eauto 6 using steps_step_value, value.
  - destruct Hr as [[v [Hv [Hval HR]]] | [v [Hv [Hval HR]]]].
    + left. exists v. eauto using steps_step_value, value.
    + right. exists v. eauto using steps_step_value, value.
Qed.

Lemma R_step_backward A : forall t t',
  has_type [] t A -> step t t' -> R A t' -> R A t.
Proof.
  induction A as [| A1 _ A2 IH | A1 _ A2 _ | A1 _ A2 _];
    intros t t' Ht Hs [Ht' Hr]; (split; [exact Ht |]).
  - destruct Hr as [v [Hv Hval]]. exists v. eauto using steps_step.
  - destruct Hr as [[v [Hv Hval]] Hr].
    split; [exists v; eauto using steps_step |].
    intros u Hu. apply (IH (app t u) (app t' u)).
    + econstructor; eauto using R_typed.
    + now constructor.
    + exact (Hr u Hu).
  - destruct Hr as [v1 [v2 [Hv HR]]]. eauto using steps_step.
  - destruct Hr as [[v [Hv HR]] | [v [Hv HR]]]; [left | right];
      eauto using steps_step.
Qed.

Lemma R_steps_forward A t t' : steps t t' -> R A t -> R A t'.
Proof. induction 1; eauto using R_step_forward. Qed.

Lemma R_steps_backward A t t' :
  steps t t' -> has_type [] t A -> R A t' -> R A t.
Proof.
  induction 1; intros Ht HR; auto.
  eapply R_step_backward; eauto using preservation.
Qed.

(** A related term reduces to a related value. *)
Lemma R_value A t : R A t -> exists v, steps t v /\ value v /\ R A v.
Proof.
  intros HR. destruct (R_halts _ _ HR) as [v [Hv Hval]].
  eauto using R_steps_forward.
Qed.

(** * The recursor *)

(** Every closed numeral is related at [TNat], so the recursor on a
    numeral is related at the type of its base case. *)
Lemma R_nrec A z s : R A z -> R (TArr TNat (TArr A A)) s ->
  forall v, value v -> has_type [] v TNat -> R A (nrec z s v).
Proof.
  intros Hz Hs. induction 1 as [| | | | | v Hv IH]; intros Ht;
    inversion Ht; subst.
  - eapply R_step_backward; [| apply S_nrec_zro | exact Hz].
    econstructor; eauto using R_typed.
  - assert (HRv : R TNat v)
      by (split; [assumption | exists v; split; [constructor | assumption]]).
    eapply R_step_backward; [| apply S_nrec_suc, Hv |].
    + econstructor; eauto using R_typed.
    + destruct Hs as [_ [_ Hs]]. destruct (Hs v HRv) as [_ [_ Hsv]].
      apply Hsv, IH. assumption.
Qed.

