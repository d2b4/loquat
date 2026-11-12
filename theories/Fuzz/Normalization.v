(** Normalization of Fuzz: every closed well-typed term reduces to a
    value under call-by-value.

    Source: Written here, by Tait's method (Intensional Interpretations
    of Functionals of Finite Type I, JSL 32(2), 1967, cited from memory,
    without locator), in the arrangement of chapter Norm of Software
    Foundations volume 2, Programming Language Foundations (Pierce et
    al.), version 7.1 of 2026-08-24: the relation of its §The N
    relation, named [Red] here, its invariance under reduction in both
    directions (§Membership in N_T Is Invariant Under Reduction), and
    its lemma typable_N and Theorem normalization (§Completed Proof
    using N). The fundamental lemma substitutes in parallel for de
    Bruijn indices, where Norm closes named variables by a
    multi-substitution and an instantiation whose terms are values; here
    the substituted terms are related closed terms, as in
    `Graded/Normalization.v`. The clauses at tensor and bang types,
    which name the values, are written here. Sensitivities do not affect
    reduction, so they play no part in the relation.

    System: Fuzz. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import QArith List Relations.
From Loquat.LibSteps Require Import Steps.
From Loquat.Fuzz Require Import
  Grade Syntax Sigma Typing Substitution Safety Determinism.
Import ListNotations.

Implicit Types (t u v w : tm) (sigma : nat -> tm).

Definition halts t : Prop := exists v, steps t v /\ value v.

(** * The logical relation *)

(** [Red A t]: [t] is a closed term of type [A] that reduces to a
    value; at function type it sends related arguments to related
    results, and at tensor and box type the components are related. *)
Fixpoint Red (A : ty) t : Prop :=
  has_type [] t A /\
  match A with
  | TNum => halts t
  | TArr A1 A2 => halts t /\ forall u, Red A1 u -> Red A2 (app t u)
  | TTensor A1 A2 => exists v w, steps t (pair v w) /\ value v /\
      value w /\ Red A1 v /\ Red A2 w
  | TBang s A1 => exists v, steps t (box s v) /\ value v /\ Red A1 v
  end.

Lemma Red_typed A t : Red A t -> has_type [] t A.
Proof. destruct A; simpl; tauto. Qed.

Lemma Red_halts A t : Red A t -> halts t.
Proof.
  destruct A as [| A1 A2 | A1 A2 | s A1]; simpl; [tauto | tauto | |].
  - intros [_ [v [w [Hs [Hv [Hw _]]]]]]. exists (pair v w).
    split; [exact Hs | now constructor].
  - intros [_ [v [Hv [Hval _]]]]. exists (box s v).
    split; [exact Hv | now constructor].
Qed.

(** * Closure of the relation under reduction *)

Lemma Red_step_forward A : forall t t', step t t' -> Red A t -> Red A t'.
Proof.
  induction A as [| A1 _ A2 IH | A1 _ A2 _ | s A1 _];
    intros t t' Hs [Ht Hr]; (split; [eapply preservation; eauto |]).
  - destruct Hr as [v [Hv Hval]]. exists v. eauto using steps_step_value.
  - destruct Hr as [[v [Hv Hval]] Hr].
    split; [exists v; eauto using steps_step_value |].
    intros u Hu. apply (IH (app t u)); [now constructor | exact (Hr u Hu)].
  - destruct Hr as [v [w [Hvw [Hv [Hw HR]]]]]. exists v, w.
    eauto 6 using steps_step_value, value.
  - destruct Hr as [v [Hv [Hval HR]]]. exists v.
    eauto using steps_step_value, value.
Qed.

Lemma Red_step_backward A : forall t t',
  has_type [] t A -> step t t' -> Red A t' -> Red A t.
Proof.
  induction A as [| A1 _ A2 IH | A1 _ A2 _ | s A1 _];
    intros t t' Ht Hs [Ht' Hr]; (split; [exact Ht |]).
  - destruct Hr as [v [Hv Hval]]. exists v. eauto using steps_step.
  - destruct Hr as [[v [Hv Hval]] Hr].
    split; [exists v; eauto using steps_step |].
    intros u Hu. apply (IH (app t u) (app t' u)).
    + econstructor; eauto using Red_typed.
    + now constructor.
    + exact (Hr u Hu).
  - destruct Hr as [v [w [Hvw HR]]]. eauto using steps_step.
  - destruct Hr as [v [Hv HR]]. eauto using steps_step.
Qed.

Lemma Red_steps_forward A t t' : steps t t' -> Red A t -> Red A t'.
Proof. induction 1; eauto using Red_step_forward. Qed.

Lemma Red_steps_backward A t t' :
  steps t t' -> has_type [] t A -> Red A t' -> Red A t.
Proof.
  induction 1; intros Ht HR; auto.
  eapply Red_step_backward; eauto using preservation.
Qed.

Lemma Red_value A t : Red A t -> exists v, steps t v /\ value v /\ Red A v.
Proof.
  intros HR. destruct (Red_halts _ _ HR) as [v [Hv Hval]].
  eauto using Red_steps_forward.
Qed.

(** A related number reduces to a constant. *)
Lemma Red_num t : Red TNum t -> exists q, steps t (const q).
Proof.
  intros HR. destruct (Red_value _ _ HR) as [v [Hv [Hval HRv]]].
  destruct (canonical_num v) as [q ->]; [eapply Red_typed, HRv | exact Hval |].
  eauto.
Qed.

(** * The fundamental lemma *)

Definition Red_subst (G : ctx) sigma : Prop :=
  (forall x A, nth_error G x = Some A -> Red A (sigma x)) /\
  (forall x tau, subst tau (sigma x) = sigma x).

Lemma Red_subst_typed G t A sigma :
  has_type G t A -> Red_subst G sigma -> has_type [] (subst sigma t) A.
Proof.
  intros Ht [HR _]. eapply typing_subst; [exact Ht |].
  intros x B Hx. eapply Red_typed; eauto.
Qed.

Lemma Red_subst_cons G sigma v A :
  Red_subst G sigma -> Red A v -> Red_subst (A :: G) (scons v sigma).
Proof.
  intros [HR Hc] Hv. split.
  - intros [|x] B Hx; simpl in *; [injection Hx as <-; exact Hv | auto].
  - intros [|x] tau; simpl; [eapply closed_subst, Red_typed, Hv | apply Hc].
Qed.

Ltac cong F :=
  apply (steps_cong F); [intros ? ? ?; eauto using step, value |].
Ltac typed G t :=
  apply (Red_subst_typed G t); [econstructor; eassumption |].

Lemma fundamental G t A : has_type G t A ->
  forall sigma, Red_subst G sigma -> Red A (subst sigma t).
Proof.
  induction 1 as [G x A Hx | G A B t Ht IH | G A B t u Ht IHt Hu IHu
                 | G A B t u Ht IHt Hu IHu | G A B C t u Ht IHt Hu IHu
                 | G s A t Ht IH | G s A C t u Ht IHt Hu IHu | G q
                 | G t u Ht IHt Hu IHu];
    intros sigma Hsig; simpl.
  - now apply (proj1 Hsig).
  - split; [typed G (lam A t); exact Hsig |].
    split; [eexists; split; constructor |].
    intros u Hu. destruct (Red_value _ _ Hu) as [v [Huv [Hv HRv]]].
    eapply Red_steps_backward.
    + eapply steps_trans;
        [cong (app (lam A (subst (up sigma) t))); exact Huv |].
      apply (steps_step _ _ _ (S_beta _ _ _ Hv)). constructor.
    + econstructor; [typed G (lam A t); exact Hsig | eapply Red_typed, Hu].
    + rewrite subst1_up by apply (proj2 Hsig).
      apply IH, Red_subst_cons; assumption.
  - destruct (IHt sigma Hsig) as [_ [_ Happ]]. apply Happ, IHu, Hsig.
  - destruct (Red_value _ _ (IHt sigma Hsig)) as [v [Hv [Hval HRv]]].
    destruct (Red_value _ _ (IHu sigma Hsig)) as [w [Hw [Hwal HRw]]].
    split; [typed G (pair t u); exact Hsig |].
    exists v, w. repeat split; try assumption.
    eapply steps_trans; [cong (fun x => pair x (subst sigma u)); exact Hv |].
    cong (pair v); exact Hw.
  - destruct (IHt sigma Hsig) as [_ [v [w [Hvw [Hv [Hw [HRv HRw]]]]]]].
    eapply Red_steps_backward; [| typed G (letpair t u); exact Hsig |].
    + eapply steps_trans;
        [cong (fun x => letpair x (subst (up (up sigma)) u)); exact Hvw |].
      apply (steps_step _ _ _ (S_letpair_pair _ _ _ Hv Hw)). constructor.
    + rewrite subst2_up by apply (proj2 Hsig).
      apply IHu, Red_subst_cons; [apply Red_subst_cons |]; assumption.
  - destruct (Red_value _ _ (IH sigma Hsig)) as [v [Hv [Hval HR]]].
    split; [typed G (box s t); exact Hsig |].
    exists v. split; [cong (box s); exact Hv | auto].
  - destruct (IHt sigma Hsig) as [_ [v [Hv [Hval HR]]]].
    eapply Red_steps_backward; [| typed G (letbox s t u); exact Hsig |].
    + eapply steps_trans;
        [cong (fun x => letbox s x (subst (up sigma) u)); exact Hv |].
      apply (steps_step _ _ _ (S_letbox_box _ _ _ _ Hval)). constructor.
    + rewrite subst1_up by apply (proj2 Hsig).
      apply IHu, Red_subst_cons; assumption.
  - split; [constructor | exists (const q); split; constructor].
  - destruct (Red_num _ (IHt sigma Hsig)) as [a Ha].
    destruct (Red_num _ (IHu sigma Hsig)) as [b Hb].
    split; [typed G (add t u); exact Hsig |].
    exists (const (a + b)%Q). split; [| constructor].
    eapply steps_trans; [cong (fun x => add x (subst sigma u)); exact Ha |].
    eapply steps_trans; [cong (add (const a)); exact Hb |].
    apply (steps_step _ _ _ (S_add_const a b)). constructor.
Qed.

(** * Normalization *)

Theorem normalization t A : has_type [] t A -> halts t.
Proof.
  intros Ht.
  assert (Hs : Red_subst [] (fun _ => const 0%Q)).
  { split; [intros [|x] B Hx; discriminate | reflexivity]. }
  pose proof (fundamental _ _ _ Ht _ Hs) as HR.
  rewrite (closed_subst _ _ Ht) in HR. exact (Red_halts _ _ HR).
Qed.
