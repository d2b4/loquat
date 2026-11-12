(** Normalization of System T with products and sums: every closed
    well-typed term reduces to a value under call-by-value.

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
    `STLC/Normalization.v`. The clauses for products, sums and the
    recursor are written here, where Norm leaves products as its
    exercise N_products and has no sums: at product and sum type the
    relation names the value a term reduces to, and the recursor case is
    an induction on the numeral.

    System: SystemT. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.LibSteps Require Import Steps.
From Loquat.SystemT Require Import
  Syntax Sigma Typing Substitution Safety Determinism.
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

(** * The fundamental lemma *)

(** A substitution whose terms are all closed, and related at every type
    of the context. *)
Definition R_subst (G : ctx) (sigma : nat -> tm) : Prop :=
  (forall x A, nth_error G x = Some A -> R A (sigma x)) /\
  (forall x tau, subst tau (sigma x) = sigma x).

Lemma R_subst_typed G t A sigma :
  has_type G t A -> R_subst G sigma -> has_type [] (subst sigma t) A.
Proof.
  intros Ht [HR _]. eapply typing_subst; [exact Ht |].
  intros x B Hx. eapply R_typed; eauto.
Qed.

Lemma R_subst_cons G sigma v A :
  R_subst G sigma -> R A v -> R_subst (A :: G) (scons v sigma).
Proof.
  intros [HR Hc] Hv. split.
  - intros [|x] B Hx; simpl in *; [injection Hx as <-; exact Hv | auto].
  - intros [|x] tau; simpl; [eapply closed_subst, R_typed, Hv | apply Hc].
Qed.

(** Reduction under the evaluation context [F]. *)
Ltac cong F := apply (steps_cong F); [intros ? ? ?; eauto using step, value |].

(** The type of [subst sigma t], from the typing rule that ends the
    derivation of [t]. *)
Ltac typed G t := apply (R_subst_typed G t); [econstructor; eassumption |].

Lemma fundamental G t A : has_type G t A ->
  forall sigma, R_subst G sigma -> R A (subst sigma t).
Proof.
  induction 1 as [G x A Hx | G A B t Ht IH | G A B t u Ht IHt Hu IHu
                 | G A B t u Ht IHt Hu IHu | G A B t Ht IH | G A B t Ht IH
                 | G A B t Ht IH | G A B t Ht IH
                 | G A B C t u1 u2 Ht IHt Hu1 IHu1 Hu2 IHu2
                 | G | G t Ht IH | G A z s n Hz IHz Hs IHs Hn IHn];
    intros sigma Hsig; simpl.
  - (* T_var *)
    now apply (proj1 Hsig).
  - (* T_lam *)
    split; [typed G (lam A t); exact Hsig |].
    split; [eexists; split; constructor |].
    intros u Hu. destruct (R_value _ _ Hu) as [v [Huv [Hv HRv]]].
    eapply R_steps_backward.
    + eapply steps_trans;
        [cong (app (lam A (subst (up sigma) t))); exact Huv |].
      apply (steps_step _ _ _ (S_beta _ _ _ Hv)). constructor.
    + econstructor; [typed G (lam A t); exact Hsig | eapply R_typed, Hu].
    + rewrite subst1_up by apply (proj2 Hsig).
      apply IH, R_subst_cons; assumption.
  - (* T_app *)
    destruct (IHt sigma Hsig) as [_ [_ Happ]]. apply Happ, IHu, Hsig.
  - (* T_tup *)
    destruct (R_value _ _ (IHt sigma Hsig)) as [v1 [H1 [Hv1 HR1]]].
    destruct (R_value _ _ (IHu sigma Hsig)) as [v2 [H2 [Hv2 HR2]]].
    split; [typed G (tup t u); exact Hsig |].
    exists v1, v2. repeat split; try assumption.
    eapply steps_trans;
      [cong (fun x => tup x (subst sigma u)); exact H1 |].
    cong (tup v1). exact H2.
  - (* T_prj1 *)
    destruct (IH sigma Hsig) as [_ [v1 [v2 [Hv [H1 [H2 [HR1 _]]]]]]].
    eapply R_steps_backward; [| typed G (prj1 t); exact Hsig | exact HR1].
    eapply steps_trans; [cong prj1; exact Hv |].
    apply (steps_step _ _ _ (S_prj1_tup _ _ H1 H2)). constructor.
  - (* T_prj2 *)
    destruct (IH sigma Hsig) as [_ [v1 [v2 [Hv [H1 [H2 [_ HR2]]]]]]].
    eapply R_steps_backward; [| typed G (prj2 t); exact Hsig | exact HR2].
    eapply steps_trans; [cong prj2; exact Hv |].
    apply (steps_step _ _ _ (S_prj2_tup _ _ H1 H2)). constructor.
  - (* T_inj1 *)
    destruct (R_value _ _ (IH sigma Hsig)) as [v [Hv [Hval HR]]].
    split; [typed G (inj1 B t); exact Hsig |].
    left. exists v. split; [cong (inj1 B); exact Hv | auto].
  - (* T_inj2 *)
    destruct (R_value _ _ (IH sigma Hsig)) as [v [Hv [Hval HR]]].
    split; [typed G (inj2 A t); exact Hsig |].
    right. exists v. split; [cong (inj2 A); exact Hv | auto].
  - (* T_cse *)
    assert (Hty : has_type [] (subst sigma (cse t u1 u2)) C)
      by (typed G (cse t u1 u2); exact Hsig).
    simpl in Hty.
    destruct (IHt sigma Hsig)
      as [_ [[v [Hv [Hval HR]]] | [v [Hv [Hval HR]]]]];
      (eapply R_steps_backward; [| exact Hty |]).
    + eapply steps_trans;
        [cong (fun x => cse x (subst (up sigma) u1) (subst (up sigma) u2));
         exact Hv |].
      apply (steps_step _ _ _ (S_cse_inj1 _ _ _ _ Hval)). constructor.
    + rewrite subst1_up by apply (proj2 Hsig).
      apply IHu1, R_subst_cons; assumption.
    + eapply steps_trans;
        [cong (fun x => cse x (subst (up sigma) u1) (subst (up sigma) u2));
         exact Hv |].
      apply (steps_step _ _ _ (S_cse_inj2 _ _ _ _ Hval)). constructor.
    + rewrite subst1_up by apply (proj2 Hsig).
      apply IHu2, R_subst_cons; assumption.
  - (* T_zro *)
    split; [constructor | exists zro; split; constructor].
  - (* T_suc *)
    destruct (R_value _ _ (IH sigma Hsig)) as [v [Hv [Hval _]]].
    split; [typed G (suc t); exact Hsig |].
    exists (suc v). split; [cong suc; exact Hv | now constructor].
  - (* T_nrec *)
    destruct (R_value _ _ (IHn sigma Hsig)) as [v [Hv [Hval HRv]]].
    eapply R_steps_backward;
      [cong (nrec (subst sigma z) (subst sigma s)); exact Hv
      | typed G (nrec z s n); exact Hsig |].
    apply R_nrec; auto using R_typed.
Qed.

(** * Normalization *)

Theorem normalization t A : has_type [] t A -> halts t.
Proof.
  intros Ht.
  assert (Hs : R_subst [] (fun _ => zro)).
  { split; [intros [|x] B Hx; discriminate | reflexivity]. }
  pose proof (fundamental _ _ _ Ht _ Hs) as HR.
  rewrite (closed_subst _ _ Ht) in HR. exact (R_halts _ _ HR).
Qed.
