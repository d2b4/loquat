(** Normalization of the λ-calculus with a cost monad: every closed
    well-typed term reduces to a value, and executing a closed
    computation of type [TM n A] returns a value after counting at most
    [n] steps.

    Source: Written here, by Tait's method (Intensional Interpretations
    of Functionals of Finite Type I, JSL 32(2), 1967, cited from memory,
    without locator), in the arrangement of Software Foundations volume
    2 (Pierce et al.), version 7.1 of 2026-08-24, chapter Norm, as in
    `Fuzz/Normalization.v`. At computation type the relation asks that
    execution return a related value. That direct definition suffices
    for this weak, call-by-value normalization; for strong normalization
    Lindley and Stark (Reducibility and TT-lifting for Computation
    Types, TLCA 2005, author's version, §1 and §3.2) define reducibility
    at computation types by TT-lifting instead.

    System: Cost. Layer: semantic metatheory.
    Dependencies: Cost.Syntax, Cost.Sigma, Cost.Typing,
    Cost.Substitution, Cost.Safety, Cost.Determinism, Cost.Bound,
    LibSteps.Steps, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations Arith.
From Loquat.LibSteps Require Import Steps.
From Loquat.Cost Require Import
  Syntax Sigma Typing Substitution Safety Determinism Bound.
Import ListNotations.

Implicit Types (t u v w : tm) (sigma : nat -> tm).

Definition halts t : Prop := exists v, steps t v /\ value v.

(** * The logical relation *)

(** [Red A t]: [t] is a closed term of type [A] that reduces to a
    value; at function type it sends related arguments to related
    results, and at computation type its execution returns a related
    value. *)
Fixpoint Red (A : ty) t : Prop :=
  has_type [] t A /\ halts t /\
  match A with
  | TBool => True
  | TArr A1 A2 => forall u, Red A1 u -> Red A2 (app t u)
  | TM _ B => exists k v, execs k t (ret v) /\ value v /\ Red B v
  end.

Lemma Red_typed A t : Red A t -> has_type [] t A.
Proof. destruct A; simpl; tauto. Qed.

Lemma Red_halts A t : Red A t -> halts t.
Proof. destruct A; simpl; tauto. Qed.

(** * Closure of the relation *)

Lemma Red_step_forward A : forall t t', step t t' -> Red A t -> Red A t'.
Proof.
  induction A as [| A1 _ A2 IH | n B _];
    intros t t' Hs (Ht & [v [Hv Hval]] & Hr);
    (split; [eapply preservation; eauto |]);
    (split; [exists v; eauto using steps_step_value |]).
  - exact I.
  - intros u Hu. apply (IH (app t u)); [now constructor | exact (Hr u Hu)].
  - destruct Hr as (k & w & He & Hw & HR). exists k, w.
    eauto using execs_step_ret.
Qed.

Lemma Red_step_backward A : forall t t',
  has_type [] t A -> step t t' -> Red A t' -> Red A t.
Proof.
  induction A as [| A1 _ A2 IH | n B _];
    intros t t' Ht Hs (Ht' & [v [Hv Hval]] & Hr);
    (split; [exact Ht |]); (split; [exists v; eauto using steps_step |]).
  - exact I.
  - intros u Hu. apply (IH (app t u) (app t' u)).
    + econstructor; eauto using Red_typed.
    + now constructor.
    + exact (Hr u Hu).
  - destruct Hr as (k & w & He & Hw & HR). exists k, w.
    split; [eapply (execs_step 0 k); [apply E_pure, Hs | exact He] |].
    auto.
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

(** The bound of a computation plays no part in the relation. *)
Lemma Red_sub m n B t : Red (TM m B) t -> m <= n -> Red (TM n B) t.
Proof.
  intros (Ht & Hh & Hr) Hle. split; [eapply T_sub; eauto | auto].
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
Ltac halts_value := eexists; split; [constructor | constructor].

Lemma fundamental G t A : has_type G t A ->
  forall sigma, Red_subst G sigma -> Red A (subst sigma t).
Proof.
  induction 1 as [G x A Hx | G A B t Ht IH | G A B t u Ht IHt Hu IHu
                 | G | G | G A c t e Hc IHc Ht IHt He IHe
                 | G A t Ht IH | G m n A B t u Ht IHt Hu IHu
                 | G n A t Ht IH | G m n A t Ht IH Hle];
    intros sigma Hsig; simpl.
  - now apply (proj1 Hsig).
  - split; [typed G (lam A t); exact Hsig |]. split; [halts_value |].
    intros u Hu. destruct (Red_value _ _ Hu) as [v [Huv [Hv HRv]]].
    eapply Red_steps_backward.
    + eapply steps_trans;
        [cong (app (lam A (subst (up sigma) t))); exact Huv |].
      apply (steps_step _ _ _ (S_beta _ _ _ Hv)). constructor.
    + econstructor; [typed G (lam A t); exact Hsig | eapply Red_typed, Hu].
    + rewrite subst1_up by apply (proj2 Hsig).
      apply IH, Red_subst_cons; assumption.
  - destruct (IHt sigma Hsig) as (_ & _ & Happ). apply Happ, IHu, Hsig.
  - split; [constructor | split; [halts_value | exact I]].
  - split; [constructor | split; [halts_value | exact I]].
  - destruct (Red_value _ _ (IHc sigma Hsig)) as [v [Hv [Hval HRv]]].
    destruct (canonical_bool v (Red_typed _ _ HRv) Hval) as [-> | ->];
      (eapply Red_steps_backward; [| typed G (ite c t e); exact Hsig |]).
    + eapply steps_trans;
        [cong (fun x => ite x (subst sigma t) (subst sigma e)); exact Hv |].
      apply (steps_step _ _ _ (S_ite_tru _ _)). constructor.
    + now apply IHt.
    + eapply steps_trans;
        [cong (fun x => ite x (subst sigma t) (subst sigma e)); exact Hv |].
      apply (steps_step _ _ _ (S_ite_fls _ _)). constructor.
    + now apply IHe.
  - destruct (Red_value _ _ (IH sigma Hsig)) as [v [Hv [Hval HRv]]].
    split; [typed G (ret t); exact Hsig |].
    split; [exists (ret v); split; [cong ret; exact Hv | now constructor] |].
    exists 0, v. split; [apply steps_execs; cong ret; exact Hv | auto].
  - split; [typed G (bind A t u); exact Hsig | split; [halts_value |]].
    destruct (IHt sigma Hsig) as (_ & _ & k & v & He & Hv & HRv).
    destruct (IHu _ (Red_subst_cons _ _ _ _ Hsig HRv))
      as (_ & _ & k' & w & He' & Hw & HRw).
    exists (k + (0 + k')), w. split; [| auto].
    eapply execs_trans; [apply execs_bind, He |].
    eapply execs_step; [apply E_bind_ret, Hv |].
    rewrite subst1_up by apply (proj2 Hsig). exact He'.
  - split; [typed G (tick t); exact Hsig | split; [halts_value |]].
    destruct (IH sigma Hsig) as (_ & _ & k & v & He & Hv & HRv).
    exists (1 + k), v. split; [| auto].
    eapply execs_step; [apply E_tick | exact He].
  - eapply Red_sub; [apply IH, Hsig | exact Hle].
Qed.

(** * Normalization *)

Lemma Red_subst_nil : Red_subst [] (fun _ => tru).
Proof. split; [intros [|x] B Hx; discriminate | reflexivity]. Qed.

Theorem normalization t A : has_type [] t A -> halts t.
Proof.
  intros Ht. pose proof (fundamental _ _ _ Ht _ Red_subst_nil) as HR.
  rewrite (closed_subst _ _ Ht) in HR. exact (Red_halts _ _ HR).
Qed.

(** Executing a closed computation returns a value within its bound. *)
Theorem exec_normalization t n A : has_type [] t (TM n A) ->
  exists k v, execs k t (ret v) /\ value v /\ k <= n.
Proof.
  intros Ht. pose proof (fundamental _ _ _ Ht _ Red_subst_nil) as HR.
  rewrite (closed_subst _ _ Ht) in HR.
  destruct HR as (_ & _ & k & v & He & Hv & _). exists k, v.
  repeat split; [exact He | exact Hv |].
  exact (cost_bound_ret _ _ _ _ _ _ Ht He).
Qed.
