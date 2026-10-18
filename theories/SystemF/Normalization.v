(** Normalization of Church-style System F: every closed well-typed term
    reduces to a value under call-by-value.

    Source: Written here, following Girard's proof by reducibility
    candidates (thèse d'État, 1972; Girard, Lafont and Taylor, Proofs
    and Types, 1989, chapter 14), in the call-by-value form of
    `SystemF/LogicalRelation.v`. The fundamental lemma substitutes for
    both sorts of variable: the type substitution only rewrites the
    annotations, which reduction ignores, so it is independent of the
    candidates.

    System: SystemF. Layer: semantic metatheory.
    Dependencies: SystemF.Syntax, SystemF.TypeSigma, SystemF.TermSigma,
    SystemF.Typing, SystemF.Substitution, SystemF.LogicalRelation,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.SystemF Require Import
  Syntax TypeSigma TermSigma Typing Substitution LogicalRelation.
Import ListNotations.

(** * Reduction sequences *)

Lemma steps_trans t u v : steps t u -> steps u v -> steps t v.
Proof.
  intros H1 H2. apply clos_rt_rt1n.
  eapply rt_trans; apply clos_rt1n_rt; eassumption.
Qed.

(** Reduction under the evaluation context [F]. *)
Lemma steps_cong (F : tm -> tm) :
  (forall t t', step t t' -> step (F t) (F t')) ->
  forall t t', steps t t' -> steps (F t) (F t').
Proof.
  intros HF. induction 1; [constructor | econstructor 2; eauto].
Qed.

Ltac cong F := apply (steps_cong F); [intros ? ? ?; eauto using step, value |].

(** * Closed substitutions *)

Lemma subst_closed t gamma :
  (forall x, closed (gamma x)) -> closed (subst gamma t).
Proof.
  intros Hc tau. rewrite (subst_subst _ _ _ gamma); [reflexivity |].
  intros x. apply Hc.
Qed.

Lemma subst1_up u gamma t :
  (forall x, closed (gamma x)) ->
  subst1 u (subst (up gamma) t) = subst (scons u gamma) t.
Proof.
  intros Hc. unfold subst1. apply subst_subst.
  intros [|n]; simpl; [reflexivity |].
  rewrite (subst_ren _ _ _ var) by reflexivity. apply Hc.
Qed.

Lemma subst1_up_tm B gamma t :
  subst1_tm_ty B (subst (up_tm gamma) t) = subst gamma (subst1_tm_ty B t).
Proof.
  unfold subst1_tm_ty. rewrite subst_tm_ty_subst. apply subst_ext.
  intros x. apply subst1_shift_tm_ty.
Qed.

(** * The fundamental lemma *)

(** [gamma] sends each term variable of [G] to a related value. The
    fundamental lemma also asks that every term of [gamma] be closed,
    including those for variables outside [G]. *)
Definition R_subst (G : ctx) (rho : nat -> cand) (gamma : nat -> tm) :=
  forall x B, nth_error G x = Some B -> V B rho (gamma x).

Lemma fundamental G t A : has_type G t A ->
  forall s rho gamma, R_subst G rho gamma ->
  (forall x, closed (gamma x)) ->
  E A rho (subst gamma (subst_tm_ty s t)).
Proof.
  induction 1 as [G x A Hx | G A B t Ht IH | G A B t u Ht IHt Hu IHu
                 | G A t Ht IH | G A B t Ht IH];
    intros s rho gamma Hs Hc.
  - (* T_var *)
    exists (gamma x). split; [constructor | apply Hs, Hx].
  - (* T_lam *)
    eexists; split; [constructor |].
    split; [constructor |].
    split; [apply (subst_closed (subst_tm_ty s (lam A t))), Hc |].
    eexists _, _; split; [reflexivity |].
    intros u Hu. rewrite subst1_up by exact Hc.
    apply IH.
    + intros [|x] C Hx; simpl in *; [injection Hx as <-; exact Hu | auto].
    + intros [|x]; simpl; [eapply V_closed, Hu | apply Hc].
  - (* T_app *)
    destruct (IHt s rho gamma Hs Hc) as [f [Hf [_ [_ [C [b [-> Hb]]]]]]].
    destruct (IHu s rho gamma Hs Hc) as [v [Hv HVv]].
    destruct (Hb v HVv) as [w [Hw HVw]].
    exists w. split; [| exact HVw]. simpl.
    eapply steps_trans;
      [cong (fun x => app x (subst gamma (subst_tm_ty s u))); exact Hf |].
    eapply steps_trans; [cong (app (lam C b)); exact Hv |].
    econstructor 2; [apply S_beta; eapply V_value, HVv | exact Hw].
  - (* T_tlam *)
    eexists; split; [constructor |].
    split; [constructor |].
    split; [apply (subst_closed (subst_tm_ty s (tlam t))), Hc |].
    eexists; split; [reflexivity |].
    intros B R. rewrite subst1_up_tm, subst1_up_tm_ty.
    apply IH; [| exact Hc].
    intros x C Hx. unfold shift_ctx in Hx. rewrite nth_error_map in Hx.
    destruct (nth_error G x) as [C0|] eqn:E0; [| discriminate].
    injection Hx as <-. apply V_shift, Hs, E0.
  - (* T_tapp *)
    destruct (IH s rho gamma Hs Hc) as [f [Hf [_ [_ [b [-> Hb]]]]]].
    destruct (Hb (subst_ty s B) (V B rho)) as [w [Hw HVw]].
    exists w. split; [| apply V_subst1, HVw]. simpl.
    eapply steps_trans; [cong (fun x => tapp x (subst_ty s B)); exact Hf |].
    econstructor 2; [apply S_tbeta | exact Hw].
Qed.

(** * Normalization *)

Definition halts (t : tm) : Prop := exists v, steps t v /\ value v.

(** A closed well-typed term is related at its type, for every choice
    of candidates. *)
Corollary fundamental_closed t A :
  has_type [] t A -> forall rho, E A rho t.
Proof.
  intros Ht rho.
  assert (HE : E A rho (subst (fun _ => poly_id) (subst_tm_ty TVar t))).
  { apply fundamental with (G := []); [exact Ht | |].
    - intros [|x] B Hx; discriminate.
    - intros x tau. reflexivity. }
  now rewrite subst_tm_ty_id, (closed_subst _ _ Ht) in HE by reflexivity.
Qed.

Theorem normalization t A : has_type [] t A -> halts t.
Proof.
  intros Ht. destruct (fundamental_closed _ _ Ht (fun _ _ => True))
    as [v [Hv HV]].
  exists v. eauto using V_value.
Qed.
