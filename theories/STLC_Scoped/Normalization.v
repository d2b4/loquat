(** Normalization of the scope-indexed simply typed λ-calculus with
    booleans: every closed well-typed term reduces to a value under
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
    the substituted terms are related closed terms, as
    `STLC/Normalization.v` does.

    System: STLC_Scoped. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Relations.
From Loquat.LibSteps Require Import Steps.
From Loquat.STLC_Scoped Require Import
  Syntax Sigma Typing Substitution Safety Determinism.

(** * The logical relation *)

Definition halts (t : tm 0) : Prop := exists v, steps t v /\ value v.

(** [R A t]: [t] is a closed term of type [A] that halts and, at
    function type, sends related arguments to related results. Terms of
    [tm 0] are closed by their type, but typing is still a conjunct. *)
Fixpoint R (A : ty) (t : tm 0) : Prop :=
  has_type empty t A /\ halts t /\
  match A with
  | TBool => True
  | TArr A1 A2 => forall u, R A1 u -> R A2 (app t u)
  end.

Lemma R_typed A t : R A t -> has_type empty t A.
Proof. destruct A; simpl; tauto. Qed.

Lemma R_halts A t : R A t -> halts t.
Proof. destruct A; simpl; tauto. Qed.

(** * Closure of the relation under reduction *)

Lemma R_step_forward A : forall t t', step t t' -> R A t -> R A t'.
Proof.
  induction A as [|A1 _ A2 IH]; intros t t' Hs [Ht [Hh Hr]];
    (split; [eapply preservation; eauto |
             split; [eapply halts_step; eauto |]]).
  - exact I.
  - intros u Hu. apply (IH (app t u)); [now constructor | exact (Hr u Hu)].
Qed.

Lemma R_step_backward A : forall t t',
  has_type empty t A -> step t t' -> R A t' -> R A t.
Proof.
  induction A as [|A1 _ A2 IH]; intros t t' Ht Hs [Ht' [Hh Hr]];
    (split; [exact Ht | split; [eapply halts_step_back; eauto |]]).
  - exact I.
  - intros u Hu. apply (IH (app t u) (app t' u)).
    + econstructor; eauto using R_typed.
    + now constructor.
    + exact (Hr u Hu).
Qed.

Lemma R_steps_forward A t t' : steps t t' -> R A t -> R A t'.
Proof. induction 1; eauto using R_step_forward. Qed.

Lemma R_steps_backward A t t' :
  steps t t' -> has_type empty t A -> R A t' -> R A t.
Proof.
  induction 1; intros Ht HR; auto.
  eapply R_step_backward; eauto using preservation.
Qed.

(** * The fundamental lemma *)

(** A closing substitution related at every type of the context. Its
    terms are closed by their type, so unlike `STLC/Normalization.v`
    it needs no closedness condition. *)
Definition R_subst {n} (G : ctx n) (sigma : fin n -> tm 0) : Prop :=
  forall x, R (G x) (sigma x).

Lemma R_subst_ok {n} (G : ctx n) sigma :
  R_subst G sigma -> subst_ok G empty sigma.
Proof. intros H x. eapply R_typed, H. Qed.

Lemma R_subst_cons {n} (G : ctx n) sigma v A :
  R_subst G sigma -> R A v -> R_subst (scons A G) (scons v sigma).
Proof. intros HR Hv [x |]; simpl; auto. Qed.

Lemma fundamental {n} (G : ctx n) t A : has_type G t A ->
  forall sigma, R_subst G sigma -> R A (subst sigma t).
Proof.
  induction 1 as [n G x A Hx | n G A B t Ht IH | n G A B t u Ht IHt Hu IHu
                 | n G | n G | n G c t e A Hc IHc Ht IHt He IHe];
    intros sigma Hs; simpl.
  - subst A. apply Hs.
  - assert (Hlam : has_type empty (lam A (subst (up sigma) t)) (TArr A B)).
    { apply (typing_subst G (lam A t)); [now constructor | apply R_subst_ok, Hs]. }
    split; [exact Hlam |].
    split; [exists (lam A (subst (up sigma) t)); split; constructor |].
    intros u Hu. destruct (R_halts _ _ Hu) as [v [Huv Hv]].
    assert (HRv : R A v) by eauto using R_steps_forward.
    eapply R_steps_backward.
    + eapply steps_trans; [apply steps_app2; [constructor | exact Huv] |].
      econstructor 2; [apply S_beta; exact Hv | constructor].
    + econstructor; eauto using R_typed.
    + rewrite subst1_up. apply IH, R_subst_cons; assumption.
  - destruct (IHt sigma Hs) as [_ [_ Happ]]. apply Happ, IHu, Hs.
  - split; [constructor | split; [exists tru; split; constructor | exact I]].
  - split; [constructor | split; [exists fls; split; constructor | exact I]].
  - destruct (IHc sigma Hs) as [Hct [[v [Hcv Hv]] _]].
    assert (Hvt : has_type empty v TBool) by eauto using steps_preservation.
    assert (Hite : has_type empty (ite (subst sigma c) (subst sigma t)
                                       (subst sigma e)) A).
    { apply (typing_subst G (ite c t e)); [now constructor | apply R_subst_ok, Hs]. }
    destruct (canonical_bool _ _ Hvt Hv) as [-> | ->].
    + eapply R_steps_backward; [| exact Hite | apply IHt, Hs].
      eapply steps_trans; [apply steps_ite, Hcv |].
      econstructor 2; [constructor | constructor].
    + eapply R_steps_backward; [| exact Hite | apply IHe, Hs].
      eapply steps_trans; [apply steps_ite, Hcv |].
      econstructor 2; [constructor | constructor].
Qed.

(** * Normalization *)

(** The identity substitution on [fin 0] is vacuously related, so no
    dummy closing substitution is needed. *)
Theorem normalization t A : has_type empty t A -> halts t.
Proof.
  intros Ht.
  assert (Hs : R_subst empty var) by (intros []).
  pose proof (fundamental _ _ _ Ht _ Hs) as HR.
  rewrite subst_id in HR. exact (R_halts _ _ HR).
Qed.
