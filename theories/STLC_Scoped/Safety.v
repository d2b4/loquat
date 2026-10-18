(** Type safety of the scope-indexed simply typed λ-calculus with
    booleans: preservation, progress, and their combination over
    reduction sequences.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, theorems 9.3.5 and 9.3.9 (progress and
    preservation), in the syntactic style of Wright and Felleisen (A
    Syntactic Approach to Type Soundness, Information and Computation
    115(1), 1994), as `STLC/Safety.v` does.

    System: STLC_Scoped. Layer: syntactic metatheory.
    Dependencies: STLC_Scoped.Syntax, STLC_Scoped.Typing,
    STLC_Scoped.Substitution.

    License: MIT. *)

From Loquat.STLC_Scoped Require Import Syntax Typing Substitution.

(** * Preservation *)

Theorem preservation (G : ctx 0) t t' A :
  has_type G t A -> step t t' -> has_type G t' A.
Proof.
  intros Ht Hs. revert A Ht.
  induction Hs; intros T Ht; inversion Ht; subst.
  - (* S_beta *)
    match goal with H : has_type _ (lam _ _) _ |- _ => inversion H; subst end.
    eapply typing_subst1; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - assumption.
  - assumption.
  - econstructor; eauto.
Qed.

(** * Progress *)

Lemma canonical_bool (G : ctx 0) t :
  has_type G t TBool -> value t -> t = tru \/ t = fls.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; auto. Qed.

Lemma canonical_arr (G : ctx 0) t A B :
  has_type G t (TArr A B) -> value t -> exists t0, t = lam A t0.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

Lemma app_inv {n} (G : ctx n) t u B : has_type G (app t u) B ->
  exists A, has_type G t (TArr A B) /\ has_type G u A.
Proof. intros H; inversion H; subst; eauto. Qed.

Lemma ite_inv {n} (G : ctx n) c t e A : has_type G (ite c t e) A ->
  has_type G c TBool /\ has_type G t A /\ has_type G e A.
Proof. intros H; inversion H; subst; auto. Qed.

(** The induction is on the closed term. In the scope-indexed syntax
    the subterms of an application or a conditional are closed too, and
    a closed variable is an element of the empty type. *)
Theorem progress t A :
  has_type empty t A -> value t \/ exists t', step t t'.
Proof.
  revert t A. fix IH 1. intros t T Ht.
  destruct t as [x | B b | t u | | | c t e].
  - destruct x.
  - left; constructor.
  - right. destruct (app_inv _ _ _ _ Ht) as (A & Ht1 & Ht2).
    destruct (IH t _ Ht1) as [Hv1 | [t' Hs1]].
    + destruct (IH u _ Ht2) as [Hv2 | [u' Hs2]].
      * destruct (canonical_arr _ _ _ _ Ht1 Hv1) as [t0 ->].
        eexists; apply S_beta; assumption.
      * eexists; apply S_app2; eassumption.
    + eexists; apply S_app1; eassumption.
  - left; constructor.
  - left; constructor.
  - right. destruct (ite_inv _ _ _ _ _ Ht) as (Hc & _ & _).
    destruct (IH c _ Hc) as [Hv | [c' Hs]].
    + destruct (canonical_bool _ _ Hc Hv) as [-> | ->];
        eexists; constructor.
    + eexists; apply S_ite; eassumption.
Qed.

(** * Type safety *)

(** A closed well-typed term never reaches a stuck state: every term it
    reduces to is a value or can step again. *)
Theorem type_safety t t' A :
  has_type empty t A -> steps t t' -> value t' \/ exists t'', step t' t''.
Proof.
  intros Ht Hs. induction Hs.
  - eapply progress; eauto.
  - apply IHHs. eapply preservation; eauto.
Qed.
