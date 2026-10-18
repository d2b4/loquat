(** Type safety of Church-style System F: preservation, progress, and
    their combination over reduction sequences.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, section 23.5 (preservation and progress for
    System F), in the syntactic style of Wright and
    Felleisen (A Syntactic Approach to Type Soundness, Information and
    Computation 115(1), 1994).

    System: SystemF. Layer: syntactic metatheory.
    Dependencies: SystemF.Syntax, SystemF.Typing, SystemF.Substitution,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.SystemF Require Import Syntax Typing Substitution.
Import ListNotations.

(** * Preservation *)

Theorem preservation G t t' A :
  has_type G t A -> step t t' -> has_type G t' A.
Proof.
  intros Ht Hs. revert A Ht.
  induction Hs; intros T Ht; inversion Ht; subst;
    try (econstructor; eauto; fail).
  - (* S_beta *)
    match goal with H : has_type _ (lam _ _) _ |- _ => inversion H; subst end.
    eapply typing_subst1; eauto.
  - (* S_tbeta *)
    match goal with H : has_type _ (tlam _) _ |- _ => inversion H; subst end.
    now apply typing_subst1_ty.
Qed.

(** * Canonical forms *)

Lemma canonical_arr t A B :
  has_type [] t (TArr A B) -> value t -> exists t0, t = lam A t0.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

Lemma canonical_all t A :
  has_type [] t (TAll A) -> value t -> exists t0, t = tlam t0.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

(** * Progress *)

Theorem progress t A :
  has_type [] t A -> value t \/ exists t', step t t'.
Proof.
  remember (@nil ty) as G eqn:HG.
  induction 1 as [G x A Hx | G A B t Ht IH | G A B t u Ht IHt Hu IHu
                 | G A t Ht IH | G A B t Ht IH]; subst.
  - destruct x; discriminate.
  - left; constructor.
  - right. destruct (IHt eq_refl) as [Hv1 | [t' Hs1]].
    + destruct (IHu eq_refl) as [Hv2 | [u' Hs2]].
      * destruct (canonical_arr _ _ _ Ht Hv1) as [t0 ->].
        eexists; apply S_beta; assumption.
      * eexists; apply S_app2; eassumption.
    + eexists; apply S_app1; eassumption.
  - left; constructor.
  - right. destruct (IH eq_refl) as [Hv | [t' Hs]].
    + destruct (canonical_all _ _ Ht Hv) as [t0 ->].
      eexists; apply S_tbeta.
    + eexists; apply S_tapp; eassumption.
Qed.

(** * Type safety *)

(** A closed well-typed term never reaches a stuck state: every term it
    reduces to is a value or can step again. *)
Theorem type_safety t t' A :
  has_type [] t A -> steps t t' -> value t' \/ exists t'', step t' t''.
Proof.
  intros Ht Hs. induction Hs.
  - eapply progress; eauto.
  - apply IHHs. eapply preservation; eauto.
Qed.
