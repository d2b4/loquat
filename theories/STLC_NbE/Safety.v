(** Type safety of the simply typed λ-calculus with booleans, in the
    variant normalized by evaluation: preservation, progress, and their
    combination over reduction sequences.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, theorems 9.3.5 and 9.3.9 (progress and
    preservation), in the syntactic style of Wright and Felleisen (A
    Syntactic Approach to Type Soundness, Information and Computation
    115(1), 1994), as `STLC/Safety.v` does.

    System: STLC_NbE. Layer: syntactic metatheory.
    Dependencies: STLC_NbE.Syntax, STLC_NbE.Typing,
    STLC_NbE.Substitution, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.STLC_NbE Require Import Syntax Typing Substitution.
Import ListNotations.

(** * Preservation *)

Theorem preservation G t t' A :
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

Lemma canonical_bool t :
  has_type [] t TBool -> value t -> t = tru \/ t = fls.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; auto. Qed.

Lemma canonical_arr t A B :
  has_type [] t (TArr A B) -> value t -> exists t0, t = lam A t0.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

Theorem progress t A :
  has_type [] t A -> value t \/ exists t', step t t'.
Proof.
  remember (@nil ty) as G eqn:HG.
  induction 1; subst.
  - destruct x; discriminate.
  - left; constructor.
  - right.
    destruct IHhas_type1 as [Hv1 | [t' Hs1]]; auto.
    + destruct IHhas_type2 as [Hv2 | [u' Hs2]]; auto.
      * destruct (canonical_arr _ _ _ H Hv1) as [t0 ->].
        eexists; apply S_beta; assumption.
      * eexists; apply S_app2; eassumption.
    + eexists; apply S_app1; eassumption.
  - left; constructor.
  - left; constructor.
  - right.
    destruct IHhas_type1 as [Hv | [c' Hs]]; auto.
    + destruct (canonical_bool _ H Hv) as [-> | ->];
        eexists; constructor.
    + eexists; apply S_ite; eassumption.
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
