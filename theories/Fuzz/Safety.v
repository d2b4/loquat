(** Type safety of Fuzz: preservation, progress, and their combination
    over reduction sequences.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, theorems 9.3.5 and 9.3.9, in the syntactic style
    of Wright and Felleisen (A Syntactic Approach to Type Soundness,
    Information and Computation 115(1), 1994), as in `Graded/Safety.v`.

    System: Fuzz. Layer: syntactic metatheory.
    Dependencies: Fuzz.Grade, Fuzz.Syntax, Fuzz.Typing,
    Fuzz.Substitution, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.Fuzz Require Import Grade Syntax Typing Substitution.
Import ListNotations.

Implicit Types (G : ctx) (t : tm).

(** * Preservation *)

Theorem preservation G t t' A :
  has_type G t A -> step t t' -> has_type G t' A.
Proof.
  intros Ht Hs. revert A Ht.
  induction Hs; intros T Ht; inversion Ht; subst;
    try (econstructor; eauto; fail).
  - match goal with H : has_type _ (lam _ _) _ |- _ => inversion H; subst end.
    eapply typing_subst1; eauto.
  - match goal with H : has_type _ (pair _ _) _ |- _ => inversion H; subst end.
    eapply typing_subst2; eauto.
  - match goal with H : has_type _ (box _ _) _ |- _ => inversion H; subst end.
    eapply typing_subst1; eauto.
Qed.

(** * Canonical forms *)

Lemma canonical_arr t A B :
  has_type [] t (TArr A B) -> value t -> exists t0, t = lam A t0.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

Lemma canonical_tensor t A B :
  has_type [] t (TTensor A B) -> value t ->
  exists v w, t = pair v w /\ value v /\ value w.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

Lemma canonical_bang t s A :
  has_type [] t (TBang s A) -> value t -> exists v, t = box s v /\ value v.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

Lemma canonical_num t :
  has_type [] t TNum -> value t -> exists q, t = const q.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

(** * Progress *)

Theorem progress t A :
  has_type [] t A -> value t \/ exists t', step t t'.
Proof.
  remember (@nil ty) as G eqn:HG.
  induction 1 as [G x A Hx | G A B t Ht IH | G A B t u Ht IHt Hu IHu
                 | G A B t u Ht IHt Hu IHu | G A B C t u Ht IHt Hu IHu
                 | G s A t Ht IH | G s A C t u Ht IHt Hu IHu | G q
                 | G t u Ht IHt Hu IHu]; subst.
  - destruct x; discriminate.
  - left; constructor.
  - right. destruct (IHt eq_refl) as [Hv1 | [t' Hs1]].
    + destruct (IHu eq_refl) as [Hv2 | [u' Hs2]].
      * destruct (canonical_arr _ _ _ Ht Hv1) as [t0 ->].
        eexists; apply S_beta; assumption.
      * eexists; apply S_app2; eassumption.
    + eexists; apply S_app1; eassumption.
  - destruct (IHt eq_refl) as [Hv1 | [t' Hs1]].
    + destruct (IHu eq_refl) as [Hv2 | [u' Hs2]].
      * left; constructor; assumption.
      * right; eexists; apply S_pair2; eassumption.
    + right; eexists; apply S_pair1; eassumption.
  - right. destruct (IHt eq_refl) as [Hv | [t' Hs]].
    + destruct (canonical_tensor _ _ _ Ht Hv) as [v [w [-> [Hv1 Hv2]]]].
      eexists; apply S_letpair_pair; assumption.
    + eexists; apply S_letpair; eassumption.
  - destruct (IH eq_refl) as [Hv | [t' Hs]].
    + left; constructor; assumption.
    + right; eexists; apply S_box; eassumption.
  - right. destruct (IHt eq_refl) as [Hv | [t' Hs]].
    + destruct (canonical_bang _ _ _ Ht Hv) as [v [-> Hv']].
      eexists; apply S_letbox_box; assumption.
    + eexists; apply S_letbox; eassumption.
  - left; constructor.
  - right. destruct (IHt eq_refl) as [Hv1 | [t' Hs1]].
    + destruct (IHu eq_refl) as [Hv2 | [u' Hs2]].
      * destruct (canonical_num _ Ht Hv1) as [a ->].
        destruct (canonical_num _ Hu Hv2) as [b ->].
        eexists; apply S_add_const.
      * eexists; apply S_add2; eassumption.
    + eexists; apply S_add1; eassumption.
Qed.

(** * Type safety *)

Theorem type_safety t t' A :
  has_type [] t A -> steps t t' -> value t' \/ exists t'', step t' t''.
Proof.
  intros Ht Hs. induction Hs.
  - eapply progress; eauto.
  - apply IHHs. eapply preservation; eauto.
Qed.
