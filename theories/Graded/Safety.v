(** Type safety of the graded λ-calculus: preservation, progress, and
    their combination over reduction sequences.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, theorems 9.3.5 and 9.3.9, in the syntactic style
    of Wright and Felleisen (A Syntactic Approach to Type Soundness,
    Information and Computation 115(1), 1994).

    System: Graded. Layer: syntactic metatheory.
    Dependencies: Graded.Semiring, Graded.Syntax, Graded.Typing,
    Graded.Substitution, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.Graded Require Import Semiring Syntax Typing Substitution.
Import ListNotations.

Section Safety.
Context {R : semiring}.
Implicit Types (G : @ctx R) (t : @tm R).

(** * Preservation *)

Theorem preservation G t t' A :
  has_type G t A -> step t t' -> has_type G t' A.
Proof.
  intros Ht Hs. revert A Ht.
  induction Hs; intros T Ht; inversion Ht; subst;
    try (econstructor; eauto; fail).
  - match goal with
    | H : has_type _ (lam _ _ _) _ |- _ => inversion H; subst
    end.
    eapply typing_subst1; eauto.
  - match goal with H : has_type _ (box _ _) _ |- _ => inversion H; subst end.
    eapply typing_subst1; eauto.
Qed.

(** * Canonical forms *)

Lemma canonical_arr t r A B :
  has_type [] t (TArr r A B) -> value t -> exists t0, t = lam r A t0.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

Lemma canonical_box t r A :
  has_type [] t (TBox r A) -> value t -> exists v, t = box r v /\ value v.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

(** * Progress *)

Theorem progress t A :
  has_type [] t A -> value t \/ exists t', step t t'.
Proof.
  remember (@nil (@ty R)) as G eqn:HG.
  induction 1 as [G x A Hx | G r A B t Ht IH | G r A B t u Ht IHt Hu IHu
                 | G | G r A t Ht IH | G r A C t u Ht IHt Hu IHu]; subst.
  - destruct x; discriminate.
  - left; constructor.
  - right. destruct (IHt eq_refl) as [Hv1 | [t' Hs1]].
    + destruct (IHu eq_refl) as [Hv2 | [u' Hs2]].
      * destruct (canonical_arr _ _ _ _ Ht Hv1) as [t0 ->].
        eexists; apply S_beta; assumption.
      * eexists; apply S_app2; eassumption.
    + eexists; apply S_app1; eassumption.
  - left; constructor.
  - destruct (IH eq_refl) as [Hv | [t' Hs]].
    + left; constructor; assumption.
    + right; eexists; apply S_box; eassumption.
  - right. destruct (IHt eq_refl) as [Hv | [t' Hs]].
    + destruct (canonical_box _ _ _ Ht Hv) as [v [-> Hv']].
      eexists; apply S_letbox_box; assumption.
    + eexists; apply S_letbox; eassumption.
Qed.

(** * Type safety *)

Theorem type_safety t t' A :
  has_type [] t A -> steps t t' -> value t' \/ exists t'', step t' t''.
Proof.
  intros Ht Hs. induction Hs.
  - eapply progress; eauto.
  - apply IHHs. eapply preservation; eauto.
Qed.

End Safety.
