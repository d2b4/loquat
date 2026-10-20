(** Conversion is stable under renaming and under well-typed
    substitution, and it contains call-by-value reduction.

    Source: Written here, in the order of `STLC/Substitution.v`: renaming
    first, then substitution. The β- and η-cases move the renaming or
    substitution past the bound variable with the σ-calculus equations
    of `Sigma.v`.

    System: STLC_NbE. Layer: syntactic metatheory.
    Dependencies: STLC.Syntax, STLC.Sigma, STLC.Typing,
    STLC.Substitution, STLC_NbE.Sigma, STLC_NbE.Conversion, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.STLC Require Import Syntax Sigma Typing Substitution.
From Loquat.STLC_NbE Require Import Sigma Conversion.
Import ListNotations.

(** * Renaming *)

Theorem conv_ren G t u A :
  conv G t u A -> forall D xi, ren_ok G D xi -> conv D (ren xi t) (ren xi u) A.
Proof.
  induction 1; intros D xi Hxi; simpl;
    try (econstructor; eauto using ren_ok_up, typing_ren; fail).
  - rewrite ren_subst1. constructor; eauto using ren_ok_up, typing_ren.
  - rewrite ren_up_shift. constructor. eauto using typing_ren.
Qed.

Corollary conv_weaken G t u A B :
  conv G t u A -> conv (B :: G) (ren S t) (ren S u) A.
Proof. intros H; eapply conv_ren; eauto using ren_ok_shift. Qed.

(** * Substitution *)

Theorem conv_subst G t u A :
  conv G t u A -> forall D sigma, subst_ok G D sigma ->
  conv D (subst sigma t) (subst sigma u) A.
Proof.
  induction 1; intros D sigma Hs; simpl;
    try (econstructor; eauto using subst_ok_up, typing_subst; fail).
  - apply conv_refl. now apply Hs.
  - rewrite subst_subst1. constructor; eauto using subst_ok_up, typing_subst.
  - rewrite subst_up_shift. constructor. eauto using typing_subst.
Qed.

Corollary conv_subst1 G t t' u A B :
  conv (A :: G) t t' B -> has_type G u A ->
  conv G (subst1 u t) (subst1 u t') B.
Proof. intros H Hu. eapply conv_subst; eauto using subst_ok_one. Qed.

(** * Reduction is conversion *)

(** A call-by-value step of a well-typed term is a conversion, so a
    term is equal to every term it reduces to. *)
Theorem step_conv G t t' A :
  has_type G t A -> step t t' -> conv G t t' A.
Proof.
  intros Ht Hs. revert A Ht.
  induction Hs; intros T Ht; inversion Ht; subst.
  - match goal with H : has_type _ (lam _ _) _ |- _ => inversion H; subst end.
    constructor; assumption.
  - econstructor; eauto using conv_refl.
  - econstructor; eauto using conv_refl.
  - constructor; assumption.
  - constructor; assumption.
  - constructor; eauto using conv_refl.
Qed.

Corollary steps_conv G t t' A :
  has_type G t A -> steps t t' -> conv G t t' A.
Proof.
  intros Ht Hs. revert Ht. induction Hs as [t | t t' u Hs _ IH]; intros Ht.
  - now apply conv_refl.
  - eapply C_trans; [eapply step_conv; eauto |].
    apply IH. eapply (proj2 (conv_typed _ _ _ _ (step_conv _ _ _ _ Ht Hs))).
Qed.
