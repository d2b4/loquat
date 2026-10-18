(** Typing in the λ-calculus with a cost monad is stable under renaming
    and under well-typed substitution; costs are untouched.

    Source: Written here, in the usual order (renaming, then
    substitution), as in `STLC/Substitution.v`.

    System: Cost. Layer: syntactic metatheory.
    Dependencies: Cost.Syntax, Cost.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.Cost Require Import Syntax Typing.
Import ListNotations.

Implicit Types (G D : ctx) (t : tm) (sigma : nat -> tm).

(** * Renaming *)

Definition ren_ok G D (xi : nat -> nat) : Prop :=
  forall x A, nth_error G x = Some A -> nth_error D (xi x) = Some A.

Lemma ren_ok_up G D xi A :
  ren_ok G D xi -> ren_ok (A :: G) (A :: D) (up_ren xi).
Proof. intros H [|x] B; simpl; auto. Qed.

Lemma typing_ren G t A :
  has_type G t A -> forall D xi, ren_ok G D xi -> has_type D (ren xi t) A.
Proof.
  induction 1; intros D xi Hxi; simpl;
    econstructor; eauto using ren_ok_up.
Qed.

Corollary typing_weaken G t A B :
  has_type G t A -> has_type (B :: G) (ren S t) A.
Proof. intros H; eapply typing_ren; eauto. intros x C Hx; exact Hx. Qed.

(** * Substitution *)

Definition subst_ok G D (sigma : nat -> tm) : Prop :=
  forall x A, nth_error G x = Some A -> has_type D (sigma x) A.

Lemma subst_ok_up G D sigma A :
  subst_ok G D sigma -> subst_ok (A :: G) (A :: D) (up sigma).
Proof.
  intros H [|x] B Hx; simpl in *.
  - injection Hx as <-. now constructor.
  - apply typing_weaken. auto.
Qed.

Lemma typing_subst G t A :
  has_type G t A -> forall D sigma, subst_ok G D sigma ->
  has_type D (subst sigma t) A.
Proof.
  induction 1; intros D sigma Hs; simpl;
    try (econstructor; eauto using subst_ok_up; fail).
  now apply Hs.
Qed.

Corollary typing_subst1 G t u A B :
  has_type (A :: G) t B -> has_type G u A -> has_type G (subst1 u t) B.
Proof.
  intros Ht Hu. eapply typing_subst; [eassumption |].
  intros [|x] C Hx; simpl in *; [injection Hx as <-; exact Hu |].
  now constructor.
Qed.
