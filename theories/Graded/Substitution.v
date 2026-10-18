(** Typing in the graded λ-calculus is stable under renaming and under
    well-typed substitution. Typing ignores usage, so these are the
    lemmas of the simply typed λ-calculus.

    Source: Written here, in the usual order (renaming, then
    substitution), as in `SystemT/Substitution.v`.

    System: Graded. Layer: syntactic metatheory.
    Dependencies: Graded.Semiring, Graded.Syntax, Graded.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.Graded Require Import Semiring Syntax Typing.
Import ListNotations.

Section Substitution.
Context {R : semiring}.
Implicit Types (G D : @ctx R) (t : @tm R) (sigma : nat -> @tm R).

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

(** * Closed terms *)

(** A substitution that fixes the variables of [G] fixes every term typed
    in [G]; in particular a closed well-typed term is unchanged by any
    substitution. *)
Lemma typed_subst_fix_up G A (sigma : nat -> @tm R) :
  (forall x, x < length G -> sigma x = var x) ->
  forall x, x < length (A :: G) -> up sigma x = var x.
Proof.
  intros Hs [|x] Hx; simpl; [reflexivity |].
  rewrite Hs; [reflexivity | simpl in Hx; auto with arith].
Qed.

Lemma typed_subst_fix G t A :
  has_type G t A -> forall sigma,
  (forall x, x < length G -> sigma x = var x) -> subst sigma t = t.
Proof.
  induction 1; intros sigma Hs; simpl;
    [apply Hs, nth_error_Some; congruence |
     f_equal; eauto using typed_subst_fix_up ..].
Qed.

Corollary closed_subst t A :
  has_type [] t A -> forall sigma, subst sigma t = t.
Proof.
  intros Ht sigma. eapply typed_subst_fix; eauto.
  intros x Hx. inversion Hx.
Qed.

End Substitution.
