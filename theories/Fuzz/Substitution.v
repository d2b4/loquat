(** Typing in Fuzz is stable under renaming and under well-typed
    substitution. Typing ignores sensitivity, so these are the lemmas of
    the simply typed λ-calculus.

    Source: Written here, in the usual order (renaming, then
    substitution), as in `Graded/Substitution.v`.

    System: Fuzz. Layer: syntactic metatheory.
    Dependencies: Fuzz.Grade, Fuzz.Syntax, Fuzz.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.Fuzz Require Import Grade Syntax Typing.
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

Corollary typing_subst2 G t v w A B C :
  has_type (B :: A :: G) t C -> has_type G v A -> has_type G w B ->
  has_type G (subst2 v w t) C.
Proof.
  intros Ht Hv Hw. eapply typing_subst; [eassumption |].
  intros [|[|x]] D Hx; simpl in *;
    [injection Hx as <-; exact Hw | injection Hx as <-; exact Hv |].
  now constructor.
Qed.

(** * Closed terms *)

(** A substitution that fixes the variables of [G] fixes every term
    typed in [G]; in particular a closed well-typed term is unchanged by
    any substitution. *)
Lemma typed_subst_fix_up G A (sigma : nat -> tm) :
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

(** Substitutions that agree on the variables of [G] agree on every
    term typed in [G]. *)
Lemma typed_subst_agree_up G A (sigma tau : nat -> tm) :
  (forall x, x < length G -> sigma x = tau x) ->
  forall x, x < length (A :: G) -> up sigma x = up tau x.
Proof.
  intros Hs [|x] Hx; simpl; [reflexivity |].
  rewrite Hs; [reflexivity | simpl in Hx; auto with arith].
Qed.

Lemma typed_subst_agree G t A :
  has_type G t A -> forall sigma tau,
  (forall x, x < length G -> sigma x = tau x) -> subst sigma t = subst tau t.
Proof.
  induction 1; intros sigma tau Hs; simpl;
    [apply Hs, nth_error_Some; congruence |
     f_equal; eauto using typed_subst_agree_up ..].
Qed.

Corollary closed_subst t A :
  has_type [] t A -> forall sigma, subst sigma t = t.
Proof.
  intros Ht sigma. eapply typed_subst_fix; eauto.
  intros x Hx. inversion Hx.
Qed.
