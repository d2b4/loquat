(** Typing in System F is stable under type substitution, term renaming
    and well-typed term substitution.

    Source: Written here. Type substitution first, since lifting a term
    substitution under a type abstraction shifts the types of its
    terms; then renaming and substitution of terms, in the usual order,
    as in `SystemT/Substitution.v`.

    System: SystemF. Layer: syntactic metatheory.
    Dependencies: SystemF.Syntax, SystemF.TypeSigma, SystemF.Typing,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.SystemF Require Import Syntax TypeSigma Typing.
Import ListNotations.

(** * Type substitution *)

Lemma shift_ctx_subst s G :
  map (subst_ty (up_ty s)) (shift_ctx G) = shift_ctx (map (subst_ty s) G).
Proof.
  unfold shift_ctx. rewrite !map_map. apply map_ext. intros A.
  apply up_ty_shift.
Qed.

Lemma typing_subst_ty G t A : has_type G t A ->
  forall s, has_type (map (subst_ty s) G) (subst_tm_ty s t) (subst_ty s A).
Proof.
  induction 1 as [G x A Hx | G A B t Ht IH | G A B t u Ht IHt Hu IHu
                 | G A t Ht IH | G A B t Ht IH]; intros s; simpl.
  - constructor. now rewrite nth_error_map, Hx.
  - constructor. exact (IH s).
  - econstructor; [exact (IHt s) | exact (IHu s)].
  - constructor. rewrite <- shift_ctx_subst. exact (IH (up_ty s)).
  - rewrite subst_ty_subst1. constructor. exact (IH s).
Qed.

Corollary typing_shift_ty G t A :
  has_type G t A -> has_type (shift_ctx G) (shift_tm_ty t) (ren_ty S A).
Proof.
  intros Ht. unfold shift_ctx, shift_tm_ty.
  rewrite ren_as_subst_ty.
  replace (map (ren_ty S) G) with (map (subst_ty (fun n => TVar (S n))) G).
  - now apply typing_subst_ty.
  - apply map_ext. intros B. symmetry. apply ren_as_subst_ty.
Qed.

(** Instantiating a type abstraction's body. *)
Corollary typing_subst1_ty G t A B :
  has_type (shift_ctx G) t A -> has_type G (subst1_tm_ty B t) (subst1_ty B A).
Proof.
  intros Ht. replace G with (map (subst_ty (scons B TVar)) (shift_ctx G)).
  - now apply typing_subst_ty.
  - unfold shift_ctx. rewrite map_map. rewrite <- (map_id G) at 2.
    apply map_ext. intros C. exact (subst1_ty_shift C B).
Qed.

(** * Renaming *)

(** [xi] maps every variable of [G] to a variable of [D] with the same
    type. *)
Definition ren_ok (G D : ctx) (xi : nat -> nat) : Prop :=
  forall x A, nth_error G x = Some A -> nth_error D (xi x) = Some A.

Lemma ren_ok_up G D xi A :
  ren_ok G D xi -> ren_ok (A :: G) (A :: D) (up_ren xi).
Proof. intros H [|x] B; simpl; auto. Qed.

Lemma ren_ok_shift_ctx G D xi :
  ren_ok G D xi -> ren_ok (shift_ctx G) (shift_ctx D) xi.
Proof.
  unfold shift_ctx. intros H x A Hx. rewrite nth_error_map in *.
  destruct (nth_error G x) as [B|] eqn:E; [| discriminate].
  injection Hx as <-. now rewrite (H _ _ E).
Qed.

Lemma typing_ren G t A :
  has_type G t A -> forall D xi, ren_ok G D xi -> has_type D (ren xi t) A.
Proof.
  induction 1; intros D xi Hxi; simpl;
    econstructor; eauto using ren_ok_up, ren_ok_shift_ctx.
Qed.

Corollary typing_weaken G t A B :
  has_type G t A -> has_type (B :: G) (ren S t) A.
Proof. intros H; eapply typing_ren; eauto. intros x C Hx; exact Hx. Qed.

(** * Term substitution *)

(** [sigma] maps every variable of [G] to a term of the same type in
    [D]. *)
Definition subst_ok (G D : ctx) (sigma : nat -> tm) : Prop :=
  forall x A, nth_error G x = Some A -> has_type D (sigma x) A.

Lemma subst_ok_up G D sigma A :
  subst_ok G D sigma -> subst_ok (A :: G) (A :: D) (up sigma).
Proof.
  intros H [|x] B Hx; simpl in *.
  - injection Hx as <-. now constructor.
  - apply typing_weaken. auto.
Qed.

Lemma subst_ok_up_tm G D sigma :
  subst_ok G D sigma -> subst_ok (shift_ctx G) (shift_ctx D) (up_tm sigma).
Proof.
  unfold shift_ctx at 1. intros H x A Hx. rewrite nth_error_map in Hx.
  destruct (nth_error G x) as [B|] eqn:E; [| discriminate].
  injection Hx as <-. apply typing_shift_ty. auto.
Qed.

Lemma typing_subst G t A :
  has_type G t A -> forall D sigma, subst_ok G D sigma ->
  has_type D (subst sigma t) A.
Proof.
  induction 1; intros D sigma Hs; simpl;
    try (econstructor; eauto using subst_ok_up, subst_ok_up_tm; fail).
  now apply Hs.
Qed.

Lemma subst_ok_one G u A :
  has_type G u A -> subst_ok (A :: G) G (scons u var).
Proof.
  intros Hu [|x] B Hx; simpl in *.
  - injection Hx as <-. exact Hu.
  - now constructor.
Qed.

Corollary typing_subst1 G t u A B :
  has_type (A :: G) t B -> has_type G u A -> has_type G (subst1 u t) B.
Proof. intros Ht Hu. eapply typing_subst; eauto using subst_ok_one. Qed.

(** * Closed terms *)

(** A substitution that fixes the variables of [G] fixes every term typed
    in [G]; in particular a closed well-typed term is unchanged by any
    substitution. *)
Lemma typed_subst_fix G t A :
  has_type G t A -> forall sigma,
  (forall x, x < length G -> sigma x = var x) -> subst sigma t = t.
Proof.
  induction 1 as [G x A Hx | G A B t Ht IH | G A B t u Ht IHt Hu IHu
                 | G A t Ht IH | G A B t Ht IH]; intros sigma Hs; simpl.
  - apply Hs, nth_error_Some. congruence.
  - f_equal. apply IH. intros [|x] Hx; simpl; [reflexivity |].
    rewrite Hs; [reflexivity | simpl in Hx; auto with arith].
  - f_equal; auto.
  - f_equal. apply IH. intros x Hx. unfold up_tm.
    unfold shift_ctx in Hx. rewrite length_map in Hx. now rewrite Hs.
  - f_equal; auto.
Qed.

Corollary closed_subst t A :
  has_type [] t A -> forall sigma, subst sigma t = t.
Proof.
  intros Ht sigma. eapply typed_subst_fix; eauto.
  intros x Hx. inversion Hx.
Qed.
