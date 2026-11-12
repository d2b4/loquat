(** Composition laws of renaming and substitution for the intrinsically
    typed simply typed λ-calculus: the σ-calculus equations the
    normalization proof needs.

    Source: Written here. The equations are laws of the substitution
    defined by recursion on the terms, which the σ-calculus of Abadi,
    Cardelli, Curien and Lévy (Explicit Substitutions, JFP 1991, the
    authors' version of 31 May 1991) states of its explicit
    substitutions: composition is its rule Clos, [a[s][t] = a[s ∘ t]]
    (§3.1, p. 11), with a renaming read as a substitution, the identity
    law its rule Id, [a[id] = a], one of the rules its §3.2 adds
    (p. 17), and the laws at a lifted or a single substitution are
    derived equations of the calculus with those added rules
    (pp. 17–18). They are proved pointwise so that no functional
    extensionality axiom is needed, as in `STLC/Sigma.v`.

    System: STLC_Intrinsic. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.STLC_Intrinsic Require Import Syntax.
Import ListNotations.

(** Each law is stated for any function pointwise equal to the
    composite, so that the case for [lam] follows from one lemma about
    lifting. *)

(** * Renaming after renaming *)

Lemma ren_ren_ext {G A} (t : tm G A) : forall D E (xi : renaming D E)
  (zeta : renaming G D) (rho : renaming G E),
  (forall A x, xi A (zeta A x) = rho A x) -> ren xi (ren zeta t) = ren rho t.
Proof.
  induction t; intros D E xi zeta rho H; simpl; f_equal; auto.
  apply IHt. intros A' [e | y]; simpl; congruence.
Qed.

(** * Substitution after renaming *)

Lemma subst_ren_ext {G A} (t : tm G A) : forall D E (sigma : substitution D E)
  (xi : renaming G D) (tau : substitution G E),
  (forall A x, sigma A (xi A x) = tau A x) ->
  subst sigma (ren xi t) = subst tau t.
Proof.
  induction t; intros D E sigma xi tau H; simpl; [apply H | f_equal ..]; auto.
  apply IHt. intros A' [e | y]; simpl; [reflexivity | now rewrite H].
Qed.

(** * Renaming after substitution *)

Lemma ren_subst_ext {G A} (t : tm G A) : forall D E (xi : renaming D E)
  (sigma : substitution G D) (tau : substitution G E),
  (forall A x, ren xi (sigma A x) = tau A x) ->
  ren xi (subst sigma t) = subst tau t.
Proof.
  induction t; intros D E xi sigma tau H; simpl; [apply H | f_equal ..]; auto.
  apply IHt. intros A' [e | y]; simpl; [reflexivity |].
  rewrite <- H. etransitivity; [apply ren_ren_ext; reflexivity |].
  symmetry. apply ren_ren_ext. reflexivity.
Qed.

(** * Substitution after substitution *)

Lemma subst_subst_ext {G A} (t : tm G A) : forall D E (tau : substitution D E)
  (sigma : substitution G D) (theta : substitution G E),
  (forall A x, subst tau (sigma A x) = theta A x) ->
  subst tau (subst sigma t) = subst theta t.
Proof.
  induction t; intros D E tau sigma theta H; simpl; [apply H | f_equal ..];
    auto.
  apply IHt. intros A' [e | y]; simpl; [reflexivity |].
  rewrite <- H. etransitivity; [apply subst_ren_ext; reflexivity |].
  symmetry. apply ren_subst_ext. reflexivity.
Qed.

(** * Identity *)

Lemma subst_ids_ext {G A} (t : tm G A) : forall (sigma : substitution G G),
  (forall A x, sigma A x = var x) -> subst sigma t = t.
Proof.
  induction t; intros sigma H; simpl; [apply H | f_equal ..]; auto.
  apply IHt. intros A' [e | y]; simpl; [reflexivity | now rewrite H].
Qed.

Corollary subst_ids {G A} (t : tm G A) : subst ids t = t.
Proof. now apply subst_ids_ext. Qed.

(** * Instantiating the bound variable after a lifted substitution *)

(** Unlike in `STLC/Sigma.v`, no hypothesis that [sigma] is closed is
    needed: the type of [sigma] says which variables its terms use. *)
Lemma subst1_up {G D A B} (v : tm D A) (sigma : substitution G D)
  (t : tm (A :: G) B) :
  subst1 v (subst (up sigma) t) = subst (scons v sigma) t.
Proof.
  unfold subst1. apply subst_subst_ext.
  intros A' [e | y]; simpl; [reflexivity |].
  etransitivity; [apply subst_ren_ext; reflexivity |].
  apply subst_ids.
Qed.
