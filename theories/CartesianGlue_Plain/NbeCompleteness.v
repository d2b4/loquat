(** Completeness of C2-Plain's normalization by evaluation: judgmentally
    equal terms without cofibration hypotheses read back, at some fuel,
    to one normal form, and so do judgmentally equal types; so a typed
    term, and a valid type, normalize at some fuel. The readback is
    Evaluation.v's, which reads a Glue type's [T] at each face of its
    cofibration and both open terms of its equivalence under the binder
    of their argument, variant (a′) of the experiment "Lifting
    plainness from C2's Dec"; so equal types read back to one type with
    all those parts. Each follows from the fundamental lemma
    (NbeFundamental.v) through NbeSemJudg.v's [csem_complete] and
    [csem_complete_ty].

    Source: Written here, following C2's NbeCompleteness.v
    (CartesianGlue), without its instance at the identity substitution
    of dimensions, after Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.4,
    Theorem 6.8 (completeness), p. 29, published version.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeFundamental, CartesianGlue_Plain.Typing,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue_Plain Require Import Typing.
From Loquat.CartesianGlue_Plain Require Export NbeFundamental.
Import ListNotations.

(** * Terms *)

Theorem nbe_complete Gamma t u A : tm_eq [] Gamma t u A ->
  exists v, (exists n, norm n Gamma A t = Some v) /\ (exists n, norm n Gamma A u = Some v).
Proof.
  intros H; exact (csem_complete _ _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ _ H))).
Qed.

Corollary nbe_norm Gamma t A : has_ty [] Gamma t A -> exists v n, norm n Gamma A t = Some v.
Proof.
  intros H; destruct (nbe_complete _ _ _ _ (E_refl _ _ _ _ H)) as (v & (n & Hn) & _).
  exists v, n; exact Hn.
Qed.

(** * Types *)

Theorem nbe_complete_ty Gamma A B : ty_eq [] Gamma A B ->
  exists T, (exists n, normty n Gamma A = Some T) /\ (exists n, normty n Gamma B = Some T).
Proof.
  intros H; exact (csem_complete_ty _ _ _ (proj1 (proj1 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ H))).
Qed.

Corollary nbe_norm_ty Gamma A : wf_ty [] Gamma A -> exists T n, normty n Gamma A = Some T.
Proof.
  intros H; destruct (nbe_complete_ty _ _ _ (TE_refl _ _ _ H)) as (T & (n & Hn) & _).
  exists T, n; exact Hn.
Qed.
