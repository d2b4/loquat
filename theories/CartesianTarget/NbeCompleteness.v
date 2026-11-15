(** Completeness of C5's normalization by evaluation (part (n4b) of
    C5's Norm, docs/plans/c5-norm.md): judgmentally equal terms without
    cofibration hypotheses read back, at some fuel, to one normal form,
    and so do judgmentally equal types; so a typed term, and a valid
    type, normalize at some fuel. Each follows from the fundamental
    lemma (NbeFundamental.v) at the identity substitution of dimensions
    and the environment of reflected variables (NbeSemComplete.v's
    [csem_complete] and [csem_complete_ty]).

    Source: Written here, following C4's NbeCompleteness.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeFundamentalEnv.
From Loquat.CartesianTarget Require Import NbeSemComplete Typing.
Import ListNotations.

(** * Terms *)

Theorem nbe_complete Gamma t u A : tm_eq [] Gamma t u A ->
  exists v, (exists n, norm n Gamma A t = Some v) /\ (exists n, norm n Gamma A u = Some v).
Proof.
  intros H; exact (csem_complete _ _ _ _ (csem_tm_eq_of _ _ _ _ _ H)).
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
  intros H; exact (csem_complete_ty _ _ _ (csem_ty_eq_of _ _ _ _ H)).
Qed.

Corollary nbe_norm_ty Gamma A : wf_ty [] Gamma A -> exists T n, normty n Gamma A = Some T.
Proof.
  intros H; destruct (nbe_complete_ty _ _ _ (TE_refl _ _ _ H)) as (T & (n & Hn) & _).
  exists T, n; exact Hn.
Qed.
