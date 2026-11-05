(** Completeness of C4's normalization by evaluation (C4's Norm, part
    (n3d), docs/plans/c4-norm.md): judgmentally equal terms without
    cofibration hypotheses read back, at some fuel, to one normal form,
    and so do judgmentally equal types; so a typed term, and a valid
    type, normalize at some fuel. Each follows from the fundamental
    lemma (NbeFundamental.v) at the identity substitution of dimensions
    and the environment of reflected variables (NbeSemComplete.v's
    [csem_complete] and [csem_complete_ty]).

    Source: Written here, following C3's NbeCompleteness.v
    (CartesianCircle), after Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.4,
    Theorem 6.8 (completeness), p. 29, published version.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeFundamental, CartesianUniverses.NbeSemComplete,
    CartesianUniverses.Typing,
    CartesianUniverses.ContextLaws, CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeFundamental.
From Loquat.CartesianUniverses Require Import NbeSemComplete Typing ContextLaws SyntaxLaws.
Import ListNotations.

(** * Terms *)

Theorem nbe_complete Gamma t u A : tm_eq [] Gamma t u A ->
  exists v, (exists n, norm n Gamma A t = Some v) /\ (exists n, norm n Gamma A u = Some v).
Proof.
  intros H; apply csem_complete.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ _ H) dvar) as Hs.
  rewrite dctx_id, !tm_dsubst_id, ty_dsubst_id in Hs; exact Hs.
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
  intros H; apply csem_complete_ty.
  pose proof (proj1 (proj1 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ H) dvar) as Hs.
  rewrite dctx_id, !ty_dsubst_id in Hs; exact Hs.
Qed.

Corollary nbe_norm_ty Gamma A : wf_ty [] Gamma A -> exists T n, normty n Gamma A = Some T.
Proof.
  intros H; destruct (nbe_complete_ty _ _ _ (TE_refl _ _ _ H)) as (T & (n & Hn) & _).
  exists T, n; exact Hn.
Qed.
