(** The stability of judgments of C1b without cofibration hypotheses
    under a substitution of dimensions, which the computability
    predicates for open terms use. The laws of the substitution itself
    are in [SyntaxDimLaws.v].

    Source: Written here, following CartesianPaths_SNe's Stability.v
    (C1b-SNe), whose corollaries these restate for C1b's judgments, and
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, MSCS 31, 2021,
    published version, §2.3 (substitution of dimensions, p. 436).

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.Computability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export Computability.
Import ListNotations.

(** * Judgments without cofibration hypotheses *)

Corollary wf_ctx_dsubst sigma Gamma :
  wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma).
Proof. intros H; exact (proj1 judg_dsubst _ _ H sigma). Qed.

Corollary wf_ty_dsubst sigma Gamma A :
  wf_ty [] Gamma A -> wf_ty [] (dctx sigma Gamma) (ty_dsubst sigma A).
Proof. intros H; exact (proj1 (proj2 judg_dsubst) _ _ _ H sigma). Qed.

Corollary has_ty_dsubst sigma Gamma t A :
  has_ty [] Gamma t A ->
  has_ty [] (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
Proof. intros H; exact (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H sigma). Qed.

Corollary ty_eq_dsubst sigma Gamma A B :
  ty_eq [] Gamma A B ->
  ty_eq [] (dctx sigma Gamma) (ty_dsubst sigma A) (ty_dsubst sigma B).
Proof. intros H; exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H sigma). Qed.

Corollary tm_eq_dsubst sigma Gamma t u A :
  tm_eq [] Gamma t u A ->
  tm_eq [] (dctx sigma Gamma) (tm_dsubst sigma t) (tm_dsubst sigma u)
    (ty_dsubst sigma A).
Proof.
  intros H; exact (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H sigma).
Qed.
