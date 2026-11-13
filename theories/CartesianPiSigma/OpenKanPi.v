(** Computability of C1c's Kan operation at Π types, for open terms,
    given it at smaller types: [com] is [com_pi], a λ whose body,
    applied to a computable argument [u], is a [com] in the codomain at
    the filler of the coercion of [u], with the tube and the base
    applied to that filler and to the coercion of [u] to [r]. Coercion
    is a [com] with the empty tube, so it is computable when [com] is.
    With the cases of [bool], paths and Σ, [com] is computable at every
    type, by induction on the size of the line.

    Source: Written here, for the equation of [com] in Π types of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and models
    of Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.9 (p. 446), after Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.19
    (1), case Pi-C (p. 25), and C1b's [ocomp_com] (CartesianPaths,
    OpenKan.v) for the induction. The proofs of the Π case are
    LibCubical's, taken at this rung's row of the Kan operation at Π types
    ([RowOpenKanPi.v]) by the functor of LibCubical's [OpenKanPiRow.v]. Its
    [kan_comp_pi] states the first conclusion of Theorem 4.19 (1), the
    composition computable, from any [r] to any [r'] where the theorem's
    goes from [i0] to [i1]; the second, the composition forced equal to its
    reduct, is not stated.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export OpenKanPath OpenKanSigma.
From Loquat.CartesianPiSigma Require RowOpenKanPi.
From Loquat.LibCubical Require OpenKanPiRow.

Import ListNotations.

Include Loquat.LibCubical.OpenKanPiRow.Make (Loquat.CartesianPiSigma.RowOpenKanPi.R).

(** * Computability of [com] *)

(** By induction on the size of the line, from the cases of each type
    former. *)
Theorem ocomp_com Gamma A r r' a t b :
  wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
  ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
  ocomp Gamma (ty_dsubst1 r' A) (com A r r' a t b).
Proof.
  revert Gamma r r' a t b; change (kan_comp A).
  induction A as [[| A B | A B | B a0 a1] IH] using ty_size_ind.
  - exact kan_comp_bool.
  - exact (kan_comp_pi A B IH).
  - exact (kan_comp_sigma A B IH).
  - exact (kan_comp_path B a0 a1 IH).
Qed.
