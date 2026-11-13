(** Computability of C3's Kan operation at Π types, for open terms,
    given it at smaller types: [com] is [com_pi], a λ whose body,
    applied to a computable argument [u], is a [com] in the codomain at
    the filler of the coercion of [u], with the tube and the base
    applied to that filler and to the coercion of [u] to [r]. Coercion
    is a [com] with the empty tube, so it is computable when [com] is.

    Source: Written here, following C2's OpenKanPi.v (CartesianGlue), whose
    statements and proofs hold unchanged over C3's judgments, and through
    it C1c's OpenKanPi.v (CartesianPiSigma), for the equation of [com] in Π
    types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.9 (p.
    446), after Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Theorem 4.19 (1), case Pi-C (p. 25). The proofs are
    LibCubical's, taken at this rung's row of the Kan operation at Π types
    ([RowOpenKanPi.v]) by the functor of LibCubical's [OpenKanPiRow.v]. Its
    [kan_comp_pi] states the first conclusion of Theorem 4.19 (1), the
    composition computable, from any [r] to any [r'] where the theorem's
    goes from [i0] to [i1]; the second, the composition forced equal to its
    reduct, is not stated.

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require Export OpenKanPath OpenKanSigma.
From Loquat.CartesianCircle Require RowOpenKanPi.
From Loquat.LibCubical Require OpenKanPiRow.

Include Loquat.LibCubical.OpenKanPiRow.Make (Loquat.CartesianCircle.RowOpenKanPi.R).
