(** Computability of C1c's Kan operation at path types, for open terms,
    given it at smaller types: [com] is [com_path], whose applications
    to a dimension are [com]s in the line of the path type, with the
    tube of the left side applied on [α] and the endpoints on [x = 0]
    and [x = 1].

    Source: Written here, following C1b's OpenKan.v (CartesianPaths),
    whose case of path types this file restates over C1c's terms as a
    lemma with the predicate at smaller types as hypothesis, after
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19 (1) (p. 23), here its case Pa-C (p. 26). The lemmas and
    their proofs are LibCubical's, taken at this rung's row of the Kan
    operation at path types ([RowOpenKanPath.v]) by the functor of
    LibCubical's [OpenKanPathRow.v]. Its [kan_comp_path] states the
    first conclusion of Theorem 4.19 (1), the composition computable,
    from any [r] to any [r'] where the theorem's goes from [i0] to [i1];
    the second, the composition forced equal to its reduct, is not
    stated.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianPiSigma Require Export OpenKan.
From Loquat.CartesianPiSigma Require RowOpenKanPath.
From Loquat.LibCubical Require OpenKanPathRow.

Include Loquat.LibCubical.OpenKanPathRow.Make (Loquat.CartesianPiSigma.RowOpenKanPath.R).
