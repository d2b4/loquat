(** Computability of C3's Kan operation at path types, for open terms,
    given it at smaller types: [com] is [com_path], whose applications
    to a dimension are [com]s in the line of the path type, with the
    tube of the left side applied on [α] and the endpoints on [x = 0]
    and [x = 1].

    Source: Written here, following C2's OpenKanPath.v (CartesianGlue),
    and through it C1c's OpenKanPath.v (CartesianPiSigma), whose
    statements and proofs hold unchanged over C3's judgments, and C1b's
    OpenKan.v (CartesianPaths), after Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), whose first
    conclusion, the composition computable, the predicate states, from
    any [r] to any [r'] where the theorem's goes from [i0] to [i1]; its
    second, the composition forced equal to its reduct, is not stated.
    The lemmas and their proofs are LibCubical's, taken at this rung's
    row of the Kan operation at path types ([RowOpenKanPath.v]) by the
    functor of LibCubical's [OpenKanPathRow.v].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require Export OpenKan.
From Loquat.CartesianCircle Require RowOpenKanPath.
From Loquat.LibCubical Require OpenKanPathRow.

Include Loquat.LibCubical.OpenKanPathRow.Make (Loquat.CartesianCircle.RowOpenKanPath.R).
