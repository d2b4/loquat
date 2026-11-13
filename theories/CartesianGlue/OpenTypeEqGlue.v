(** The clause of C2's fundamental lemma of open terms for an equality
    of types, for path and Glue types: the computability of the two
    sides at every instance and computable substitution ([ofund_ty])
    passes between them, given it for the parts of the equality, and
    for its terms the term clause [ofund_tm].

    Source: Written here, beside Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17), whose
    [Γ ⊨ a : A] includes the computability of [A] (Remark 4.2 (5),
    p. 17), as [ofund_tm] does, and OpenTypeEq.v, whose cases for Π and
    Σ types these complete. The proofs are LibCubical's, taken at this
    rung's row of the formation and equality of path and Glue types
    ([RowOpenTypeEqGlue.v]) by the functor of LibCubical's
    [OpenTypeEqGlueRow.v], which defines [ofund_tm].
    Theorem 4.3's [Γ ⊨ J] (Definition 4.1, p. 16) relates the images
    under two substitutions forced equal; the clauses here are unary,
    at one computable substitution.

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require Export OpenTypeEq.
From Loquat.CartesianGlue Require RowOpenTypeEqGlue.
From Loquat.LibCubical Require OpenTypeEqGlueRow.

Include Loquat.LibCubical.OpenTypeEqGlueRow.Make (Loquat.CartesianGlue.RowOpenTypeEqGlue.R).
