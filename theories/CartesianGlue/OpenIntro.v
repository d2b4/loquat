(** Computability of the introductions of Σ and path types of C2 for
    open terms, from their parts: a pair of computable terms, the
    second at the family's instance at the first, is computable in a
    computable Σ type; and an abstraction of a dimension whose body is
    computable, with its line, at every stage and every dimension term
    is computable, in a path type that is then computable. Used by the
    fibers of equivalences (OpenFiber.v).

    Source: Written here, following C1c's OpenIntro.v
    (CartesianPiSigma), whose statements and proofs this restates for
    C2's judgments; after Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, §3, Case Si-C (p. 7) and Case Pa-C (p. 8).
    The theorems are LibCubical's, taken at this rung's row of the
    computability of introductions ([RowOpenIntro.v]) by the functor of
    LibCubical's [OpenIntroRow.v].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require Export OpenInstances OpenConversion.
From Loquat.CartesianGlue Require RowOpenIntro.
From Loquat.LibCubical Require OpenIntroRow.

Include Loquat.LibCubical.OpenIntroRow.Make (Loquat.CartesianGlue.RowOpenIntro.R).
