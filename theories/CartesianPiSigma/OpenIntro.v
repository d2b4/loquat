(** Computability of the introductions of Σ and path types of C1c for
    open terms, from their parts: a pair of computable terms, the
    second at the family's instance at the first, is computable in a
    computable Σ type; and an abstraction of a dimension whose body is
    computable, with its line, at every stage and every dimension term
    is computable, in a path type that is then computable. Used by the
    fundamental lemma (OpenFundamental.v).

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3: Case Si-C (p. 7), whose predicate
    at Σ asks for the computability of the projections, which the
    β-equations of Σ give here; and Case Pa-C (p. 8), through C1b's
    OpenFundamental.v (CartesianPaths), whose case for the abstraction
    of paths this restates, with the endpoints' computability added,
    since C1c's computability of path types asks for it.
    The theorems are LibCubical's, taken at this rung's row of the
    computability of introductions ([RowOpenIntro.v]) by the functor of
    LibCubical's [OpenIntroRow.v].

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianPiSigma Require Export OpenInstances OpenTypeConv.
From Loquat.CartesianPiSigma Require RowOpenIntro.
From Loquat.LibCubical Require OpenIntroRow.

Include Loquat.LibCubical.OpenIntroRow.Make (Loquat.CartesianPiSigma.RowOpenIntro.R).
