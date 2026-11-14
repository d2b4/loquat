(** The cases of C3's type checker for the formation of types: Π, Σ,
    path and Glue types, each decided well formed from the decisions
    about its parts under the hypotheses each part lives under. Part
    (d8b) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's [CheckerTypes.v]
    (CartesianGlue), unchanged but for its header and imports, which
    is written here, following C1c's [CheckerCases.v]
    (CartesianPiSigma), for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.11; the case of Glue types is new, its equivalence checked
    at the type of equivalences under its cofibration.

    The deciders are LibCubical's, taken at this rung's row
    ([RowCheckerTypes.v]) by the functor of LibCubical's
    [CheckerTypesRow.v].

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianCircle Require Export CheckerCases.
From Loquat.CartesianCircle Require RowCheckerTypes.
From Loquat.LibCubical Require CheckerTypesRow.

Include Loquat.LibCubical.CheckerTypesRow.Make (Loquat.CartesianCircle.RowCheckerTypes.R).
