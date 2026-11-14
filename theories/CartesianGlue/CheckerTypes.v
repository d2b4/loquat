(** The cases of C2's type checker for the formation of types: Π, Σ,
    path and Glue types, each decided well formed from the decisions
    about its parts under the hypotheses each part lives under. Part
    (d8b) of C2's Dec (docs/plans/c2-dec.md).

    Source: Written here, following C1c's [CheckerCases.v]
    (CartesianPiSigma), for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.11; the case of Glue types is new, its equivalence checked
    at the type of equivalences under its cofibration.

    The deciders are LibCubical's, taken at this rung's row
    ([RowCheckerTypes.v]) by the functor of LibCubical's
    [CheckerTypesRow.v].

    System: CartesianGlue. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianGlue Require Export CheckerCases.
From Loquat.CartesianGlue Require RowCheckerTypes.
From Loquat.LibCubical Require CheckerTypesRow.

Include Loquat.LibCubical.CheckerTypesRow.Make (Loquat.CartesianGlue.RowCheckerTypes.R).
