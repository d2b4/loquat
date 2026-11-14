(** Computability of the parts of C2's Kan equation of Glue types that
    do not compose in a Glue type: systems [tsplit] of computable terms,
    the homotopy fiber of a computable function, [contr_extend] by a
    computable contraction, [glue_to_fiber] where the cofibration holds,
    and the contraction a computable equivalence gives.

    Source: Written here, for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([HFiber] and
    [contr_extend_partial], pp. 442–443) and §2.11 ([glue_to_fiber],
    p. 448), with the computability predicates of Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3 (Cases Si-C and Pa-C,
    pp. 7–8). The proofs are LibCubical's, taken at this rung's row
    ([RowOpenFiber.v]) by the functor of LibCubical's
    [OpenFiberRow.v].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require Export OpenIntro OpenKanPi OpenGlueRules FiberTyping.
From Loquat.CartesianGlue Require RowOpenFiber.
From Loquat.LibCubical Require OpenFiberRow.

Include Loquat.LibCubical.OpenFiberRow.Make (Loquat.CartesianGlue.RowOpenFiber.R).
