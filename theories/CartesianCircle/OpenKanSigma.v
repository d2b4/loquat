(** Computability of C3's Kan operation at Σ types, for open terms,
    given it at smaller types, or at the types no larger than either
    component: [com] is [com_sigma], a pair whose first
    component is a [com] in the line of the first components and whose
    second is a [com] in the line of the second, over the filling of the
    first; filling is computable when [com] is at the weakened line.

    Source: Written here, following C2's OpenKanSigma.v (CartesianGlue),
    whose statements and proofs hold unchanged over C3's judgments, and
    through it C1c's OpenKanSigma.v (CartesianPiSigma), with [com] asked
    at the types no larger than either component ([kan_comp_sigma_parts]),
    for the equation of [com] in Σ types of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.8 (p. 445), after Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.19 (1), filling,
    (14) (pp. 23–24), and case Si-C (pp. 25–26). The lemmas and their
    proofs are LibCubical's, taken at this rung's row of the Kan operation
    at Σ types ([RowOpenKanSigma.v]) by the functor of LibCubical's
    [OpenKanSigmaRow.v]. Its [kan_comp_sigma] states the first conclusion
    of Theorem 4.19 (1), the composition computable, from any [r] to any
    [r'] where the theorem's goes from [i0] to [i1]; the second, the
    composition forced equal to its reduct, is not stated. Filling is here
    a composition from [r] to a fresh dimension, computable when [com] is
    at the weakened line ([ocomp_fill]), where the paper's is a
    composition along the connection [i ∧ j] (p. 24).

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require Export OpenKan ComPiSigmaSteps.
From Loquat.CartesianCircle Require RowOpenKanSigma.
From Loquat.LibCubical Require OpenKanSigmaRow.

Include Loquat.LibCubical.OpenKanSigmaRow.Make (Loquat.CartesianCircle.RowOpenKanSigma.R).
