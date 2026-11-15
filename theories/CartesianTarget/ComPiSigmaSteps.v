(** The Kan equations of C5's Σ and Π types after one elimination,
    the steps by which the computability of [com] reaches its
    components: the premises of [com] under renaming of term variables;
    [com_pi] applied to a term [u] is a [com] in the family at the
    filler of the coercion of [u], with its premises; and the
    projections of [com_sigma] are its two [com]s.

    Source: Written here, following C4's ComPiSigmaSteps.v
    (CartesianUniverses), and through it C3's (CartesianCircle), C2's
    (CartesianGlue) and C1c's (CartesianPiSigma), whose statements and
    proofs hold unchanged over C5's judgments, for the equations of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.8 (Σ, p. 445)
    and §2.9 (Π, p. 446), by their β rules.

    The proofs are LibCubical's, taken at this rung's row
    ([RowComPiSigmaSteps.v]) by the functor of LibCubical's
    [ComPiSigmaStepsRow.v].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Export ComPiSigmaTyping.
From Loquat.CartesianTarget Require RowComPiSigmaSteps.
From Loquat.LibCubical Require ComPiSigmaStepsRow.

Include Loquat.LibCubical.ComPiSigmaStepsRow.Make (Loquat.CartesianTarget.RowComPiSigmaSteps.R).
