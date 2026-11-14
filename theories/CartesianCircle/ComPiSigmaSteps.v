(** The Kan equations of C3's Σ and Π types after one elimination,
    the steps by which the computability of [com] reaches its
    components: the premises of [com] under renaming of term variables;
    [com_pi] applied to a term [u] is a [com] in the family at the
    filler of the coercion of [u], with its premises; and the
    projections of [com_sigma] are its two [com]s.

    Source: Written here, following C2's ComPiSigmaSteps.v
    (CartesianGlue), and through it C1c's ComPiSigmaSteps.v
    (CartesianPiSigma), whose statements hold unchanged over C3's
    judgments, for the equations of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.8 (Σ, p. 445) and §2.9 (Π, p. 446), by their β
    rules.

    The proofs are LibCubical's, taken at this rung's row
    ([RowComPiSigmaSteps.v]) by the functor of LibCubical's
    [ComPiSigmaStepsRow.v].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require Export ComPiSigmaTyping.
From Loquat.CartesianCircle Require RowComPiSigmaSteps.
From Loquat.LibCubical Require ComPiSigmaStepsRow.

Include Loquat.LibCubical.ComPiSigmaStepsRow.Make (Loquat.CartesianCircle.RowComPiSigmaSteps.R).
