(** The typing of the right side of C3's Kan equation of path types:
    the [com] under [Λx] in [com_path] has the premises of a [com] when
    the left side does, and [com_path] has the type of the left side.

    Source: Written here, following C2's ComPathTyping.v (CartesianGlue),
    and through it C1c's ComPathTyping.v
    (CartesianPiSigma), whose statements hold unchanged over C3's
    judgments, for the equation of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.10 (p. 447). At the start of the composition
    the tube is the base: on [α] by the left side's agreement with its
    base, on [x = 0] and [x = 1] because the base is a path with the
    line's endpoints. At [x = 0] and [x = 1] the composition is its
    tube, so [com_path] has the endpoints of the left side's type.
    The proofs are LibCubical's, taken at this rung's row
    ([RowComPathTyping.v]) by the functor of LibCubical's
    [ComPathTypingRow.v].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require Export KanTyping.
From Loquat.CartesianCircle Require RowComPathTyping.
From Loquat.LibCubical Require ComPathTypingRow.

Include Loquat.LibCubical.ComPathTypingRow.Make (Loquat.CartesianCircle.RowComPathTyping.R).
