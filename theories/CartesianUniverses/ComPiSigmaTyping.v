(** The typing of the right sides of C4's Kan equations of Σ and Π
    types: the premises of the two [com]s in [com_sigma] and of the [com] under
    [λa] in [com_pi], when the left side has the premises of a [com];
    and [com_sigma] and [com_pi] have the type of the left side.

    Source: Written here, following C3's ComPiSigmaTyping.v
    (CartesianCircle), and through it C2's (CartesianGlue) and C1c's
    (CartesianPiSigma), whose statements and proofs hold unchanged over
    C4's judgments, for the equations of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (filling, p. 442), §2.8 (Σ, p. 445) and §2.9
    (Π, p. 446), which state them with the typing of their left sides
    only. The paper says why the second component of [com_sigma] has its
    type (p. 445): the filler is [fst b] at [r], [fst t] on [α], and the
    first component at [r']; and why the base of the [com] in [com_pi]
    does (p. 446): at [r] the filler is the coercion of [a] to [r]. At
    [r'] it is [a] itself, so the body has the codomain at [a].

    The proofs are LibCubical's, taken at this rung's row
    ([RowComPiSigmaTyping.v]) by the functor of LibCubical's
    [ComPiSigmaTypingRow.v].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export FillTyping.
From Loquat.CartesianUniverses Require RowComPiSigmaTyping.
From Loquat.LibCubical Require ComPiSigmaTypingRow.

Include Loquat.LibCubical.ComPiSigmaTypingRow.Make (Loquat.CartesianUniverses.RowComPiSigmaTyping.R).
