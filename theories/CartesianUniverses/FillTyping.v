(** Filling and coercion in C4: when a [com] has its premises, so
    does the filling of its tube and base to a fresh dimension, which
    has the type of the line and is the base at [r], the tube on [α],
    and the [com] to [s] at [s]; coercion, the [com] with an empty
    tube, has its premises when its base has the line's type at [r].

    Source: Written here, following C3's FillTyping.v
    (CartesianCircle), and through it C2's (CartesianGlue) and C1c's
    (CartesianPiSigma), whose statements and proofs hold unchanged over
    C4's judgments, for the filling and coercion of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 (pp. 442 and 444), which
    defines them by [com] and lists the three boundaries of filling
    (p. 442), two of which [fill_base] and [fill_tube] prove here; the
    third is [ComLaws.v]'s [fill_dsubst1].
    The lemmas are LibCubical's, taken at this rung's row of filling
    and coercion ([RowFillTyping.v]) by the functor of LibCubical's
    [FillTypingRow.v].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export KanTyping.
From Loquat.CartesianUniverses Require RowFillTyping.
From Loquat.LibCubical Require FillTypingRow.

Include Loquat.LibCubical.FillTypingRow.Make (Loquat.CartesianUniverses.RowFillTyping.R).
