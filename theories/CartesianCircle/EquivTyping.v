(** Equal types of equivalences in C3: [contractible], [hfiber] and
    [equiv] of equal types are equal, and a homotopy fiber of a typed
    function at a typed point is a type. For the inversion of equalities
    of Glue types (Injectivity.v), whose equivalences are compared at
    equal types.

    Source: Written here, for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 (pp. 442–443); C2's
    [EquivTyping.v] (CartesianGlue).

    The lemmas are LibCubical.EquivTyping's, taken at this rung's row of
    equal types of equivalences ([RowEquivTyping.v]) by the functor of
    LibCubical's [EquivTypingRow.v]; the context that a judgment
    presupposes, and weakening of an equality of types by a term
    variable and by a dimension, which the row takes, are in
    [Renaming.v].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require Export Substitution.
From Loquat.CartesianCircle Require RowEquivTyping.
From Loquat.LibCubical Require EquivTypingRow.

Include Loquat.LibCubical.EquivTypingRow.Make (Loquat.CartesianCircle.RowEquivTyping.R).
