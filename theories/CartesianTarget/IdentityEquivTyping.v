(** The identity equivalence of any type of C5, typed: [contractible]
    and [equiv] well-formed, and the identity equivalence [id_equiv A]
    of [IdentityEquiv.v] in [equiv A A], which the typing of [com_u]
    (ComU.v) needs at any type.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443); C3's [IdentityEquiv.v] (CartesianCircle),
    whose typing at [bool] these lemmas state at any type.

    C4's [IdentityEquivTyping.v] (CartesianUniverses) holds unchanged over C5's
    judgments.

    The lemmas are LibCubical.IdentityEquivTyping's, taken at this
    rung's row of the typing of the identity equivalence
    ([RowIdentityEquivTyping.v]) by the functor of LibCubical's
    [IdentityEquivTypingRow.v]; the laws of its syntax that the row
    takes are in [IdentityTyping.v].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Export IdentityTyping.
From Loquat.CartesianTarget Require RowIdentityEquivTyping.
From Loquat.LibCubical Require IdentityEquivTypingRow.

Include Loquat.LibCubical.IdentityEquivTypingRow.Make (Loquat.CartesianTarget.RowIdentityEquivTyping.R).
