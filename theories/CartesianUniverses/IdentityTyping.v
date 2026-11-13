(** The centre and the contraction of each homotopy fiber of the
    identity of any type of C4, typed, which the identity equivalence
    ([IdentityEquivTyping.v]) and the typing of [com_u] (ComU.v) need.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (contractible types, homotopy fibers and
    equivalences, pp. 442–443); C3's [IdentityFibers.v] (CartesianCircle),
    whose typing at [bool] these lemmas state at any type.

    The lemmas are proved by the functor of LibCubical's
    [IdentityTypingRow.v], taken at this rung's row
    ([RowIdentityTyping.v]).

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export IdentityFiber IdentitySquare.
From Loquat.CartesianUniverses Require RowIdentityTyping.
From Loquat.LibCubical Require IdentityTypingRow.

Include Loquat.LibCubical.IdentityTypingRow.Make (Loquat.CartesianUniverses.RowIdentityTyping.R).
