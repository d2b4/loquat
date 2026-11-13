(** The type [is_equiv T B f] of C5's proofs that a function is an
    equivalence, typed: well-formed, the family of [equiv T B] over
    functions, and equal at equal types and equal functions; a function
    paired with such a proof is an equivalence; and the identity's
    proof is equal at equal codes, which the typing of [com_u]
    ([ComUTyping.v]) needs.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 (Voevodsky's equivalences, p. 443). The
    equalities come from [EquivTyping.v]'s, for the types, and from
    [Functionality.v], for the function and the code.

    The lemmas are LibCubical.IsEquivTyping's, taken at this rung's row
    of the typing of [is_equiv] ([RowIsEquivTyping.v]) by the functor
    of LibCubical's [IsEquivTypingRow.v]; the laws of [is_equiv] under
    single substitution that the row takes are in [IdentitySquare.v].

    C4's [IsEquivTyping.v] (CartesianUniverses) holds unchanged over C5's
    judgments.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Export IdentityEquivTyping Functionality.
From Loquat.CartesianTarget Require RowIsEquivTyping.
From Loquat.LibCubical Require IsEquivTypingRow.

Include Loquat.LibCubical.IsEquivTypingRow.Make (Loquat.CartesianTarget.RowIsEquivTyping.R).
