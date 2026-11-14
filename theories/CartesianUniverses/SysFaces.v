(** Equality under a system's cofibration from the instances at its
    faces, for C4: two terms typed under cofibration hypotheses that
    entail the disjunction of a system's faces, and judgmentally equal
    at the instance of each face by its unifier, are judgmentally
    equal. Each face's unifier is entailed by the face, so the
    instance is equal to the term there ([tm_eq_unifier],
    [tm_eq_dsubst_conv]), and the faces' equalities join by
    [tm_eq_or]; types likewise join by [TE_split] ([ty_eq_faces]).
    Uniqueness of normal forms (NfOfUnique.v) relates the systems of a
    [glue]'s part, a Glue code's parts and a composition's tube so.
    Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Adapted from C3's SysFaces.v (CartesianCircle), for C4's
    judgments, the laws of systems read from SysLaws.v.

    The proofs are LibCubical's, taken at this rung's row
    ([RowSysFaces.v]) by the functor of LibCubical's [SysFacesRow.v].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export SysLaws.
From Loquat.CartesianUniverses Require RowSysFaces.
From Loquat.LibCubical Require SysFacesRow.

Include Loquat.LibCubical.SysFacesRow.Make (Loquat.CartesianUniverses.RowSysFaces.R).
