(** Equality under a system's cofibration from the instances at its
    faces, for C3: two terms typed under cofibration hypotheses that
    entail the disjunction of a system's faces, and judgmentally equal
    at the instance of each face by its unifier, are judgmentally
    equal. Each face's unifier is entailed by the face, so the
    instance is equal to the term there ([tm_eq_unifier],
    [tm_eq_dsubst_conv]), and the faces' equalities join by
    [tm_eq_or]; types likewise join by [TE_split] ([ty_eq_faces]).
    Uniqueness of normal forms (NfOfUnique.v) relates the systems of a
    [glue]'s part and of a composition's tube so, in the circle as at
    [bool]. Part (d6b) of C3's Dec (docs/plans/c3-dec.md);
    [ty_eq_faces], which relates the parts [T] of two normal Glue
    types, part (l3) of docs/plans/c3-plainness.md.

    Source: Written here, following C2's SysFaces.v (CartesianGlue),
    the laws of systems read from SysLaws.v.

    The proofs are LibCubical's, taken at this rung's row
    ([RowSysFaces.v]) by the functor of LibCubical's [SysFacesRow.v].

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianCircle Require Export SysLaws.
From Loquat.CartesianCircle Require RowSysFaces.
From Loquat.LibCubical Require SysFacesRow.

Include Loquat.LibCubical.SysFacesRow.Make (Loquat.CartesianCircle.RowSysFaces.R).
