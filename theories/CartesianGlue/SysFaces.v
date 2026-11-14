(** Equality under a system's cofibration from the instances at its
    faces, for C2: two terms typed under cofibration hypotheses that
    entail the disjunction of a system's faces, and judgmentally equal
    at the instance of each face by its unifier, are judgmentally
    equal. Each face's unifier is entailed by the face, so the
    instance is equal to the term there ([tm_eq_unifier],
    [tm_eq_dsubst_conv]), and the faces' equalities join by
    [tm_eq_or]; types likewise join by [TE_split] ([ty_eq_faces]).
    Uniqueness of normal forms (NfOfUnique.v) relates the
    systems of a [glue]'s part and of a composition's tube so. Part
    (d6b4) of C2's Dec (docs/plans/c2-dec.md); [ty_eq_faces], which
    relates the parts [T] of two normal Glue types, part (l3) of
    docs/plans/c2-plainness.md.

    Source: Written here, after C2's FaceDecision.v, which decides
    equality under cofibration hypotheses from the instances at all
    their faces; here the faces are a system's.

    The proofs are LibCubical's, taken at this rung's row
    ([RowSysFaces.v]) by the functor of LibCubical's [SysFacesRow.v].

    System: CartesianGlue. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianGlue Require Export Representatives.
From Loquat.CartesianGlue Require RowSysFaces.
From Loquat.LibCubical Require SysFacesRow.

Include Loquat.LibCubical.SysFacesRow.Make (Loquat.CartesianGlue.RowSysFaces.R).
