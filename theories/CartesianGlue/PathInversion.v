(** Inversion of the judgmental equality of path types of C2 under any
    cofibrations: two path types equal under [φ], each well formed
    there, have lines equal under [φ] weakened by the path's dimension,
    and equal endpoints. Injectivity.v gives the same only under
    cofibrations with the disjunction property, since under arbitrary
    ones a case split can make a Glue type equal to a path type on one
    side; here the equality is read at each stage that satisfies [φ],
    where no hypotheses are left, and the instances are joined again
    over the faces of [φ] (Restriction.v).

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23), through
    Restriction.v, at each instance by Injectivity.v's [path_eq_inv].
    The theorem and its proof are LibCubical's, taken at this rung's
    row of path inversion ([RowPathInversion.v]) by the functor of
    LibCubical's [PathInversionRow.v].

    System: CartesianGlue. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require Export Restriction.
From Loquat.CartesianGlue Require RowPathInversion.
From Loquat.LibCubical Require PathInversionRow.

Include Loquat.LibCubical.PathInversionRow.Make (Loquat.CartesianGlue.RowPathInversion.R).
