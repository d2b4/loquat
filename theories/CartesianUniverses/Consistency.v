(** Consistency of C4 from the completeness of its normalization by
    evaluation, by the route of C3's Consistency.v. If [true] and
    [false] were equal at the booleans in the empty context,
    completeness (NbeCompleteness.v) would read both back, at some fuel
    each, to one normal form; but at any fuel that reads them back at
    all, they read back to themselves. This gives consistency, not
    canonicity: a composition at the booleans whose cofibration does
    not hold is neutral (NfOf.v), even in the empty context, whose terms
    may name dimensions.

    Source: Written here, following C3's Consistency.v (CartesianCircle),
    which follows C2's (CartesianGlue) and C1c's ConsistencyNbe.v
    (CartesianPiSigma), the experiment "Consistency from Dec, on C1c"
    (docs/experiments/consistency-from-dec.md).
    The theorem and its proof are LibCubical's, taken at this rung's
    row of consistency ([RowConsistency.v]) by the functor of
    LibCubical's [ConsistencyRow.v].

    System: CartesianUniverses. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require RowConsistency.
From Loquat.LibCubical Require ConsistencyRow.

Include Loquat.LibCubical.ConsistencyRow.Make (Loquat.CartesianUniverses.RowConsistency.R).
