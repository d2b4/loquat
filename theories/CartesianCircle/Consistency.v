(** Consistency of C3 from the completeness of its normalization by
    evaluation, by the route of C1c's ConsistencyNbe.v. If [true] and
    [false] were equal at the booleans in the empty context,
    completeness (NbeCompleteness.v) would read both back, at some fuel
    each, to one normal form; but at any fuel that reads them back at
    all, they read back to themselves. The readback's one placeholder
    stands for the equivalence of a neutral [unglue], so it does not
    touch these two constants. This gives consistency, not
    canonicity (system map, C3's row; decisions.md, 2026-10-22).

    Source: Written here, following C2's Consistency.v (CartesianGlue),
    which follows C1c's ConsistencyNbe.v (CartesianPiSigma), the
    experiment "Consistency from Dec, on C1c"
    (docs/experiments/consistency-from-dec.md).
    The theorem and its proof are LibCubical's, taken at this rung's
    row of consistency ([RowConsistency.v]) by the functor of
    LibCubical's [ConsistencyRow.v].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require RowConsistency.
From Loquat.LibCubical Require ConsistencyRow.

Include Loquat.LibCubical.ConsistencyRow.Make (Loquat.CartesianCircle.RowConsistency.R).
