(** Non-degeneracy of C5 from the completeness of its normalization by
    evaluation, by the route of C4's Consistency.v. If [true] and
    [false] were equal at the booleans in the empty context,
    completeness (NbeCompleteness.v) would read both back, at some fuel
    each, to one normal form; but at any fuel that reads them back at
    all, they read back to themselves. This gives non-degeneracy, not
    canonicity: a composition at the booleans whose cofibration does
    not hold is neutral, even in the empty context, whose terms may
    name dimensions. Part (a) of C5's Cons; part (b), that no closed
    term has the empty type, is open.

    Source: Written here, following C4's Consistency.v
    (CartesianUniverses), which follows C3's, C2's and C1c's, and the
    experiment "Consistency from Dec, on C1c"
    (docs/experiments/consistency-from-dec.md).
    The theorem and its proof are LibCubical's, taken at this rung's
    row of consistency ([RowConsistency.v]) by the functor of
    LibCubical's [ConsistencyRow.v].

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require RowConsistency.
From Loquat.LibCubical Require ConsistencyRow.

Include Loquat.LibCubical.ConsistencyRow.Make (Loquat.CartesianTarget.RowConsistency.R).
