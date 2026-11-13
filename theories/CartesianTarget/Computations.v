(** Computations of C5's normalization by evaluation: values indexed by
    the fuel, and environments of them; their monotonicity in the fuel
    and their cofinal order; evaluation, [unglue], application, the
    projections, path application and readback lifted to them.

    Source: Written here, following C4's Computations.v
    (CartesianUniverses), which holds unchanged over C5's readings.

    The definitions and lemmas are given by the functor of LibCubical's
    [ComputationsRow.v], taken at this rung's row
    ([RowComputations.v]); [vunglue_at_env], which the functor takes as
    a law, is in ReadingLaws.v.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export ReadingLaws.
From Loquat.CartesianTarget Require RowComputations.
From Loquat.LibCubical Require ComputationsRow.

Include Loquat.LibCubical.ComputationsRow.Make (Loquat.CartesianTarget.RowComputations.R).
