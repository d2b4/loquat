(** Computations of C4's normalization by evaluation: values indexed by
    the fuel, and environments of them; their monotonicity in the fuel
    and their cofinal order; evaluation, [unglue], application, the
    projections, path application and readback lifted to them.

    Source: Written here, following C3's Computations.v
    (CartesianCircle), and through it C2's and C1c's, after Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, §3.2 (p. 21), whose evaluation is
    partial and defined by its graph. Departure for the universes: the
    projections are by fuel (Evaluation.v), so the projections of a
    computation read at its own fuel, and preserve the cofinal order
    only below a monotone computation, as path application does.

    The definitions and lemmas are given by the functor of LibCubical's
    [ComputationsRow.v], taken at this rung's row
    ([RowComputations.v]); [vunglue_at_env], which the functor takes as
    a law, is in ReadingLaws.v.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export ReadingLaws.
From Loquat.CartesianUniverses Require RowComputations.
From Loquat.LibCubical Require ComputationsRow.

Include Loquat.LibCubical.ComputationsRow.Make (Loquat.CartesianUniverses.RowComputations.R).
