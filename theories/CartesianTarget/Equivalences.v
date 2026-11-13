(** Equivalences in C5, the types that Glue types take their
    equivalences from: contractibility, homotopy fibers and Voevodsky's
    equivalences, as types of C5's syntax.

    Source: Written here: the definitions of `LibCubical/Equivalences.v`,
    whose header gives their sources, at C5's row.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export Syntax.
From Loquat.CartesianTarget Require Row.
From Loquat.LibCubical Require Equivalences.

Include Loquat.LibCubical.Equivalences.Make (Loquat.CartesianTarget.Row.R).
