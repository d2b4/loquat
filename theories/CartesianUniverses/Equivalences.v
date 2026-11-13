(** Equivalences in C4, the types that Glue types take their
    equivalences from: contractibility, homotopy fibers and Voevodsky's
    equivalences, as types of C4's syntax.

    Source: Written here: the definitions of `LibCubical/Equivalences.v`,
    whose header gives their sources, at C4's row.

    System: CartesianUniverses. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export Syntax.
From Loquat.CartesianUniverses Require Row.
From Loquat.LibCubical Require Equivalences.

Include Loquat.LibCubical.Equivalences.Make (Loquat.CartesianUniverses.Row.R).
