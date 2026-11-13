(** Equivalences in C2, the types that Glue types take their
    equivalences from: contractibility, homotopy fibers and Voevodsky's
    equivalences, as types of C2's syntax.

    Source: Written here: the definitions of `LibCubical/Equivalences.v`,
    whose header gives their sources, at C2's row.

    System: CartesianGlue. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianGlue Require Export Syntax.
From Loquat.CartesianGlue Require Row.
From Loquat.LibCubical Require Equivalences.

Include Loquat.LibCubical.Equivalences.Make (Loquat.CartesianGlue.Row.R).
