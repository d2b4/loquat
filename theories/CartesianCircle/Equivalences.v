(** Equivalences in C3, the types that Glue types take their
    equivalences from: contractibility, homotopy fibers and Voevodsky's
    equivalences, as types of C3's syntax.

    Source: Written here: the definitions of `LibCubical/Equivalences.v`,
    whose header gives their sources, at C3's row.

    System: CartesianCircle. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianCircle Require Export Syntax.
From Loquat.CartesianCircle Require Row.
From Loquat.LibCubical Require Equivalences.

Include Loquat.LibCubical.Equivalences.Make (Loquat.CartesianCircle.Row.R).
