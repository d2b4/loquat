(** The right side of the paper's equation for [com] in Glue types in
    C4, built in its steps: the fiber of an element of a Glue type, the
    extension of a partial element of a contractible type, weak glue,
    the incoherent composition, and its alignment, as terms of C4's
    syntax.

    Source: Written here: the definitions of `LibCubical/ComGlue.v`,
    whose header gives their sources, at C4's row.

    System: CartesianUniverses. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export Equivalences.
From Loquat.CartesianUniverses Require Row.
From Loquat.LibCubical Require ComGlue.

Include Loquat.LibCubical.ComGlue.Make (Loquat.CartesianUniverses.Row.R)
  (Loquat.CartesianUniverses.Equivalences).
