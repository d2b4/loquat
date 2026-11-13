(** The right side of the paper's equation for [com] in Glue types in
    C2, built in its steps: the fiber of an element of a Glue type, the
    extension of a partial element of a contractible type, weak glue,
    the incoherent composition, and its alignment, as terms of C2's
    syntax.

    Source: Written here: the definitions of `LibCubical/ComGlue.v`,
    whose header gives their sources, at C2's row.

    System: CartesianGlue. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianGlue Require Export Equivalences.
From Loquat.CartesianGlue Require Row.
From Loquat.LibCubical Require ComGlue.

Include Loquat.LibCubical.ComGlue.Make (Loquat.CartesianGlue.Row.R)
  (Loquat.CartesianGlue.Equivalences).
