(** The right side of the paper's equation for [com] in Glue types in
    C5, built in its steps: the fiber of an element of a Glue type, the
    extension of a partial element of a contractible type, weak glue,
    the incoherent composition, and its alignment, as terms of C5's
    syntax.

    Source: Written here: the definitions of `LibCubical/ComGlue.v`,
    whose header gives their sources, at C5's row.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export Equivalences.
From Loquat.CartesianTarget Require Row.
From Loquat.LibCubical Require ComGlue.

Include Loquat.LibCubical.ComGlue.Make (Loquat.CartesianTarget.Row.R)
  (Loquat.CartesianTarget.Equivalences).
