(** The right side of the paper's equation for [com] in Glue types in
    C3, built in its steps: the fiber of an element of a Glue type, the
    extension of a partial element of a contractible type, weak glue,
    the incoherent composition, and its alignment, as terms of C3's
    syntax.

    Source: Written here: the definitions of `LibCubical/ComGlue.v`,
    whose header gives their sources, at C3's row.

    System: CartesianCircle. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianCircle Require Export Equivalences.
From Loquat.CartesianCircle Require Row.
From Loquat.LibCubical Require ComGlue.

Include Loquat.LibCubical.ComGlue.Make (Loquat.CartesianCircle.Row.R)
  (Loquat.CartesianCircle.Equivalences).
