(** Laws of the Glue forms of C4 under the three substitutions: the
    type of equivalences and the right side of the equation of [com]
    in Glue types commute with the substitution of dimension terms,
    with renaming and with the substitution of terms.

    Source: Written here: the lemmas of `LibCubical/ComGlueLaws.v`,
    whose header gives their sources, at C4's row of laws.

    System: CartesianUniverses. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export ComLaws.
From Loquat.CartesianUniverses Require RowLaws.
From Loquat.LibCubical Require ComGlueLaws.

Include Loquat.LibCubical.ComGlueLaws.Make (Loquat.CartesianUniverses.RowLaws.R)
  (Loquat.CartesianUniverses.Equivalences) (Loquat.CartesianUniverses.ComGlue).
