(** Laws of the Glue forms of C5 under the three substitutions: the
    type of equivalences and the right side of the equation of [com]
    in Glue types commute with the substitution of dimension terms,
    with renaming and with the substitution of terms.

    Source: Written here: the lemmas of `LibCubical/ComGlueLaws.v`,
    whose header gives their sources, at C5's row of laws.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export ComLaws ComGlue.
From Loquat.CartesianTarget Require RowLaws.
From Loquat.LibCubical Require ComGlueLaws.

Include Loquat.LibCubical.ComGlueLaws.Make (Loquat.CartesianTarget.RowLaws.R)
  (Loquat.CartesianTarget.Equivalences) (Loquat.CartesianTarget.ComGlue).
