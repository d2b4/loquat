(** Laws of the Glue forms of C2 under the three substitutions: the
    type of equivalences and the right side of the equation of [com]
    in Glue types commute with the substitution of dimension terms,
    with renaming and with the substitution of terms.

    Source: Written here: the lemmas of `LibCubical/ComGlueLaws.v`,
    whose header gives their sources, at C2's row of laws.

    System: CartesianGlue. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianGlue Require Export Induction.
From Loquat.CartesianGlue Require RowLaws.
From Loquat.LibCubical Require ComGlueLaws.

Include Loquat.LibCubical.ComGlueLaws.Make (Loquat.CartesianGlue.RowLaws.R)
  (Loquat.CartesianGlue.Equivalences) (Loquat.CartesianGlue.ComGlue).
