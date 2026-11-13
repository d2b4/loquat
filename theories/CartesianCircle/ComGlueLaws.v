(** Laws of the Glue forms of C3 under the three substitutions: the
    type of equivalences and the right side of the equation of [com]
    in Glue types commute with the substitution of dimension terms,
    with renaming and with the substitution of terms.

    Source: Written here: the lemmas of `LibCubical/ComGlueLaws.v`,
    whose header gives their sources, at C3's row of laws.

    System: CartesianCircle. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianCircle Require Export Induction.
From Loquat.CartesianCircle Require RowLaws.
From Loquat.LibCubical Require ComGlueLaws.

Include Loquat.LibCubical.ComGlueLaws.Make (Loquat.CartesianCircle.RowLaws.R)
  (Loquat.CartesianCircle.Equivalences) (Loquat.CartesianCircle.ComGlue).
