(** The right side of the composition of C5's universes: the paper's
    Glue type along a system of codes over [α ∨ r = r'], with the
    equivalence [e] that transports the identity's along the line of
    [coe], and their laws under the three substitutions.

    Source: Written here: the definitions and lemmas of
    `LibCubical/ComU.v`, whose header gives their sources, at C5's row
    of laws.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export IdentityEquiv.
From Loquat.CartesianTarget Require RowLaws.
From Loquat.LibCubical Require ComU.

Include Loquat.LibCubical.ComU.Make (Loquat.CartesianTarget.RowLaws.R)
  (Loquat.CartesianTarget.Equivalences) (Loquat.CartesianTarget.ComGlue)
  (Loquat.CartesianTarget.ComGlueLaws) (Loquat.CartesianTarget.IdentityEquiv).
