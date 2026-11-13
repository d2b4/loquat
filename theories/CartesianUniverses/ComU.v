(** The right side of the composition of C4's universes: the paper's
    Glue type along a system of codes over [α ∨ r = r'], with the
    equivalence [e] that transports the identity's along the line of
    [coe], and their laws under the three substitutions.

    Source: Written here: the definitions and lemmas of
    `LibCubical/ComU.v`, whose header gives their sources, at C4's row
    of laws.

    System: CartesianUniverses. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export IdentityEquiv.
From Loquat.CartesianUniverses Require RowLaws.
From Loquat.LibCubical Require ComU.

Include Loquat.LibCubical.ComU.Make (Loquat.CartesianUniverses.RowLaws.R)
  (Loquat.CartesianUniverses.Equivalences) (Loquat.CartesianUniverses.ComGlue)
  (Loquat.CartesianUniverses.ComGlueLaws) (Loquat.CartesianUniverses.IdentityEquiv).
