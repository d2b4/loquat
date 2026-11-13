(** The homotopy fiber of the identity of any type of C4, [fibX], and
    its laws under the substitutions, with the laws of the identity
    equivalence's types: what the rows of IdentityTyping.v and
    IdentityEquivTyping.v take.

    Source: Written here: the definitions and lemmas of
    `LibCubical/IdentityFiber.v`, whose header gives their sources, at
    C4's row of laws.

    System: CartesianUniverses. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export IdentityEquiv.
From Loquat.CartesianUniverses Require RowLaws.
From Loquat.LibCubical Require IdentityFiber.

Include Loquat.LibCubical.IdentityFiber.Make (Loquat.CartesianUniverses.RowLaws.R)
  (Loquat.CartesianUniverses.Equivalences) (Loquat.CartesianUniverses.ComGlue)
  (Loquat.CartesianUniverses.ComGlueLaws) (Loquat.CartesianUniverses.IdentityEquiv).
