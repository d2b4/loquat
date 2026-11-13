(** The homotopy fiber of the identity of any type of C5, [fibX], and
    its laws under the substitutions, with the laws of the identity
    equivalence's types: what the rows of IdentityTyping.v and
    IdentityEquivTyping.v take.

    Source: Written here: the definitions and lemmas of
    `LibCubical/IdentityFiber.v`, whose header gives their sources, at
    C5's row of laws.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export IdentityEquiv.
From Loquat.CartesianTarget Require RowLaws.
From Loquat.LibCubical Require IdentityFiber.

Include Loquat.LibCubical.IdentityFiber.Make (Loquat.CartesianTarget.RowLaws.R)
  (Loquat.CartesianTarget.Equivalences) (Loquat.CartesianTarget.ComGlue)
  (Loquat.CartesianTarget.ComGlueLaws) (Loquat.CartesianTarget.IdentityEquiv).
