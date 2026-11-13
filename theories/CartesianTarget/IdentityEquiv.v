(** The identity equivalence of any type of C5, with the paper's
    [isEquiv], and their laws under the three substitutions.

    Source: Written here: the definitions and lemmas of
    `LibCubical/IdentityEquiv.v`, whose header gives their sources, at
    C5's row of laws; the example at bool, as in C3's file
    ([IdentityFibers.v], CartesianCircle), whose contraction of the
    fibers of the identity at bool this one is at any type.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Export ComGlueLaws.
From Loquat.CartesianTarget Require RowLaws.
From Loquat.LibCubical Require IdentityEquiv.

Include Loquat.LibCubical.IdentityEquiv.Make (Loquat.CartesianTarget.RowLaws.R)
  (Loquat.CartesianTarget.Equivalences) (Loquat.CartesianTarget.ComGlue)
  (Loquat.CartesianTarget.ComGlueLaws).

(** At [bool], the contraction is C3's, whose compositions are in
    [bool]. *)
Example contraction_bool :
  contraction TBool
  = lam (plam (pair (sq_at TBool (dvar 0) d0) (plam (sq_at TBool (dvar 1) (dvar 0))))).
Proof. reflexivity. Qed.
