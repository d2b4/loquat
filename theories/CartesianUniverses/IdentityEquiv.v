(** The identity equivalence of any type of C4, with the paper's
    [isEquiv], and their laws under the three substitutions.

    Source: Written here: the definitions and lemmas of
    `LibCubical/IdentityEquiv.v`, whose header gives their sources, at
    C4's row of laws; the example at bool, as in C3's file
    ([IdentityFibers.v], CartesianCircle), whose contraction of the
    fibers of the identity at bool this one is at any type.

    System: CartesianUniverses. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export ComGlueLaws.
From Loquat.CartesianUniverses Require RowLaws.
From Loquat.LibCubical Require IdentityEquiv.

Include Loquat.LibCubical.IdentityEquiv.Make (Loquat.CartesianUniverses.RowLaws.R)
  (Loquat.CartesianUniverses.Equivalences) (Loquat.CartesianUniverses.ComGlue)
  (Loquat.CartesianUniverses.ComGlueLaws).

(** At [bool], the contraction is C3's, whose compositions are in
    [bool]. *)
Example contraction_bool :
  contraction TBool
  = lam (plam (pair (sq_at TBool (dvar 0) d0) (plam (sq_at TBool (dvar 1) (dvar 0))))).
Proof. reflexivity. Qed.
