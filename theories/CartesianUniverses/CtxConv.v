(** Judgments of C4 at an instance by a unifier: under cofibrations that
    entail [x = θ(x)] for every dimension variable [x], a judgment made
    without hypotheses in the context's image under [θ] holds in the
    context itself, and an equality made under hypotheses that those
    cofibrations entail likewise ([ty_eq_unifier_le]).

    Source: Written here, following C3's CtxConv.v (CartesianCircle),
    and through it C1c's CtxConv.v (CartesianPiSigma), whose statements
    and proofs hold unchanged over C4's judgments; and through it
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, MSCS 31, 2021,
    published version, §2.4 (equality reflection for dimensions,
    p. 439), from which DimConv.v derives that a type equals its image
    under [θ]. The proof substitutes each variable for itself, typed
    through that equality (Substitution.v).

    The lemmas are LibCubical.UnifierInst's, taken at this rung's row of
    the instances of judgments by a unifier ([RowCtxConv.v]) by the
    functors [Make] and [MakeLe] of LibCubical's [CtxConvRow.v]; the
    well-formedness of the type of a variable, which the row takes, is
    in [Renaming.v].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export DimConv Substitution CofStability.
From Loquat.CartesianUniverses Require RowCtxConv.
From Loquat.LibCubical Require CtxConvRow.

Include Loquat.LibCubical.CtxConvRow.Make (Loquat.CartesianUniverses.RowCtxConv.R).
Include Loquat.LibCubical.CtxConvRow.MakeLe (Loquat.CartesianUniverses.RowCtxConv.R).
