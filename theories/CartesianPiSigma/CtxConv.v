(** Judgments at an instance by a unifier: under cofibrations that
    entail [x = θ(x)] for every dimension variable [x], a judgment made
    without hypotheses in the context's image under [θ] holds in the
    context itself.

    Source: Written here, following C1b's CtxConv.v (CartesianPaths),
    for the normal systems of C1c (NormalSystems.v), which normalize a
    tube at the unifier of each equation of its cofibration and bring
    the result back under the equation; and through it Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, MSCS 31, 2021, published
    version, §2.4 (equality reflection for dimensions, p. 439), from
    which DimConv.v derives that a type equals its image under [θ]. The
    proof substitutes each variable for itself, typed through that
    equality (Substitution.v).

    The lemmas are LibCubical.UnifierInst's, taken at this rung's row of
    the instances of judgments by a unifier ([RowCtxConv.v]) by the
    functor [Make] of LibCubical's [CtxConvRow.v]; the well-formedness
    of the type of a variable, which the row takes, is in [Renaming.v].

    System: CartesianPiSigma. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianPiSigma Require Export DimConv Substitution CofStability.
From Loquat.CartesianPiSigma Require RowCtxConv.
From Loquat.LibCubical Require CtxConvRow.

Include Loquat.LibCubical.CtxConvRow.Make (Loquat.CartesianPiSigma.RowCtxConv.R).
