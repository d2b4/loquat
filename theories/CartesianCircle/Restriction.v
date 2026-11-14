(** Judgments of C3 under a restriction, from their instances:
    judgments at an instance of dimensions that satisfies their
    cofibrations; equalities of terms, and of types, under [φ] from
    those on each face of [φ]; and two types, or two terms, well typed
    under [φ] in any context are judgmentally equal there when every
    substitution of dimensions that makes [φ] hold makes them equal.

    Source: Written here, following C2's Restriction.v (CartesianGlue),
    and through it C1c's Restriction.v
    (CartesianPiSigma), whose case analysis on the faces this restates
    for C3's judgments, and whose equality from instances, stated there
    for closed terms, is stated here for types and terms in any context,
    each instance substituted back along a face's unifier through
    CtxConv.v; the judgments at an instance follow C1c's OpenSubst.v.
    Through them, Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Remark 4.18 (p. 23): a judgment under [φ] follows
    from its instances at the irreducible faces of [φ], each
    substituted back along the face. The faces are the choices of one
    equation from the normal form of each cofibration of [φ], and the
    substitution of a face is its most general unifier, both from C1a
    ([Decision.v], [Normal.v], [Unifiers.v]); the cases are joined by
    systems, through [E_split_eta] and [E_split], and for types [TE_split].

    The lemmas are LibCubical's, taken at this rung's row
    ([RowRestriction.v]) by the functor of LibCubical's
    [RestrictionRow.v].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require Export DimConv KanSystems CtxConv.
From Loquat.CartesianCircle Require RowRestriction.
From Loquat.LibCubical Require RestrictionRow.

Include Loquat.LibCubical.RestrictionRow.Make (Loquat.CartesianCircle.RowRestriction.R).
