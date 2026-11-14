(** Normalization for C3 under cofibration hypotheses: every term
    judged under hypotheses is judgmentally equal under them to a
    normal tree, nested systems that split over each disjunction of the
    hypotheses' normal forms in turn, with a normal form at each leaf,
    or [abort] where the face of the leaf is inconsistent; and every
    type, which has no systems, has a normal form on each face of the
    hypotheses. Each leaf is normalized at the most general unifier of
    its face, which satisfies the hypotheses, and brought back under
    the face by CtxConv.v.

    Source: Written here, following C2's NormalTrees.v (CartesianGlue),
    whose statements and proofs hold unchanged over C3's judgments;
    through it, following C1c's NormalTrees.v (CartesianPiSigma), whose
    trees and their construction this restates for C2's judgments, and
    through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Remark 4.18 (p. 23), where a judgment under a
    cofibration follows from the judgment at each irreducible face below
    it, obtained at the face's substitution and substituted back. The
    faces are the choices of CartesianInterval's Decision.v, and their
    unifiers those of its Unifiers.v. Departure from C1c: a leaf is
    normal at the shape of the type's instance at the face's unifier,
    which the face entails, not at the type's own shape, since a Glue
    type's shape records its cofibration (NormalForms.v).

    The trees and theorems are LibCubical's, taken at this rung's row
    ([RowNormalTrees.v]) by the functor of LibCubical's
    [NormalTreesRow.v].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require Export Normalization CtxConv KanSystems.
From Loquat.CartesianCircle Require RowNormalTrees.
From Loquat.LibCubical Require NormalTreesRow.

Include Loquat.LibCubical.NormalTreesRow.Make (Loquat.CartesianCircle.RowNormalTrees.R).
