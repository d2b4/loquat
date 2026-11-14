(** Judgmental equality in C3 under cofibration hypotheses, face by
    face: two terms typed under [φ] are equal exactly when, on each
    face of [φ] that C1a's unification solves, their instances at its
    unifier are equal under no hypotheses; the faces it does not solve
    are inconsistent. So a decision of equality under no hypotheses
    gives one under [φ], for terms and for types. Parts (d5) and (d7b)
    of C3's Dec (docs/plans/c3-dec.md): the decision of type equality by
    inversion (TypeDecision.v) compares the partial types and
    equivalences of two Glue types on their cofibration by these laws.

    Source: Written here, following C2's FaceDecision.v
    (CartesianGlue), which follows C1c's FaceDecision.v
    (CartesianPiSigma), after Sterling and Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Remark 48 (p. 12), which eliminates assumptions of
    cofibrations by left inversion, and Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23), whose faces
    and unifiers Restriction.v builds. As in C2, the deciders under
    [φ] take one under no hypotheses as an argument, which Decision.v
    gives; for every term since part (l6a) of
    docs/plans/c3-plainness.md, before which they were for plain terms
    (Plain.v).

    The deciders and theorems are LibCubical's, taken at this rung's
    row ([RowFaceDecision.v]) by the functor of LibCubical's
    [FaceDecisionRow.v].

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianCircle Require RowFaceDecision.
From Loquat.LibCubical Require FaceDecisionRow.

Include Loquat.LibCubical.FaceDecisionRow.Make (Loquat.CartesianCircle.RowFaceDecision.R).
