(** C3's row of equality under hypotheses face by face: the row of
    `RowPrimes.v`, with C1a's unification, the lemma on the faces it
    solves and the decision of [Forall] on a list, and C3's judgments
    from the choices of faces, which `LibCubical/FaceDecisionRow.v`'s
    [FaceDecisionJudgments] takes, each bound to C3's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Decision Unifiers Unify.
From Loquat.CartesianCircle Require Restriction RowPrimes.
From Loquat.LibCubical Require FaceDecisionRow.

Module R <: Loquat.LibCubical.FaceDecisionRow.FaceDecisionJudgments.
  Include Loquat.CartesianCircle.RowPrimes.R.
  Definition solve := Loquat.CartesianInterval.Unify.solve.
  Definition face_solve := Loquat.CartesianInterval.Unifiers.face_solve.
  Definition Forall_in_dec := @Loquat.CartesianInterval.Decision.Forall_in_dec.
  Definition tm_eq_choices := Loquat.CartesianCircle.Restriction.tm_eq_choices.
  Definition ty_eq_choices := Loquat.CartesianCircle.Restriction.ty_eq_choices.
End R.
