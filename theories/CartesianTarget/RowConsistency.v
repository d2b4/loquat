(** C5's row of consistency: the row of `RowTyping.v` with C5's
    booleans, which that row does not name, its normalization function
    and the completeness theorem, and the computations that `LibCubical/ConsistencyRow.v`'s
    [ConsistencyJudgments] takes, each bound to C5's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Evaluation NbeCompleteness RowTyping.
From Loquat.LibCubical Require ConsistencyRow.

Module R <: Loquat.LibCubical.ConsistencyRow.ConsistencyJudgments.
  Include Loquat.CartesianTarget.RowTyping.R.
  Definition TBool := Loquat.CartesianTarget.Syntax.TBool.
  Definition ttrue := Loquat.CartesianTarget.Syntax.ttrue.
  Definition tfalse := Loquat.CartesianTarget.Syntax.tfalse.
  Definition norm := Loquat.CartesianTarget.Evaluation.norm.
  Definition nbe_complete := Loquat.CartesianTarget.NbeCompleteness.nbe_complete.
  Definition norm_0 Gamma A t := eq_refl (norm 0 Gamma A t).
  Definition norm_true n := eq_refl (norm (S n) nil TBool ttrue).
  Definition norm_false n := eq_refl (norm (S n) nil TBool tfalse).
  Definition true_false : ttrue <> tfalse := ltac:(discriminate).
End R.
