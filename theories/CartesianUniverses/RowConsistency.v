(** C4's row of consistency: the row of `RowTyping.v`, with C4's
    booleans, its normalization function and the completeness theorem,
    and the computations that `LibCubical/ConsistencyRow.v`'s
    [ConsistencyJudgments] takes, each bound to C4's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianUniverses. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require Evaluation NbeCompleteness RowTyping Syntax.
From Loquat.LibCubical Require ConsistencyRow.

Module R <: Loquat.LibCubical.ConsistencyRow.ConsistencyJudgments.
  Include Loquat.CartesianUniverses.RowTyping.R.
  Definition TBool := Loquat.CartesianUniverses.Syntax.TBool.
  Definition ttrue := Loquat.CartesianUniverses.Syntax.ttrue.
  Definition tfalse := Loquat.CartesianUniverses.Syntax.tfalse.
  Definition norm := Loquat.CartesianUniverses.Evaluation.norm.
  Definition nbe_complete := Loquat.CartesianUniverses.NbeCompleteness.nbe_complete.
  Definition norm_0 Gamma A t := eq_refl (norm 0 Gamma A t).
  Definition norm_true n := eq_refl (norm (S n) nil TBool ttrue).
  Definition norm_false n := eq_refl (norm (S n) nil TBool tfalse).
  Definition true_false : ttrue <> tfalse := ltac:(discriminate).
End R.
