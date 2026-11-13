(** C1c's row of filling and coercion: the row of `RowKanTyping.v`,
    with C1a's shift of a dimension and its law of [dup dshift], C1c's
    shift of terms, filling, coercion and premises of [com], and the
    rules and lemmas that `LibCubical/FillTypingRow.v`'s
    [FillTypingJudgments] takes, each bound to C1c's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianPiSigma. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Stability Syntax SyntaxLaws.
From Loquat.CartesianPiSigma Require CofStability Induction KanTyping RowKanTyping
  Syntax SyntaxLaws Typing.
From Loquat.LibCubical Require FillTypingRow.

Module R <: Loquat.LibCubical.FillTypingRow.FillTypingJudgments.
  Include Loquat.CartesianPiSigma.RowKanTyping.R.
  Definition dshift_dim := Loquat.CartesianInterval.Syntax.dshift_dim.
  Definition tm_dshift := Loquat.CartesianPiSigma.Syntax.tm_dshift.
  Definition fill := Loquat.CartesianPiSigma.Syntax.fill.
  Definition coe := Loquat.CartesianPiSigma.Syntax.coe.
  Definition kan_ok := Loquat.CartesianPiSigma.KanTyping.kan_ok.
  Definition dshift_dim_def r := eq_refl (dshift_dim r).
  Definition cshift_cbot := eq_refl (cshift cbot).
  Definition dvar0_dup_dshift := Loquat.CartesianInterval.SyntaxLaws.dvar0_dup_dshift.
  Definition cof_le_tl := Loquat.CartesianInterval.Stability.cof_le_tl.
  Definition tm_dshift_def t := eq_refl (tm_dshift t).
  Definition fill_def A r a t b := eq_refl (fill A r a t b).
  Definition tm_dsubst1_abort r := eq_refl (tm_dsubst1 r abort).
  Definition coe_def A r r' b := eq_refl (coe A r r' b).
  Definition kan_ok_def phi Gamma A r r' a t b := eq_refl (kan_ok phi Gamma A r r' a t b).
  Definition tm_dsubst_id := Loquat.CartesianPiSigma.SyntaxLaws.tm_dsubst_id.
  Definition fill_dsubst1 := Loquat.CartesianPiSigma.Induction.fill_dsubst1.
  Definition kan_ok_dsubst := Loquat.CartesianPiSigma.KanTyping.kan_ok_dsubst.
  Definition has_ty_kan := Loquat.CartesianPiSigma.KanTyping.has_ty_kan.
  Definition has_ty_cof_weaken := Loquat.CartesianPiSigma.CofStability.has_ty_cof_weaken.
  Definition T_abort := Loquat.CartesianPiSigma.Typing.T_abort.
  Definition E_com_refl := Loquat.CartesianPiSigma.Typing.E_com_refl.
  Definition E_com_tube := Loquat.CartesianPiSigma.Typing.E_com_tube.
End R.
