(** C1c's row of the Kan operation at Π types for open terms: the row of
    `RowOpenKanPath.v`, with C1c's [com_pi], its computations of size,
    substitution and renaming at Π types and application, and the laws,
    rules and lemmas of C1c's judgments and computability that
    `LibCubical/OpenKanPiRow.v`'s [OpenKanPiJudgments] takes, each bound
    to C1c's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianPiSigma Require ComPiSigmaSteps ComPiSigmaTyping ContextLaws
  DimStability FillTyping Induction Model OpenComputability OpenConversion OpenKanSigma
  OpenStability OpenTypes RowOpenKanPath Syntax SyntaxLaws Typing.
From Loquat.LibCubical Require OpenKanPiRow.

Module R <: Loquat.LibCubical.OpenKanPiRow.OpenKanPiJudgments.
  Include Loquat.CartesianPiSigma.RowOpenKanPath.R.
  Definition TPi := Loquat.CartesianPiSigma.Syntax.TPi.
  Definition app := Loquat.CartesianPiSigma.Syntax.app.
  Definition com_pi := Loquat.CartesianPiSigma.Typing.com_pi.
  Definition ren_ok := Loquat.CartesianPiSigma.ContextLaws.ren_ok.
  Definition csubst_cbot sigma := eq_refl (csubst sigma cbot).
  Definition ty_size_pi A B := eq_refl (ty_size (TPi A B)).
  Definition ty_dsubst_pi sigma A B := eq_refl (ty_dsubst sigma (TPi A B)).
  Definition ty_ren_pi xi A B := eq_refl (ty_ren xi (TPi A B)).
  Definition tm_dsubst_app sigma t u := eq_refl (tm_dsubst sigma (app t u)).
  Definition kan_ok_target phi Gamma A r r' (r'' : dim) a t b :=
    eq_refl (kan_ok phi Gamma A r r' a t b).
  Definition consistent := Loquat.CartesianInterval.Semantics.consistent.
  Definition ty_dsubst1_subst1 := Loquat.CartesianPiSigma.ComPiSigmaTyping.ty_dsubst1_subst1.
  Definition ty_ren_id := Loquat.CartesianPiSigma.ContextLaws.ty_ren_id.
  Definition tm_ren_id := Loquat.CartesianPiSigma.ContextLaws.tm_ren_id.
  Definition tm_dsubst_ren := Loquat.CartesianPiSigma.SyntaxLaws.tm_dsubst_ren.
  Definition ty_ren_dsubst1 := Loquat.CartesianPiSigma.SyntaxLaws.ty_ren_dsubst1.
  Definition ty_size_subst1 := Loquat.CartesianPiSigma.Model.ty_size_subst1.
  Definition ty_size_ren := Loquat.CartesianPiSigma.Model.ty_size_ren.
  Definition tm_dsubst_com_pi := Loquat.CartesianPiSigma.Induction.tm_dsubst_com_pi.
  Definition tm_ren_com_pi := Loquat.CartesianPiSigma.Induction.tm_ren_com_pi.
  Definition T_app := Loquat.CartesianPiSigma.Typing.T_app.
  Definition E_com_pi := Loquat.CartesianPiSigma.Typing.E_com_pi.
  Definition has_ty_com_pi := Loquat.CartesianPiSigma.ComPiSigmaTyping.has_ty_com_pi.
  Definition com_pi_app := Loquat.CartesianPiSigma.ComPiSigmaSteps.com_pi_app.
  Definition kan_ok_coe := Loquat.CartesianPiSigma.FillTyping.kan_ok_coe nil.
  Definition kan_ok_pi_app := Loquat.CartesianPiSigma.ComPiSigmaSteps.kan_ok_pi_app.
  Definition kan_ok_ren := Loquat.CartesianPiSigma.ComPiSigmaSteps.kan_ok_ren.
  Definition ren_ok_id := Loquat.CartesianPiSigma.ContextLaws.ren_ok_id.
  Definition ren_ok_dsubst := Loquat.CartesianPiSigma.ContextLaws.ren_ok_dsubst.
  Definition ren_ok_dshift := Loquat.CartesianPiSigma.ContextLaws.ren_ok_dshift.
  Definition wf_ctx_dshift := Loquat.CartesianPiSigma.DimStability.wf_ctx_dshift nil.
  Definition ocompty_pi := Loquat.CartesianPiSigma.OpenTypes.ocompty_pi.
  Definition ocomp_pi := Loquat.CartesianPiSigma.OpenComputability.ocomp_pi.
  Definition ocompfam_stage := Loquat.CartesianPiSigma.OpenConversion.ocompfam_stage.
  Definition ocompty_ren := Loquat.CartesianPiSigma.OpenStability.ocompty_ren.
  Definition ocomp_ren := Loquat.CartesianPiSigma.OpenStability.ocomp_ren.
  Definition ocomp_app := Loquat.CartesianPiSigma.OpenComputability.ocomp_app.
  Definition ocomp_fill := Loquat.CartesianPiSigma.OpenKanSigma.ocomp_fill.
End R.
