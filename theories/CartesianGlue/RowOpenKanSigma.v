(** C2's row of the Kan operation at Σ types for open terms: the row of
    `RowOpenKanPath.v`, with C2's [com_sigma], its computations of size
    and substitution at Σ types, and the lemmas of C2's judgments and
    computability that `LibCubical/OpenKanSigmaRow.v`'s
    [OpenKanSigmaJudgments] takes, each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require SyntaxLaws.
From Loquat.CartesianGlue Require ComPiSigmaSteps ComPiSigmaTyping DimStability
  FillTyping Induction OpenComputability OpenConversion RowOpenKanPath Shapes Typing.
From Loquat.LibCubical Require OpenKanSigmaRow.

Module R <: Loquat.LibCubical.OpenKanSigmaRow.OpenKanSigmaJudgments.
  Include Loquat.CartesianGlue.RowOpenKanPath.R.
  Definition com_sigma := Loquat.CartesianGlue.Typing.com_sigma.
  Definition ty_size_sigma A B := eq_refl (ty_size (TSigma A B)).
  Definition dscons_comp_shift := Loquat.CartesianInterval.SyntaxLaws.dscons_comp dshift.
  Definition ty_dsubst1_subst1 := Loquat.CartesianGlue.ComPiSigmaTyping.ty_dsubst1_subst1.
  Definition ty_size_subst1 := Loquat.CartesianGlue.Shapes.ty_size_subst1.
  Definition ty_dsubst1_fill := Loquat.CartesianGlue.FillTyping.ty_dsubst1_fill.
  Definition tm_dsubst_com_sigma := Loquat.CartesianGlue.Induction.tm_dsubst_com_sigma.
  Definition T_snd := Loquat.CartesianGlue.Typing.T_snd.
  Definition E_com_sigma := Loquat.CartesianGlue.Typing.E_com_sigma.
  Definition has_ty_com_sigma := Loquat.CartesianGlue.ComPiSigmaTyping.has_ty_com_sigma.
  Definition com_sigma_fst := Loquat.CartesianGlue.ComPiSigmaSteps.com_sigma_fst.
  Definition com_sigma_snd := Loquat.CartesianGlue.ComPiSigmaSteps.com_sigma_snd.
  Definition kan_ok_fill := Loquat.CartesianGlue.FillTyping.kan_ok_fill nil.
  Definition kan_ok_sigma_fst := Loquat.CartesianGlue.ComPiSigmaTyping.kan_ok_sigma_fst.
  Definition kan_ok_sigma_snd := Loquat.CartesianGlue.ComPiSigmaTyping.kan_ok_sigma_snd.
  Definition fill_tube := Loquat.CartesianGlue.FillTyping.fill_tube nil.
  Definition wf_ctx_dshift := Loquat.CartesianGlue.DimStability.wf_ctx_dshift nil.
  Definition ocomp_proj := Loquat.CartesianGlue.OpenComputability.ocomp_proj.
  Definition ocompfam_stage := Loquat.CartesianGlue.OpenConversion.ocompfam_stage.
End R.
