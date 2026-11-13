(** C3's row of the Kan operation at Σ types for open terms: the row of
    `RowOpenKanPath.v`, with C3's [com_sigma], its computations of size
    and substitution at Σ types, and the lemmas of C3's judgments and
    computability that `LibCubical/OpenKanSigmaRow.v`'s
    [OpenKanSigmaJudgments] takes, each bound to C3's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require SyntaxLaws.
From Loquat.CartesianCircle Require ComPiSigmaSteps ComPiSigmaTyping DimStability
  FillTyping Induction OpenComputability OpenConversion RowOpenKanPath Shapes Typing.
From Loquat.LibCubical Require OpenKanSigmaRow.

Module R <: Loquat.LibCubical.OpenKanSigmaRow.OpenKanSigmaJudgments.
  Include Loquat.CartesianCircle.RowOpenKanPath.R.
  Definition com_sigma := Loquat.CartesianCircle.Typing.com_sigma.
  Definition ty_size_sigma A B := eq_refl (ty_size (TSigma A B)).
  Definition dscons_comp_shift := Loquat.CartesianInterval.SyntaxLaws.dscons_comp dshift.
  Definition ty_dsubst1_subst1 := Loquat.CartesianCircle.ComPiSigmaTyping.ty_dsubst1_subst1.
  Definition ty_size_subst1 := Loquat.CartesianCircle.Shapes.ty_size_subst1.
  Definition ty_dsubst1_fill := Loquat.CartesianCircle.FillTyping.ty_dsubst1_fill.
  Definition tm_dsubst_com_sigma := Loquat.CartesianCircle.Induction.tm_dsubst_com_sigma.
  Definition T_snd := Loquat.CartesianCircle.Typing.T_snd.
  Definition E_com_sigma := Loquat.CartesianCircle.Typing.E_com_sigma.
  Definition has_ty_com_sigma := Loquat.CartesianCircle.ComPiSigmaTyping.has_ty_com_sigma.
  Definition com_sigma_fst := Loquat.CartesianCircle.ComPiSigmaSteps.com_sigma_fst.
  Definition com_sigma_snd := Loquat.CartesianCircle.ComPiSigmaSteps.com_sigma_snd.
  Definition kan_ok_fill := Loquat.CartesianCircle.FillTyping.kan_ok_fill nil.
  Definition kan_ok_sigma_fst := Loquat.CartesianCircle.ComPiSigmaTyping.kan_ok_sigma_fst.
  Definition kan_ok_sigma_snd := Loquat.CartesianCircle.ComPiSigmaTyping.kan_ok_sigma_snd.
  Definition fill_tube := Loquat.CartesianCircle.FillTyping.fill_tube nil.
  Definition wf_ctx_dshift := Loquat.CartesianCircle.DimStability.wf_ctx_dshift nil.
  Definition ocomp_proj := Loquat.CartesianCircle.OpenComputability.ocomp_proj.
  Definition ocompfam_stage := Loquat.CartesianCircle.OpenConversion.ocompfam_stage.
End R.
