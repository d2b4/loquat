(** C2's row of the computability of the introductions of Σ and path
    types: the row of `RowFillTyping.v`, with C2's computability of
    open terms, its computations of dimension substitution through Σ
    types, and the laws, rules and lemmas that
    `LibCubical/OpenIntroRow.v`'s [OpenIntroJudgments] takes, each
    bound to C2's own. With them, the substitution of dimensions in
    the typing and the equality of terms under any cofibrations, which
    `RowOpenKanPath.v` and `RowOpenTermsGlue.v` both take, and C2's
    renamings and the stability of computability under them, which
    `RowOpenGlueRules.v` and `RowOpenKanPi.v` both take.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require ContextLaws DimStability Functionality Injectivity
  OpenComputability OpenConversion OpenInstances OpenStability OpenTypes Presupposition
  RowFillTyping SubstLaws Typing.
From Loquat.LibCubical Require OpenIntroRow.

Module R <: Loquat.LibCubical.OpenIntroRow.OpenIntroJudgments.
  Include Loquat.CartesianGlue.RowFillTyping.R.
  Definition ocompty := Loquat.CartesianGlue.OpenTypes.ocompty.
  Definition ocomp := Loquat.CartesianGlue.OpenComputability.ocomp.
  Definition ocompfam := Loquat.CartesianGlue.OpenTypes.ocompfam.
  Definition ty_dsubst_sigma sigma A B := eq_refl (ty_dsubst sigma (TSigma A B)).
  Definition ty_dsubst_subst1 := Loquat.CartesianGlue.SubstLaws.ty_dsubst_subst1.
  Definition ty_dsubst1_dup := Loquat.CartesianGlue.ContextLaws.ty_dsubst1_dup.
  Definition tm_dsubst1_dup := Loquat.CartesianGlue.ContextLaws.tm_dsubst1_dup.
  Definition T_pair := Loquat.CartesianGlue.Typing.T_pair.
  Definition E_fst_beta := Loquat.CartesianGlue.Typing.E_fst_beta.
  Definition E_snd_beta := Loquat.CartesianGlue.Typing.E_snd_beta.
  Definition E_path_beta := Loquat.CartesianGlue.Typing.E_path_beta.
  Definition wf_sigma_inv := Loquat.CartesianGlue.Injectivity.wf_sigma_inv.
  Definition has_ty_wf_ty := Loquat.CartesianGlue.Presupposition.has_ty_wf_ty.
  Definition tm_eq_has_ty := Loquat.CartesianGlue.Presupposition.tm_eq_has_ty.
  Definition wf_ctx_dsubst := Loquat.CartesianGlue.DimStability.wf_ctx_dsubst.
  Definition has_ty_dsubst_nil := Loquat.CartesianGlue.DimStability.has_ty_dsubst.
  Definition ty_eq_subst1_arg := Loquat.CartesianGlue.Functionality.ty_eq_subst1_arg.
  Definition ocompty_wf := Loquat.CartesianGlue.OpenTypes.ocompty_wf.
  Definition ocompty_sigma := Loquat.CartesianGlue.OpenTypes.ocompty_sigma.
  Definition ocompty_path := Loquat.CartesianGlue.OpenTypes.ocompty_path.
  Definition ocomp_sigma := Loquat.CartesianGlue.OpenComputability.ocomp_sigma.
  Definition ocomp_path := Loquat.CartesianGlue.OpenComputability.ocomp_path.
  Definition ocomp_typed := Loquat.CartesianGlue.OpenComputability.ocomp_typed.
  Definition ocompty_dsubst := Loquat.CartesianGlue.OpenStability.ocompty_dsubst.
  Definition ocomp_dsubst := Loquat.CartesianGlue.OpenStability.ocomp_dsubst.
  Definition ocompfam_here := Loquat.CartesianGlue.OpenInstances.ocompfam_here.
  Definition ocomp_conv := Loquat.CartesianGlue.OpenConversion.ocomp_conv.
  Definition ocomp_tm_eq := Loquat.CartesianGlue.OpenConversion.ocomp_tm_eq.
  Definition has_ty_dsubst_cof :=
    proj1 (proj2 (proj2 Loquat.CartesianGlue.DimStability.judg_dsubst)).
  Definition tm_eq_dsubst_cof :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianGlue.DimStability.judg_dsubst))).
  Definition ren_ok := Loquat.CartesianGlue.ContextLaws.ren_ok.
  Definition ocompty_ren := Loquat.CartesianGlue.OpenStability.ocompty_ren.
  Definition ocomp_ren := Loquat.CartesianGlue.OpenStability.ocomp_ren.
End R.
