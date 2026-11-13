(** C3's row of the computability of the introductions of Σ and path
    types: the row of `RowFillTyping.v`, with C3's computability of
    open terms, its computations of dimension substitution through Σ
    types, and the laws, rules and lemmas that
    `LibCubical/OpenIntroRow.v`'s [OpenIntroJudgments] takes, each
    bound to C3's own. With them, the substitution of dimensions in
    the typing and the equality of terms under any cofibrations, which
    `RowOpenKanPath.v` and `RowOpenTermsGlue.v` both take, and C3's
    renamings and the stability of computability under them, which
    `RowOpenGlueRules.v` and `RowOpenKanPi.v` both take.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require ContextLaws DimStability Functionality Injectivity
  OpenComputability OpenConversion OpenInstances OpenStability OpenTypes Presupposition
  RowFillTyping SubstLaws Typing.
From Loquat.LibCubical Require OpenIntroRow.

Module R <: Loquat.LibCubical.OpenIntroRow.OpenIntroJudgments.
  Include Loquat.CartesianCircle.RowFillTyping.R.
  Definition ocompty := Loquat.CartesianCircle.OpenTypes.ocompty.
  Definition ocomp := Loquat.CartesianCircle.OpenComputability.ocomp.
  Definition ocompfam := Loquat.CartesianCircle.OpenTypes.ocompfam.
  Definition ty_dsubst_sigma sigma A B := eq_refl (ty_dsubst sigma (TSigma A B)).
  Definition ty_dsubst_subst1 := Loquat.CartesianCircle.SubstLaws.ty_dsubst_subst1.
  Definition ty_dsubst1_dup := Loquat.CartesianCircle.ContextLaws.ty_dsubst1_dup.
  Definition tm_dsubst1_dup := Loquat.CartesianCircle.ContextLaws.tm_dsubst1_dup.
  Definition T_pair := Loquat.CartesianCircle.Typing.T_pair.
  Definition E_fst_beta := Loquat.CartesianCircle.Typing.E_fst_beta.
  Definition E_snd_beta := Loquat.CartesianCircle.Typing.E_snd_beta.
  Definition E_path_beta := Loquat.CartesianCircle.Typing.E_path_beta.
  Definition wf_sigma_inv := Loquat.CartesianCircle.Injectivity.wf_sigma_inv.
  Definition has_ty_wf_ty := Loquat.CartesianCircle.Presupposition.has_ty_wf_ty.
  Definition tm_eq_has_ty := Loquat.CartesianCircle.Presupposition.tm_eq_has_ty.
  Definition wf_ctx_dsubst := Loquat.CartesianCircle.DimStability.wf_ctx_dsubst.
  Definition has_ty_dsubst_nil := Loquat.CartesianCircle.DimStability.has_ty_dsubst.
  Definition ty_eq_subst1_arg := Loquat.CartesianCircle.Functionality.ty_eq_subst1_arg.
  Definition ocompty_wf := Loquat.CartesianCircle.OpenTypes.ocompty_wf.
  Definition ocompty_sigma := Loquat.CartesianCircle.OpenTypes.ocompty_sigma.
  Definition ocompty_path := Loquat.CartesianCircle.OpenTypes.ocompty_path.
  Definition ocomp_sigma := Loquat.CartesianCircle.OpenComputability.ocomp_sigma.
  Definition ocomp_path := Loquat.CartesianCircle.OpenComputability.ocomp_path.
  Definition ocomp_typed := Loquat.CartesianCircle.OpenComputability.ocomp_typed.
  Definition ocompty_dsubst := Loquat.CartesianCircle.OpenStability.ocompty_dsubst.
  Definition ocomp_dsubst := Loquat.CartesianCircle.OpenStability.ocomp_dsubst.
  Definition ocompfam_here := Loquat.CartesianCircle.OpenInstances.ocompfam_here.
  Definition ocomp_conv := Loquat.CartesianCircle.OpenConversion.ocomp_conv.
  Definition ocomp_tm_eq := Loquat.CartesianCircle.OpenConversion.ocomp_tm_eq.
  Definition has_ty_dsubst_cof :=
    proj1 (proj2 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst)).
  Definition tm_eq_dsubst_cof :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst))).
  Definition ren_ok := Loquat.CartesianCircle.ContextLaws.ren_ok.
  Definition ocompty_ren := Loquat.CartesianCircle.OpenStability.ocompty_ren.
  Definition ocomp_ren := Loquat.CartesianCircle.OpenStability.ocomp_ren.
End R.
