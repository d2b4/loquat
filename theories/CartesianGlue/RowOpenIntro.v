(** C2's row of the computability of the introductions of Σ and path
    types: the row of `RowOpenTypeEq.v`, with C2's computability of
    Σ and path types and terms, and the laws, rules and lemmas that
    `LibCubical/OpenIntroRow.v`'s [OpenIntroJudgments] takes, each
    bound to C2's own. With them, the substitution of dimensions in
    the typing and the equality of terms under any cofibrations, which
    `RowOpenKanPath.v` and `RowOpenTermsGlue.v` both take.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require ContextLaws DimStability Injectivity OpenComputability
  OpenConversion OpenStability OpenTypes Presupposition RowOpenTypeEq SubstLaws Typing.
From Loquat.LibCubical Require OpenIntroRow.

Module R <: Loquat.LibCubical.OpenIntroRow.OpenIntroJudgments.
  Include Loquat.CartesianGlue.RowOpenTypeEq.R.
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
  Definition has_ty_dsubst_nil := Loquat.CartesianGlue.DimStability.has_ty_dsubst.
  Definition ocompty_path := Loquat.CartesianGlue.OpenTypes.ocompty_path.
  Definition ocomp_sigma := Loquat.CartesianGlue.OpenComputability.ocomp_sigma.
  Definition ocomp_path := Loquat.CartesianGlue.OpenComputability.ocomp_path.
  Definition ocompty_dsubst := Loquat.CartesianGlue.OpenStability.ocompty_dsubst.
  Definition ocomp_tm_eq := Loquat.CartesianGlue.OpenConversion.ocomp_tm_eq.
  Definition has_ty_dsubst_cof :=
    proj1 (proj2 (proj2 Loquat.CartesianGlue.DimStability.judg_dsubst)).
  Definition tm_eq_dsubst_cof :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianGlue.DimStability.judg_dsubst))).
End R.
