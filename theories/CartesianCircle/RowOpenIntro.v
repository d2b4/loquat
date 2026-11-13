(** C3's row of the computability of the introductions of Σ and path
    types: the row of `RowOpenTerms.v`, with C3's computability
    of Σ and path terms, and the laws, rules and lemmas that
    `LibCubical/OpenIntroRow.v`'s [OpenIntroJudgments] takes, each
    bound to C3's own. With them, the substitution of dimensions in
    the typing and the equality of terms under any cofibrations, which
    `RowOpenKanPath.v` and `RowOpenTermsGlue.v` both take.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require ContextLaws DimStability Injectivity OpenComputability
  Presupposition RowOpenTerms Typing.
From Loquat.LibCubical Require OpenIntroRow.

Module R <: Loquat.LibCubical.OpenIntroRow.OpenIntroJudgments.
  Include Loquat.CartesianCircle.RowOpenTerms.R.
  Definition ty_dsubst1_dup := Loquat.CartesianCircle.ContextLaws.ty_dsubst1_dup.
  Definition tm_dsubst1_dup := Loquat.CartesianCircle.ContextLaws.tm_dsubst1_dup.
  Definition T_pair := Loquat.CartesianCircle.Typing.T_pair.
  Definition E_fst_beta := Loquat.CartesianCircle.Typing.E_fst_beta.
  Definition E_snd_beta := Loquat.CartesianCircle.Typing.E_snd_beta.
  Definition E_path_beta := Loquat.CartesianCircle.Typing.E_path_beta.
  Definition wf_sigma_inv := Loquat.CartesianCircle.Injectivity.wf_sigma_inv.
  Definition has_ty_wf_ty := Loquat.CartesianCircle.Presupposition.has_ty_wf_ty.
  Definition has_ty_dsubst_nil := Loquat.CartesianCircle.DimStability.has_ty_dsubst.
  Definition ocomp_sigma := Loquat.CartesianCircle.OpenComputability.ocomp_sigma.
  Definition ocomp_path := Loquat.CartesianCircle.OpenComputability.ocomp_path.
  Definition has_ty_dsubst_cof :=
    proj1 (proj2 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst)).
  Definition tm_eq_dsubst_cof :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst))).
End R.
