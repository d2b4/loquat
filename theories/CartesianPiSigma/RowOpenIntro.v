(** C1c's row of the computability of the introductions of Σ and path
    types: the row of `RowOpenInstances.v`, with C1c's Σ types, pairs,
    abstractions of a dimension and single substitution, its
    computability of families, its computations of dimension
    substitution through Σ types, pairs and abstractions, and the laws,
    rules and lemmas that `LibCubical/OpenIntroRow.v`'s
    [OpenIntroJudgments] takes, each bound to C1c's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianPiSigma Require ContextLaws DimStability OpenComputability
  OpenConversion OpenInstances OpenStability OpenTypes Presupposition RowOpenInstances
  Syntax Typing.
From Loquat.LibCubical Require OpenIntroRow.

Module R <: Loquat.LibCubical.OpenIntroRow.OpenIntroJudgments.
  Include Loquat.CartesianPiSigma.RowOpenInstances.R.
  Definition plam := Loquat.CartesianPiSigma.Syntax.plam.
  Definition ty_dsubst_sigma sigma A B := eq_refl (ty_dsubst sigma (TSigma A B)).
  Definition tm_dsubst_pair sigma t u := eq_refl (tm_dsubst sigma (pair t u)).
  Definition tm_dsubst_plam sigma t := eq_refl (tm_dsubst sigma (plam t)).
  Definition ty_dsubst1_dup := Loquat.CartesianPiSigma.ContextLaws.ty_dsubst1_dup.
  Definition tm_dsubst1_dup := Loquat.CartesianPiSigma.ContextLaws.tm_dsubst1_dup.
  Definition E_fst_beta := Loquat.CartesianPiSigma.Typing.E_fst_beta.
  Definition E_snd_beta := Loquat.CartesianPiSigma.Typing.E_snd_beta.
  Definition E_path_beta := Loquat.CartesianPiSigma.Typing.E_path_beta.
  Definition has_ty_wf_ty := Loquat.CartesianPiSigma.Presupposition.has_ty_wf_ty.
  Definition tm_eq_has_ty := Loquat.CartesianPiSigma.Presupposition.tm_eq_has_ty.
  Definition has_ty_dsubst_nil := Loquat.CartesianPiSigma.DimStability.has_ty_dsubst.
  Definition ocompty_sigma := Loquat.CartesianPiSigma.OpenTypes.ocompty_sigma.
  Definition ocompty_path := Loquat.CartesianPiSigma.OpenTypes.ocompty_path.
  Definition ocomp_sigma := Loquat.CartesianPiSigma.OpenComputability.ocomp_sigma.
  Definition ocomp_path := Loquat.CartesianPiSigma.OpenComputability.ocomp_path.
  Definition ocompty_dsubst := Loquat.CartesianPiSigma.OpenStability.ocompty_dsubst.
  Definition ocompfam_here := Loquat.CartesianPiSigma.OpenInstances.ocompfam_here.
  Definition ocomp_conv := Loquat.CartesianPiSigma.OpenConversion.ocomp_conv.
  Definition ocomp_tm_eq := Loquat.CartesianPiSigma.OpenConversion.ocomp_tm_eq.
End R.
