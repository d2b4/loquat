(** C1c's row of instances and computable substitutions under
    binders: the row of `RowOpenSubst.v`, with C1c's computable
    substitutions and families, its computations through [var] and Π
    types, and the laws, rules and lemmas that
    `LibCubical/OpenInstancesRow.v`'s [OpenInstancesJudgments] takes,
    each bound to C1c's own. `RowOpenIntro.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances Stability.
From Loquat.CartesianPiSigma Require ContextLaws DimStability Functionality Injectivity
  OpenConversion OpenSubst OpenTypes Renaming RowOpenSubst SubstLaws Substitution Syntax
  SyntaxLaws Typing.
From Loquat.LibCubical Require OpenInstancesRow.

Module R <: Loquat.LibCubical.OpenInstancesRow.OpenInstancesJudgments.
  Include Loquat.CartesianPiSigma.RowOpenSubst.R.
  Definition TPi := Loquat.CartesianPiSigma.Syntax.TPi.
  Definition ty_subst1 := Loquat.CartesianPiSigma.Syntax.ty_subst1.
  Definition osub := Loquat.CartesianPiSigma.OpenSubst.osub.
  Definition ocompfam := Loquat.CartesianPiSigma.OpenTypes.ocompfam.
  Definition tm_dsubst_var sigma n := eq_refl (tm_dsubst sigma (var n)).
  Definition tm_ren_var xi n := eq_refl (tm_ren xi (var n)).
  Definition ty_dsubst_pi sigma A B := eq_refl (ty_dsubst sigma (TPi A B)).
  Definition ty_ren_pi xi A B := eq_refl (ty_ren xi (TPi A B)).
  Definition ty_subst_pi tau A B := eq_refl (ty_subst tau (TPi A B)).
  Definition osub_def := Loquat.CartesianPiSigma.OpenSubst.osub_def.
  Definition ocompfam_def Gamma A B := eq_refl (ocompfam Gamma A B).
  Definition sat_shift := Loquat.CartesianInterval.Instances.sat_shift.
  Definition sat_comp := Loquat.CartesianInterval.Instances.sat_comp.
  Definition sat_le := Loquat.CartesianInterval.Instances.sat_le.
  Definition cof_le_shift := Loquat.CartesianInterval.Stability.cof_le_shift.
  Definition cof_le_cons := Loquat.CartesianInterval.Stability.cof_le_cons.
  Definition dctx_comp := Loquat.CartesianPiSigma.ContextLaws.dctx_comp.
  Definition dctx_dscons_dshift := Loquat.CartesianPiSigma.ContextLaws.dctx_dscons_dshift.
  Definition ty_dsubst_dup_dscons := Loquat.CartesianPiSigma.ContextLaws.ty_dsubst_dup_dscons.
  Definition tm_dsubst_dscons_dshift := Loquat.CartesianPiSigma.ContextLaws.tm_dsubst_dscons_dshift.
  Definition tm_dsubst_ren := Loquat.CartesianPiSigma.SyntaxLaws.tm_dsubst_ren.
  Definition tm_ren_comp := Loquat.CartesianPiSigma.SyntaxLaws.tm_ren_comp.
  Definition tm_ren_ext := Loquat.CartesianPiSigma.SyntaxLaws.tm_ren_ext.
  Definition tm_subst_ext := Loquat.CartesianPiSigma.SubstLaws.tm_subst_ext.
  Definition ty_subst1_up := Loquat.CartesianPiSigma.SubstLaws.ty_subst1_up.
  Definition W_pi := Loquat.CartesianPiSigma.Typing.W_pi.
  Definition wf_pi_inv := Loquat.CartesianPiSigma.Injectivity.wf_pi_inv.
  Definition wf_ctx_cof_weaken := Loquat.CartesianPiSigma.Renaming.wf_ctx_cof_weaken.
  Definition wf_ty_ren := Loquat.CartesianPiSigma.Renaming.wf_ty_ren.
  Definition subst_ok_dshift := Loquat.CartesianPiSigma.Substitution.subst_ok_dshift.
  Definition subst_ok_cof := Loquat.CartesianPiSigma.Substitution.subst_ok_cof.
  Definition ty_eq_subst1_arg := Loquat.CartesianPiSigma.Functionality.ty_eq_subst1_arg.
  Definition osub_ok := Loquat.CartesianPiSigma.OpenSubst.osub_ok.
  Definition osub_dsubst := Loquat.CartesianPiSigma.OpenSubst.osub_dsubst.
  Definition osub_ren := Loquat.CartesianPiSigma.OpenSubst.osub_ren.
  Definition osub_scons := Loquat.CartesianPiSigma.OpenSubst.osub_scons.
  Definition wf_ty_os := Loquat.CartesianPiSigma.OpenSubst.wf_ty_os.
  Definition ocompfam_stage := Loquat.CartesianPiSigma.OpenConversion.ocompfam_stage.
  Definition wf_ctx_dshift_cofs := Loquat.CartesianPiSigma.DimStability.wf_ctx_dshift.
  Definition wf_ty_dsubst_nil := Loquat.CartesianPiSigma.DimStability.wf_ty_dsubst.
End R.
