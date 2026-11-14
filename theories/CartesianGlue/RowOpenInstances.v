(** C2's row of instances and computable substitutions under binders:
    the row of `RowOpenSubst.v`, with C2's computable substitutions and
    families, the well-formedness of their targets, its computations
    through [var] and Π types, and the laws, rules and lemmas that
    `LibCubical/OpenInstancesRow.v`'s [OpenInstancesJudgments] takes,
    each bound to C2's own. `RowOpenTypeEq.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances Stability.
From Loquat.CartesianGlue Require ContextLaws DimStability Functionality Injectivity
  OpenConversion OpenSubst OpenTypes Renaming RowOpenSubst SubstLaws Substitution
  SyntaxLaws.
From Loquat.LibCubical Require OpenInstancesRow.

Module R <: Loquat.LibCubical.OpenInstancesRow.OpenInstancesJudgments.
  Include Loquat.CartesianGlue.RowOpenSubst.R.
  Definition osub := Loquat.CartesianGlue.OpenSubst.osub.
  Definition ocompfam := Loquat.CartesianGlue.OpenTypes.ocompfam.
  Definition ty_dsubst_pi sigma A B := eq_refl (ty_dsubst sigma (TPi A B)).
  Definition ty_subst_pi tau A B := eq_refl (ty_subst tau (TPi A B)).
  Definition osub_def := Loquat.CartesianGlue.OpenSubst.osub_def.
  Definition osub_wf := Loquat.CartesianGlue.OpenSubst.osub_wf.
  Definition ocompfam_def Gamma A B := eq_refl (ocompfam Gamma A B).
  Definition sat_shift := Loquat.CartesianInterval.Instances.sat_shift.
  Definition sat_comp := Loquat.CartesianInterval.Instances.sat_comp.
  Definition sat_le := Loquat.CartesianInterval.Instances.sat_le.
  Definition cof_le_shift := Loquat.CartesianInterval.Stability.cof_le_shift.
  Definition cof_le_cons := Loquat.CartesianInterval.Stability.cof_le_cons.
  Definition dctx_dscons_dshift := Loquat.CartesianGlue.ContextLaws.dctx_dscons_dshift.
  Definition ty_dsubst_dup_dscons := Loquat.CartesianGlue.ContextLaws.ty_dsubst_dup_dscons.
  Definition tm_dsubst_dscons_dshift := Loquat.CartesianGlue.ContextLaws.tm_dsubst_dscons_dshift.
  Definition tm_ren_ext := Loquat.CartesianGlue.SyntaxLaws.tm_ren_ext.
  Definition tm_subst_ext := Loquat.CartesianGlue.SubstLaws.tm_subst_ext.
  Definition ty_subst1_up := Loquat.CartesianGlue.SubstLaws.ty_subst1_up.
  Definition wf_pi_inv := Loquat.CartesianGlue.Injectivity.wf_pi_inv.
  Definition wf_ctx_cof_weaken := Loquat.CartesianGlue.Renaming.wf_ctx_cof_weaken.
  Definition wf_ty_ren := Loquat.CartesianGlue.Renaming.wf_ty_ren.
  Definition subst_ok_dshift := Loquat.CartesianGlue.Substitution.subst_ok_dshift.
  Definition subst_ok_cof := Loquat.CartesianGlue.Substitution.subst_ok_cof.
  Definition ty_eq_subst1_arg := Loquat.CartesianGlue.Functionality.ty_eq_subst1_arg.
  Definition osub_ok := Loquat.CartesianGlue.OpenSubst.osub_ok.
  Definition osub_dsubst := Loquat.CartesianGlue.OpenSubst.osub_dsubst.
  Definition osub_ren := Loquat.CartesianGlue.OpenSubst.osub_ren.
  Definition osub_scons := Loquat.CartesianGlue.OpenSubst.osub_scons.
  Definition wf_ty_os := Loquat.CartesianGlue.OpenSubst.wf_ty_os.
  Definition ocompfam_stage := Loquat.CartesianGlue.OpenConversion.ocompfam_stage.
  Definition wf_ctx_dshift_cofs := Loquat.CartesianGlue.DimStability.wf_ctx_dshift.
  Definition wf_ty_dsubst_nil := Loquat.CartesianGlue.DimStability.wf_ty_dsubst.
End R.
