(** C3's row of instances and computable substitutions under binders:
    the row of `RowOpenSubst.v`, with C3's computable substitutions and
    families, the well-formedness of their targets, its computations
    through [var] and Π types, and the laws, rules and lemmas that
    `LibCubical/OpenInstancesRow.v`'s [OpenInstancesJudgments] takes,
    each bound to C3's own. `RowOpenTypeEq.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances Stability.
From Loquat.CartesianCircle Require ContextLaws DimStability Functionality Injectivity
  OpenConversion OpenSubst OpenTypes Renaming RowOpenSubst SubstLaws Substitution
  SyntaxLaws.
From Loquat.LibCubical Require OpenInstancesRow.

Module R <: Loquat.LibCubical.OpenInstancesRow.OpenInstancesJudgments.
  Include Loquat.CartesianCircle.RowOpenSubst.R.
  Definition osub := Loquat.CartesianCircle.OpenSubst.osub.
  Definition ocompfam := Loquat.CartesianCircle.OpenTypes.ocompfam.
  Definition ty_dsubst_pi sigma A B := eq_refl (ty_dsubst sigma (TPi A B)).
  Definition ty_subst_pi tau A B := eq_refl (ty_subst tau (TPi A B)).
  Definition osub_def := Loquat.CartesianCircle.OpenSubst.osub_def.
  Definition osub_wf := Loquat.CartesianCircle.OpenSubst.osub_wf.
  Definition ocompfam_def Gamma A B := eq_refl (ocompfam Gamma A B).
  Definition sat_shift := Loquat.CartesianInterval.Instances.sat_shift.
  Definition sat_comp := Loquat.CartesianInterval.Instances.sat_comp.
  Definition sat_le := Loquat.CartesianInterval.Instances.sat_le.
  Definition cof_le_shift := Loquat.CartesianInterval.Stability.cof_le_shift.
  Definition cof_le_cons := Loquat.CartesianInterval.Stability.cof_le_cons.
  Definition dctx_dscons_dshift := Loquat.CartesianCircle.ContextLaws.dctx_dscons_dshift.
  Definition ty_dsubst_dup_dscons := Loquat.CartesianCircle.ContextLaws.ty_dsubst_dup_dscons.
  Definition tm_dsubst_dscons_dshift := Loquat.CartesianCircle.ContextLaws.tm_dsubst_dscons_dshift.
  Definition tm_ren_ext := Loquat.CartesianCircle.SyntaxLaws.tm_ren_ext.
  Definition tm_subst_ext := Loquat.CartesianCircle.SubstLaws.tm_subst_ext.
  Definition ty_subst1_up := Loquat.CartesianCircle.SubstLaws.ty_subst1_up.
  Definition wf_pi_inv := Loquat.CartesianCircle.Injectivity.wf_pi_inv.
  Definition wf_ctx_cof_weaken := Loquat.CartesianCircle.Renaming.wf_ctx_cof_weaken.
  Definition wf_ty_ren := Loquat.CartesianCircle.Renaming.wf_ty_ren.
  Definition subst_ok_dshift := Loquat.CartesianCircle.Substitution.subst_ok_dshift.
  Definition subst_ok_cof := Loquat.CartesianCircle.Substitution.subst_ok_cof.
  Definition ty_eq_subst1_arg := Loquat.CartesianCircle.Functionality.ty_eq_subst1_arg.
  Definition osub_ok := Loquat.CartesianCircle.OpenSubst.osub_ok.
  Definition osub_dsubst := Loquat.CartesianCircle.OpenSubst.osub_dsubst.
  Definition osub_ren := Loquat.CartesianCircle.OpenSubst.osub_ren.
  Definition osub_scons := Loquat.CartesianCircle.OpenSubst.osub_scons.
  Definition wf_ty_os := Loquat.CartesianCircle.OpenSubst.wf_ty_os.
  Definition ocompfam_stage := Loquat.CartesianCircle.OpenConversion.ocompfam_stage.
  Definition wf_ctx_dshift_cofs := Loquat.CartesianCircle.DimStability.wf_ctx_dshift.
  Definition wf_ty_dsubst_nil := Loquat.CartesianCircle.DimStability.wf_ty_dsubst.
End R.
