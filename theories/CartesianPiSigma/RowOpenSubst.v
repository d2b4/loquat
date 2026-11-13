(** C1c's row of computable substitutions: the row of
    `RowFillTyping.v`, with C1c's computability of open types and terms,
    its renamings, and the computations, laws, rules and lemmas that
    `LibCubical/OpenSubstRow.v`'s [OpenSubstJudgments] takes, each bound
    to C1c's own. `RowOpenIntro.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianPiSigma Require ContextLaws DimStability OpenComputability
  OpenStability OpenTypes Reflection Renaming RowFillTyping SubstLaws Substitution Syntax
  Typing.
From Loquat.LibCubical Require OpenSubstRow.

Module R <: Loquat.LibCubical.OpenSubstRow.OpenSubstJudgments.
  Include Loquat.CartesianPiSigma.RowFillTyping.R.
  Definition ocompty := Loquat.CartesianPiSigma.OpenTypes.ocompty.
  Definition ocomp := Loquat.CartesianPiSigma.OpenComputability.ocomp.
  Definition wf_ctx_dsubst := Loquat.CartesianPiSigma.DimStability.wf_ctx_dsubst.
  Definition ocompty_wf := Loquat.CartesianPiSigma.OpenTypes.ocompty_wf.
  Definition ocomp_typed := Loquat.CartesianPiSigma.OpenComputability.ocomp_typed.
  Definition ocomp_dsubst := Loquat.CartesianPiSigma.OpenStability.ocomp_dsubst.
  Definition ren_ok := Loquat.CartesianPiSigma.ContextLaws.ren_ok.
  Definition ocomp_ren := Loquat.CartesianPiSigma.OpenStability.ocomp_ren.
  Definition ocompty_ren := Loquat.CartesianPiSigma.OpenStability.ocompty_ren.
  Definition sat := Loquat.CartesianInterval.Instances.sat.
  Definition up := Loquat.CartesianPiSigma.Syntax.up.
  Definition dlift_def tau := eq_refl (dlift tau).
  Definition up_0 tau := eq_refl (up tau 0).
  Definition up_S tau n := eq_refl (up tau (S n)).
  Definition dctx_dshift := Loquat.CartesianPiSigma.ContextLaws.dctx_dshift.
  Definition ren_ok_shift := Loquat.CartesianPiSigma.ContextLaws.ren_ok_shift.
  Definition ty_subst_ext := Loquat.CartesianPiSigma.SubstLaws.ty_subst_ext.
  Definition ty_subst_up_shift := Loquat.CartesianPiSigma.SubstLaws.ty_subst_up_shift.
  Definition C_cons := Loquat.CartesianPiSigma.Typing.C_cons.
  Definition wf_ty_inst := Loquat.CartesianPiSigma.Renaming.wf_ty_inst.
  Definition has_ty_inst := Loquat.CartesianPiSigma.Renaming.has_ty_inst.
  Definition ty_eq_inst := Loquat.CartesianPiSigma.Renaming.ty_eq_inst.
  Definition tm_eq_inst := Loquat.CartesianPiSigma.Renaming.tm_eq_inst.
  Definition wf_ty_subst := proj1 (proj2 Loquat.CartesianPiSigma.Substitution.judg_subst).
  Definition reflect_var := Loquat.CartesianPiSigma.Reflection.reflect_var.
End R.
