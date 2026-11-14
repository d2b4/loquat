(** C2's row of computable substitutions: the row of
    `RowComGlueTyping.v` (since 2026-11-13; of `RowWeakGlueTyping.v`,
    `RowFiberTyping.v`, and of `RowFillTyping.v` before), with C2's
    computability of open types and terms, its renamings, and the
    computations, laws, rules and lemmas that
    `LibCubical/OpenSubstRow.v`'s [OpenSubstJudgments] takes, each bound
    to C2's own. `RowOpenIntro.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require ContextLaws DimStability OpenComputability OpenStability
  OpenTypes Reflection Restriction RowComGlueTyping Substitution.
From Loquat.LibCubical Require OpenSubstRow.

Module R <: Loquat.LibCubical.OpenSubstRow.OpenSubstJudgments.
  Include Loquat.CartesianGlue.RowComGlueTyping.R.
  Definition ren_ok := Loquat.CartesianGlue.ContextLaws.ren_ok.
  Definition ocompty := Loquat.CartesianGlue.OpenTypes.ocompty.
  Definition ocomp := Loquat.CartesianGlue.OpenComputability.ocomp.
  Definition wf_ctx_dsubst := Loquat.CartesianGlue.DimStability.wf_ctx_dsubst.
  Definition ocompty_wf := Loquat.CartesianGlue.OpenTypes.ocompty_wf.
  Definition ocomp_typed := Loquat.CartesianGlue.OpenComputability.ocomp_typed.
  Definition ocomp_dsubst := Loquat.CartesianGlue.OpenStability.ocomp_dsubst.
  Definition ocomp_ren := Loquat.CartesianGlue.OpenStability.ocomp_ren.
  Definition ocompty_ren := Loquat.CartesianGlue.OpenStability.ocompty_ren.
  Definition dlift_def tau := eq_refl (dlift tau).
  Definition ren_ok_shift := Loquat.CartesianGlue.ContextLaws.ren_ok_shift.
  Definition wf_ty_inst := Loquat.CartesianGlue.Restriction.wf_ty_inst.
  Definition has_ty_inst := Loquat.CartesianGlue.Restriction.has_ty_inst.
  Definition tm_eq_inst := Loquat.CartesianGlue.Restriction.tm_eq_inst.
  Definition wf_ty_subst := proj1 (proj2 Loquat.CartesianGlue.Substitution.judg_subst).
  Definition reflect_var := Loquat.CartesianGlue.Reflection.reflect_var.
End R.
