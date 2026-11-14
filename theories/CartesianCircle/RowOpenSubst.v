(** C3's row of computable substitutions: the row of
    `RowComGlueTyping.v` (since 2026-11-13; of `RowWeakGlueTyping.v`,
    `RowFiberTyping.v`, and of `RowFillTyping.v` before), with C3's
    computability of open types and terms, its renamings, and the
    computations, laws, rules and lemmas that
    `LibCubical/OpenSubstRow.v`'s [OpenSubstJudgments] takes, each bound
    to C3's own. `RowOpenIntro.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require ContextLaws DimStability OpenComputability
  OpenStability OpenTypes Reflection Restriction RowComGlueTyping Substitution.
From Loquat.LibCubical Require OpenSubstRow.

Module R <: Loquat.LibCubical.OpenSubstRow.OpenSubstJudgments.
  Include Loquat.CartesianCircle.RowComGlueTyping.R.
  Definition ren_ok := Loquat.CartesianCircle.ContextLaws.ren_ok.
  Definition ocompty := Loquat.CartesianCircle.OpenTypes.ocompty.
  Definition ocomp := Loquat.CartesianCircle.OpenComputability.ocomp.
  Definition wf_ctx_dsubst := Loquat.CartesianCircle.DimStability.wf_ctx_dsubst.
  Definition ocompty_wf := Loquat.CartesianCircle.OpenTypes.ocompty_wf.
  Definition ocomp_typed := Loquat.CartesianCircle.OpenComputability.ocomp_typed.
  Definition ocomp_dsubst := Loquat.CartesianCircle.OpenStability.ocomp_dsubst.
  Definition ocomp_ren := Loquat.CartesianCircle.OpenStability.ocomp_ren.
  Definition ocompty_ren := Loquat.CartesianCircle.OpenStability.ocompty_ren.
  Definition dlift_def tau := eq_refl (dlift tau).
  Definition ren_ok_shift := Loquat.CartesianCircle.ContextLaws.ren_ok_shift.
  Definition wf_ty_inst := Loquat.CartesianCircle.Restriction.wf_ty_inst.
  Definition has_ty_inst := Loquat.CartesianCircle.Restriction.has_ty_inst.
  Definition tm_eq_inst := Loquat.CartesianCircle.Restriction.tm_eq_inst.
  Definition wf_ty_subst := proj1 (proj2 Loquat.CartesianCircle.Substitution.judg_subst).
  Definition reflect_var := Loquat.CartesianCircle.Reflection.reflect_var.
End R.
