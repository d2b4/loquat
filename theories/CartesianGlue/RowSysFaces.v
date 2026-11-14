(** C2's row of equality under a system's cofibration from the
    instances at its faces: the row of `RowOpenTermsGlue.v`, with C1a's faces,
    their unifiers, the definition of [sys_ok], and the
    laws, rules and lemmas that `LibCubical/SysFacesRow.v`'s
    [SysFacesJudgments] takes, each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each law of a definition holds by
    [eq_refl].

    System: CartesianGlue. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Entailment Faces.
From Loquat.CartesianGlue Require Presupposition Representatives RowOpenTermsGlue.
From Loquat.LibCubical Require SysFacesRow.

Module R <: Loquat.LibCubical.SysFacesRow.SysFacesJudgments.
  Include Loquat.CartesianGlue.RowOpenTermsGlue.R.
  Definition proper := Loquat.CartesianInterval.Faces.proper.
  Definition face_mgu := Loquat.CartesianInterval.Faces.face_mgu.
  Definition sys_ok := Loquat.CartesianGlue.Representatives.sys_ok.
  Definition entails_unifier_def phi theta := eq_refl (entails_unifier phi theta).
  Definition sys_ok_def k u := eq_refl (sys_ok k u).
  Definition entails_head := Loquat.CartesianInterval.Entailment.entails_head.
  Definition sys_ok_glue := Loquat.CartesianGlue.Representatives.sys_ok_glue.
  Definition has_ty_wf_ctx := Loquat.CartesianGlue.Presupposition.has_ty_wf_ctx.
End R.
