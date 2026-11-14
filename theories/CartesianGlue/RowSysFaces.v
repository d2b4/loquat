(** C2's row of equality under a system's cofibration from the
    instances at its faces: the row of `RowOpenTermsGlue.v`, with C1a's faces,
    their disjunction and unifiers, the definition of [sys_ok], and the
    laws, rules and lemmas that `LibCubical/SysFacesRow.v`'s
    [SysFacesJudgments] takes, each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each law of a definition holds by
    [eq_refl].

    System: CartesianGlue. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Entailment Faces Normal.
From Loquat.CartesianGlue Require CtxConv DimConv Presupposition Representatives
  RowOpenTermsGlue Typing.
From Loquat.LibCubical Require SysFacesRow.

Module R <: Loquat.LibCubical.SysFacesRow.SysFacesJudgments.
  Include Loquat.CartesianGlue.RowOpenTermsGlue.R.
  Definition eqn := Loquat.CartesianInterval.Normal.eqn.
  Definition eqc := Loquat.CartesianInterval.Normal.eqc.
  Definition disj := Loquat.CartesianInterval.Normal.disj.
  Definition proper := Loquat.CartesianInterval.Faces.proper.
  Definition face_mgu := Loquat.CartesianInterval.Faces.face_mgu.
  Definition sys_ok := Loquat.CartesianGlue.Representatives.sys_ok.
  Definition disj_nil := eq_refl (disj nil).
  Definition disj_cons e es := eq_refl (disj (cons e es)).
  Definition entails_unifier_def phi theta := eq_refl (entails_unifier phi theta).
  Definition sys_ok_def k u := eq_refl (sys_ok k u).
  Definition entails_head := Loquat.CartesianInterval.Entailment.entails_head.
  Definition sys_ok_glue := Loquat.CartesianGlue.Representatives.sys_ok_glue.
  Definition C_nil := Loquat.CartesianGlue.Typing.C_nil.
  Definition TE_absurd := Loquat.CartesianGlue.Typing.TE_absurd.
  Definition TE_split := Loquat.CartesianGlue.Typing.TE_split.
  Definition has_ty_wf_ctx := Loquat.CartesianGlue.Presupposition.has_ty_wf_ctx.
  Definition tm_eq_unifier := Loquat.CartesianGlue.CtxConv.tm_eq_unifier.
  Definition ty_eq_unifier := Loquat.CartesianGlue.CtxConv.ty_eq_unifier.
  Definition tm_eq_dsubst_conv := Loquat.CartesianGlue.DimConv.tm_eq_dsubst_conv.
End R.
