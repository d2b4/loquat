(** C4's row of equality under a system's cofibration from the
    instances at its faces: the row of `RowComPiSigmaSteps.v`, with C1a's faces,
    their disjunction and unifiers, the definition of [sys_ok], and the
    laws, rules and lemmas that `LibCubical/SysFacesRow.v`'s
    [SysFacesJudgments] takes, each bound to C4's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each law of a definition holds by
    [eq_refl].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Entailment Faces Instances Normal.
From Loquat.CartesianUniverses Require CtxConv DimConv Presupposition RowComPiSigmaSteps
  SysLaws Typing.
From Loquat.LibCubical Require SysFacesRow.

Module R <: Loquat.LibCubical.SysFacesRow.SysFacesJudgments.
  Include Loquat.CartesianUniverses.RowComPiSigmaSteps.R.
  Definition eqn := Loquat.CartesianInterval.Normal.eqn.
  Definition eqc := Loquat.CartesianInterval.Normal.eqc.
  Definition disj := Loquat.CartesianInterval.Normal.disj.
  Definition proper := Loquat.CartesianInterval.Faces.proper.
  Definition face_mgu := Loquat.CartesianInterval.Faces.face_mgu.
  Definition sat := Loquat.CartesianInterval.Instances.sat.
  Definition sys_ok := Loquat.CartesianUniverses.SysLaws.sys_ok.
  Definition disj_nil := eq_refl (disj nil).
  Definition disj_cons e es := eq_refl (disj (cons e es)).
  Definition entails_unifier_def phi theta := eq_refl (entails_unifier phi theta).
  Definition sys_ok_def k u := eq_refl (sys_ok k u).
  Definition entails_head := Loquat.CartesianInterval.Entailment.entails_head.
  Definition sys_ok_glue := Loquat.CartesianUniverses.SysLaws.sys_ok_glue.
  Definition C_nil := Loquat.CartesianUniverses.Typing.C_nil.
  Definition T_true := Loquat.CartesianUniverses.Typing.T_true.
  Definition T_false := Loquat.CartesianUniverses.Typing.T_false.
  Definition TE_absurd := Loquat.CartesianUniverses.Typing.TE_absurd.
  Definition TE_split := Loquat.CartesianUniverses.Typing.TE_split.
  Definition has_ty_wf_ty := Loquat.CartesianUniverses.Presupposition.has_ty_wf_ty.
  Definition tm_eq_unifier := Loquat.CartesianUniverses.CtxConv.tm_eq_unifier.
  Definition ty_eq_unifier := Loquat.CartesianUniverses.CtxConv.ty_eq_unifier.
  Definition tm_eq_dsubst_conv := Loquat.CartesianUniverses.DimConv.tm_eq_dsubst_conv.
End R.
