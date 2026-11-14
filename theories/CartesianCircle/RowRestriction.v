(** C3's row of judgments under a restriction: the row of
    `RowCtxConv.v`, with C1a's equations, normal forms, faces, unifiers
    and instances, the laws by which [disj] and [choices] compute, and
    C3's stability of judgments under substitutions of dimensions, its
    rules and laws, which `LibCubical/RestrictionRow.v`'s
    [RestrictionJudgments] takes, each bound to C3's own.
    `RowKanTyping.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each law holds by [eq_refl].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Decision Instances Normal Semantics Unifiers.
From Loquat.CartesianCircle Require CofStability CtxConv DimConv DimStability RowCtxConv Typing.
From Loquat.LibCubical Require RestrictionRow.

Module R <: Loquat.LibCubical.RestrictionRow.RestrictionJudgments.
  Include Loquat.CartesianCircle.RowCtxConv.R.
  Definition eqn := Loquat.CartesianInterval.Normal.eqn.
  Definition eqc := Loquat.CartesianInterval.Normal.eqc.
  Definition disj := Loquat.CartesianInterval.Normal.disj.
  Definition nf := Loquat.CartesianInterval.Normal.nf.
  Definition choices := Loquat.CartesianInterval.Decision.choices.
  Definition disj_nil := eq_refl (disj nil).
  Definition disj_cons e es := eq_refl (disj (cons e es)).
  Definition choices_nil := eq_refl (choices nil).
  Definition choices_cons := Loquat.CartesianInterval.Decision.choices_cons.
  Definition entails_nf_all := Loquat.CartesianInterval.Decision.entails_nf_all.
  Definition cof_le_app := Loquat.CartesianInterval.Unifiers.cof_le_app.
  Definition face_unifier := Loquat.CartesianInterval.Unifiers.face_unifier.
  Definition sat_le := Loquat.CartesianInterval.Instances.sat_le.
  Definition sat_entails := Loquat.CartesianInterval.Instances.sat_entails.
  Definition csubst_cbot sigma := eq_refl (csubst sigma cbot).
  Definition consistent := Loquat.CartesianInterval.Semantics.consistent.
  Definition wf_ty_cof_cons := Loquat.CartesianCircle.CofStability.wf_ty_cof_cons.
  Definition has_ty_cof_weaken := Loquat.CartesianCircle.CofStability.has_ty_cof_weaken.
  Definition wf_ty_dsubst := proj1 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst).
  Definition has_ty_dsubst := proj1 (proj2 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst)).
  Definition tm_eq_dsubst := proj2 (proj2 (proj2 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst))).
  Definition ty_eq_dsubst :=
    proj1 (proj2 (proj2 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst))).
  Definition ty_eq_unifier := Loquat.CartesianCircle.CtxConv.ty_eq_unifier.
  Definition tm_eq_unifier := Loquat.CartesianCircle.CtxConv.tm_eq_unifier.
  Definition tm_eq_dsubst_conv := Loquat.CartesianCircle.DimConv.tm_eq_dsubst_conv.
  Definition C_nil := Loquat.CartesianCircle.Typing.C_nil.
  Definition W_bool := Loquat.CartesianCircle.Typing.W_bool.
  Definition T_true := Loquat.CartesianCircle.Typing.T_true.
  Definition T_false := Loquat.CartesianCircle.Typing.T_false.
  Definition TE_sym := Loquat.CartesianCircle.Typing.TE_sym.
  Definition TE_trans := Loquat.CartesianCircle.Typing.TE_trans.
  Definition TE_absurd := Loquat.CartesianCircle.Typing.TE_absurd.
  Definition TE_split := Loquat.CartesianCircle.Typing.TE_split.
End R.
