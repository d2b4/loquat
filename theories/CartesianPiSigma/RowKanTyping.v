(** C1c's row of the typing of compositions: the row of `RowTyping.v`,
    with C1a's substitutions of cofibrations, shifts and entailed
    unifiers, C1c's compositions, the computations and laws of its
    substitutions of dimensions, and the rules and lemmas that
    `LibCubical/KanTyping.v` takes, the fields of `LibCubical/KanTypingRow.v`'s
    [KanTypingJudgments], each bound to C1c's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianPiSigma. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Stability Stages Syntax SyntaxLaws Unifiers Unify.
From Loquat.CartesianPiSigma Require ContextLaws DimConv DimStability Injectivity KanSystems RowTyping Syntax SyntaxLaws Typing.
From Loquat.LibCubical Require KanTypingRow.

Module R <: Loquat.LibCubical.KanTypingRow.KanTypingJudgments.
  Include Loquat.CartesianPiSigma.RowTyping.R.
  Definition cshift := Loquat.CartesianInterval.Syntax.cshift.
  Definition com := Loquat.CartesianPiSigma.Syntax.com.
  Definition dins1 := Loquat.CartesianInterval.Syntax.dins1.
  Definition dswap := Loquat.CartesianInterval.Syntax.dswap.
  Definition dpin1 := Loquat.CartesianInterval.Syntax.dpin1.
  Definition csubst := Loquat.CartesianInterval.Syntax.csubst.
  Definition cshift_ctx := Loquat.CartesianInterval.Syntax.cshift_ctx.
  Definition entails_unifier := Loquat.CartesianInterval.Unify.entails_unifier.
  Definition dsubst_d0 sigma := eq_refl (dsubst sigma d0).
  Definition dsubst_d1 sigma := eq_refl (dsubst sigma d1).
  Definition dins1_S n := eq_refl (dins1 (S n)).
  Definition dswap_SS n := eq_refl (dswap (S (S n))).
  Definition cshift_def a := eq_refl (cshift a).
  Definition cshift_ctx_def phi := eq_refl (cshift_ctx phi).
  Definition ty_dsubst_path sigma A a0 a1 := eq_refl (ty_dsubst sigma (TPath A a0 a1)).
  Definition cshift_com_path_cof a :=
    eq_refl (cshift (cor (cshift a) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)))).
  Definition csubst_ext := Loquat.CartesianInterval.SyntaxLaws.csubst_ext.
  Definition csubst_comp := Loquat.CartesianInterval.SyntaxLaws.csubst_comp.
  Definition map_csubst_id := Loquat.CartesianInterval.Stages.map_csubst_id.
  Definition csubst_up_shift := Loquat.CartesianInterval.SyntaxLaws.csubst_up_shift.
  Definition cshift_ctx_dsubst := Loquat.CartesianInterval.Stability.cshift_ctx_dsubst.
  Definition dins1_dswap := Loquat.CartesianInterval.SyntaxLaws.dins1_dswap.
  Definition dins1_dpin1 := Loquat.CartesianInterval.SyntaxLaws.dins1_dpin1.
  Definition unifier_pin1 := Loquat.CartesianInterval.Unifiers.unifier_pin1.
  Definition dctx_id := Loquat.CartesianPiSigma.ContextLaws.dctx_id.
  Definition dshift_ctx_dsubst := Loquat.CartesianPiSigma.ContextLaws.dshift_ctx_dsubst.
  Definition ty_dsubst_dsubst1 := Loquat.CartesianPiSigma.SyntaxLaws.ty_dsubst_dsubst1.
  Definition tm_dsubst_dsubst1 := Loquat.CartesianPiSigma.SyntaxLaws.tm_dsubst_dsubst1.
  Definition wf_ty_dsubst := proj1 (proj2 Loquat.CartesianPiSigma.DimStability.judg_dsubst).
  Definition has_ty_dsubst := proj1 (proj2 (proj2 Loquat.CartesianPiSigma.DimStability.judg_dsubst)).
  Definition tm_eq_dsubst := proj2 (proj2 (proj2 (proj2 Loquat.CartesianPiSigma.DimStability.judg_dsubst))).
  Definition T_com := Loquat.CartesianPiSigma.Typing.T_com.
  Definition TE_sym := Loquat.CartesianPiSigma.Typing.TE_sym.
  Definition ty_eq_dsubst_conv := Loquat.CartesianPiSigma.DimConv.ty_eq_dsubst_conv.
  Definition wf_ty_incl := Loquat.CartesianPiSigma.KanSystems.wf_ty_incl.
  Definition wf_path_inv := Loquat.CartesianPiSigma.Injectivity.wf_path_inv.
  Definition split3_typed := Loquat.CartesianPiSigma.KanSystems.split3_typed.
  Definition split3_ends := Loquat.CartesianPiSigma.KanSystems.split3_ends.
End R.
