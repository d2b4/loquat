(** C3's row of the typing of compositions: the row of `RowCtxConv.v`,
    with C1a's substitutions of cofibrations, shifts and entailed
    unifiers, the computations and laws of its substitutions of
    dimensions, and the rules and lemmas that `LibCubical/KanTyping.v`
    takes, the fields of `LibCubical/KanTypingRow.v`'s
    [KanTypingJudgments], each bound to C3's own. With them, the shift
    of dimensions in contexts and the equality of types at an instance,
    which `RowPathInversion.v` and `RowOpenSubst.v` both take, and the
    composition of substitutions of dimensions in contexts, which
    `RowPathInversion.v` and `RowOpenInstances.v` both take, and the
    substitution of one dimension in an equality of types, which
    `RowPathInversion.v` and `RowOpenTypeEqGlue.v` both take, and the
    substitution of one dimension in a type, which `RowPathInversion.v`
    and `RowComGlueTyping.v` both take.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Stability Stages Syntax SyntaxLaws Unifiers.
From Loquat.CartesianCircle Require ContextLaws DimStability Injectivity KanSystems
  Restriction RowCtxConv Typing.
From Loquat.LibCubical Require KanTypingRow.

Module R <: Loquat.LibCubical.KanTypingRow.KanTypingJudgments.
  Include Loquat.CartesianCircle.RowCtxConv.R.
  Definition dins1 := Loquat.CartesianInterval.Syntax.dins1.
  Definition dswap := Loquat.CartesianInterval.Syntax.dswap.
  Definition dpin1 := Loquat.CartesianInterval.Syntax.dpin1.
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
  Definition cshift_ctx_dsubst := Loquat.CartesianInterval.Stability.cshift_ctx_dsubst.
  Definition dins1_dswap := Loquat.CartesianInterval.SyntaxLaws.dins1_dswap.
  Definition dins1_dpin1 := Loquat.CartesianInterval.SyntaxLaws.dins1_dpin1.
  Definition unifier_pin1 := Loquat.CartesianInterval.Unifiers.unifier_pin1.
  Definition dctx_id := Loquat.CartesianCircle.ContextLaws.dctx_id.
  Definition dshift_ctx_dsubst := Loquat.CartesianCircle.ContextLaws.dshift_ctx_dsubst.
  Definition wf_ty_dsubst := proj1 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst).
  Definition has_ty_dsubst := proj1 (proj2 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst)).
  Definition tm_eq_dsubst := proj2 (proj2 (proj2 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst))).
  Definition T_com := Loquat.CartesianCircle.Typing.T_com.
  Definition TE_sym := Loquat.CartesianCircle.Typing.TE_sym.
  Definition wf_ty_incl := Loquat.CartesianCircle.KanSystems.wf_ty_incl.
  Definition wf_path_inv := Loquat.CartesianCircle.Injectivity.wf_path_inv.
  Definition split3_typed := Loquat.CartesianCircle.KanSystems.split3_typed.
  Definition split3_ends := Loquat.CartesianCircle.KanSystems.split3_ends.
  Definition dctx_dshift := Loquat.CartesianCircle.ContextLaws.dctx_dshift.
  Definition ty_eq_inst := Loquat.CartesianCircle.Restriction.ty_eq_inst.
  Definition dctx_comp := Loquat.CartesianCircle.ContextLaws.dctx_comp.
  Definition ty_eq_dsubst1 := Loquat.CartesianCircle.DimStability.ty_eq_dsubst1.
  Definition wf_ty_dsubst1 := Loquat.CartesianCircle.DimStability.wf_ty_dsubst1.
End R.
