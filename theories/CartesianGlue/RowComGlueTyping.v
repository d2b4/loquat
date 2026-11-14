(** C2's row of the typing of the Kan equation of Glue types: the row
    of `RowWeakGlueTyping.v`, with C2's incoherent and aligned
    compositions of Glue types, their definitions, the computations of
    dimension substitution through Glue types and [unglue] and the laws,
    rules and lemmas that `LibCubical/ComGlueTypingRow.v`'s
    [ComGlueJudgments] takes, each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianGlue. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require ComGlue ComGlueLaws FiberTyping FillTyping
  RowWeakGlueTyping Typing TypingInversion WeakGlueTyping.
From Loquat.CartesianInterval Require Entailment NormalEquiv Stability.
From Loquat.LibCubical Require ComGlueTypingRow.

Module R <: Loquat.LibCubical.ComGlueTypingRow.ComGlueJudgments.
  Include Loquat.CartesianGlue.RowWeakGlueTyping.R.
  Definition icom_glue := Loquat.CartesianGlue.ComGlue.icom_glue.
  Definition com_glue := Loquat.CartesianGlue.ComGlue.com_glue.
  Definition ty_dsubst1_glue r a T f B := eq_refl (ty_dsubst1 r (TGlue a T f B)).
  Definition tm_dsubst1_unglue r a f g := eq_refl (tm_dsubst1 r (unglue a f g)).
  Definition icom_glue_def a T f B r r' c t b := eq_refl (icom_glue a T f B r r' c t b).
  Definition com_glue_def a T f B r r' c t b := eq_refl (com_glue a T f B r r' c t b).
  Definition E_all_elim := Loquat.CartesianInterval.Entailment.E_all_elim.
  Definition E_transport := Loquat.CartesianInterval.Entailment.E_transport.
  Definition ceq_sym := Loquat.CartesianInterval.Entailment.dim_conv_sym.
  Definition entails_le := Loquat.CartesianInterval.Stability.entails_le.
  Definition entails_all_shift := Loquat.CartesianInterval.NormalEquiv.entails_all_shift.
  Definition ty_dsubst1_equiv r := Loquat.CartesianGlue.ComGlueLaws.ty_dsubst_equiv (dscons r dvar).
  Definition tm_dsubst1_split := Loquat.CartesianGlue.WeakGlueTyping.tm_dsubst1_split.
  Definition E_unglue := Loquat.CartesianGlue.Typing.E_unglue.
  Definition ty_eq_dim := Loquat.CartesianGlue.TypingInversion.ty_eq_dim.
  Definition tm_eq_dim := Loquat.CartesianGlue.TypingInversion.tm_eq_dim.
  Definition tm_eq_dim_cof := Loquat.CartesianGlue.TypingInversion.tm_eq_dim_cof.
  Definition has_ty_fill := Loquat.CartesianGlue.FillTyping.has_ty_fill.
  Definition fill_tube := Loquat.CartesianGlue.FillTyping.fill_tube.
  Definition fill_base := Loquat.CartesianGlue.FillTyping.fill_base.
  Definition has_ty_contr_extend := Loquat.CartesianGlue.FiberTyping.has_ty_contr_extend.
  Definition has_ty_glue_to_fiber := Loquat.CartesianGlue.FiberTyping.has_ty_glue_to_fiber.
  Definition has_ty_equiv_contr := Loquat.CartesianGlue.FiberTyping.has_ty_equiv_contr.
  Definition has_ty_wglue := Loquat.CartesianGlue.WeakGlueTyping.has_ty_wglue.
  Definition has_ty_equiv_fun := Loquat.CartesianGlue.FiberTyping.has_ty_equiv_fun.
End R.
