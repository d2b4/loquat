(** C4's row of the typing of the Kan equation of Glue types: the row
    of `RowWeakGlueTyping.v`, with C4's incoherent and aligned
    compositions of Glue types, their definitions, the computations of
    dimension substitution through Glue types and [unglue] and the laws,
    rules and lemmas that `LibCubical/ComGlueTypingRow.v`'s
    [ComGlueJudgments] takes, each bound to C4's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require ComGlue ComGlueLaws DimStability FiberTyping
  FillTyping RowWeakGlueTyping Typing TypingInversion WeakGlueTyping.
From Loquat.CartesianInterval Require Entailment NormalEquiv Stability.
From Loquat.LibCubical Require ComGlueTypingRow.

Module R <: Loquat.LibCubical.ComGlueTypingRow.ComGlueJudgments.
  Include Loquat.CartesianUniverses.RowWeakGlueTyping.R.
  Definition icom_glue := Loquat.CartesianUniverses.ComGlue.icom_glue.
  Definition com_glue := Loquat.CartesianUniverses.ComGlue.com_glue.
  Definition ty_dsubst1_glue r a T f B := eq_refl (ty_dsubst1 r (TGlue a T f B)).
  Definition tm_dsubst1_unglue r a f g := eq_refl (tm_dsubst1 r (unglue a f g)).
  Definition icom_glue_def a T f B r r' c t b := eq_refl (icom_glue a T f B r r' c t b).
  Definition com_glue_def a T f B r r' c t b := eq_refl (com_glue a T f B r r' c t b).
  Definition E_all_elim := Loquat.CartesianInterval.Entailment.E_all_elim.
  Definition E_transport := Loquat.CartesianInterval.Entailment.E_transport.
  Definition ceq_sym := Loquat.CartesianInterval.Entailment.dim_conv_sym.
  Definition entails_le := Loquat.CartesianInterval.Stability.entails_le.
  Definition entails_all_shift := Loquat.CartesianInterval.NormalEquiv.entails_all_shift.
  Definition ty_dsubst1_equiv r :=
    Loquat.CartesianUniverses.ComGlueLaws.ty_dsubst_equiv (dscons r dvar).
  Definition tm_dsubst1_split := Loquat.CartesianUniverses.WeakGlueTyping.tm_dsubst1_split.
  Definition E_unglue := Loquat.CartesianUniverses.Typing.E_unglue.
  Definition wf_ty_dsubst1 := Loquat.CartesianUniverses.DimStability.wf_ty_dsubst1.
  Definition ty_eq_dim := Loquat.CartesianUniverses.TypingInversion.ty_eq_dim.
  Definition tm_eq_dim := Loquat.CartesianUniverses.TypingInversion.tm_eq_dim.
  Definition tm_eq_dim_cof := Loquat.CartesianUniverses.TypingInversion.tm_eq_dim_cof.
  Definition has_ty_fill := Loquat.CartesianUniverses.FillTyping.has_ty_fill.
  Definition fill_tube := Loquat.CartesianUniverses.FillTyping.fill_tube.
  Definition fill_base := Loquat.CartesianUniverses.FillTyping.fill_base.
  Definition has_ty_contr_extend := Loquat.CartesianUniverses.FiberTyping.has_ty_contr_extend.
  Definition has_ty_glue_to_fiber := Loquat.CartesianUniverses.FiberTyping.has_ty_glue_to_fiber.
  Definition has_ty_equiv_contr := Loquat.CartesianUniverses.FiberTyping.has_ty_equiv_contr.
  Definition has_ty_wglue := Loquat.CartesianUniverses.WeakGlueTyping.has_ty_wglue.
  Definition has_ty_equiv_fun := Loquat.CartesianUniverses.FiberTyping.has_ty_equiv_fun.
End R.
