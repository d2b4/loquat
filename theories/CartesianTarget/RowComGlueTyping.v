(** C5's row of the typing of the Kan equation of Glue types: the row
    of `RowWeakGlueTyping.v`, with C5's incoherent and aligned
    compositions of Glue types, their definitions, the computations of
    dimension substitution through Glue types and [unglue] and the laws,
    rules and lemmas that `LibCubical/ComGlueTypingRow.v`'s
    [ComGlueJudgments] takes, each bound to C5's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require ComGlue ComGlueLaws DimStability FiberTyping
  FillTyping RowWeakGlueTyping Typing TypingInversion WeakGlueTyping.
From Loquat.CartesianInterval_Conj Require Entailment Stability.
From Loquat.LibCubical Require ComGlueTypingRow.

Module R <: Loquat.LibCubical.ComGlueTypingRow.ComGlueJudgments.
  Include Loquat.CartesianTarget.RowWeakGlueTyping.R.
  Definition icom_glue := Loquat.CartesianTarget.ComGlue.icom_glue.
  Definition com_glue := Loquat.CartesianTarget.ComGlue.com_glue.
  Definition ty_dsubst1_glue r a T f B := eq_refl (ty_dsubst1 r (TGlue a T f B)).
  Definition tm_dsubst1_unglue r a f g := eq_refl (tm_dsubst1 r (unglue a f g)).
  Definition icom_glue_def a T f B r r' c t b := eq_refl (icom_glue a T f B r r' c t b).
  Definition com_glue_def a T f B r r' c t b := eq_refl (com_glue a T f B r r' c t b).
  Definition E_all_elim := Loquat.CartesianInterval_Conj.Entailment.E_all_elim.
  Definition E_transport := Loquat.CartesianInterval_Conj.Entailment.E_transport.
  Definition ceq_sym := Loquat.CartesianInterval_Conj.Entailment.dim_conv_sym.
  Definition entails_le := Loquat.CartesianInterval_Conj.Stability.entails_le.
  Definition entails_all_shift := Loquat.CartesianInterval_Conj.Stability.entails_all_shift.
  Definition ty_dsubst1_equiv r :=
    Loquat.CartesianTarget.ComGlueLaws.ty_dsubst_equiv (dscons r dvar).
  Definition tm_dsubst1_split := Loquat.CartesianTarget.WeakGlueTyping.tm_dsubst1_split.
  Definition E_unglue := Loquat.CartesianTarget.Typing.E_unglue.
  Definition wf_ty_dsubst1 := Loquat.CartesianTarget.DimStability.wf_ty_dsubst1.
  Definition ty_eq_dim := Loquat.CartesianTarget.TypingInversion.ty_eq_dim.
  Definition tm_eq_dim := Loquat.CartesianTarget.TypingInversion.tm_eq_dim.
  Definition tm_eq_dim_cof := Loquat.CartesianTarget.TypingInversion.tm_eq_dim_cof.
  Definition has_ty_fill := Loquat.CartesianTarget.FillTyping.has_ty_fill.
  Definition fill_tube := Loquat.CartesianTarget.FillTyping.fill_tube.
  Definition fill_base := Loquat.CartesianTarget.FillTyping.fill_base.
  Definition has_ty_contr_extend := Loquat.CartesianTarget.FiberTyping.has_ty_contr_extend.
  Definition has_ty_glue_to_fiber := Loquat.CartesianTarget.FiberTyping.has_ty_glue_to_fiber.
  Definition has_ty_equiv_contr := Loquat.CartesianTarget.FiberTyping.has_ty_equiv_contr.
  Definition has_ty_wglue := Loquat.CartesianTarget.WeakGlueTyping.has_ty_wglue.
  Definition has_ty_equiv_fun := Loquat.CartesianTarget.FiberTyping.has_ty_equiv_fun.
End R.
