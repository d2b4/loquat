(** C2's row of the computability of weak glue and of the incoherent
    composition in a Glue type for open terms: the row of
    `RowOpenFiber.v`, with C2's [wglue] and [icom_glue], their
    definitions and the computations of substitution of one dimension
    and of size at Glue types, and the laws, rules and lemmas that
    `LibCubical/OpenWeakGlueRow.v`'s [OpenWeakGlueJudgments] takes, each
    bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require ComGlue ComGlueLaws ComGlueTyping FiberTyping KanSystems
  OpenFiber OpenGlueRules RowOpenFiber WeakGlueTyping.
From Loquat.CartesianInterval Require Instances Stability SyntaxLaws.
From Loquat.LibCubical Require OpenWeakGlueRow.

Module R <: Loquat.LibCubical.OpenWeakGlueRow.OpenWeakGlueJudgments.
  Include Loquat.CartesianGlue.RowOpenFiber.R.
  Definition wglue := Loquat.CartesianGlue.ComGlue.wglue.
  Definition icom_glue := Loquat.CartesianGlue.ComGlue.icom_glue.
  Definition wglue_def a f B h b c g := eq_refl (wglue a f B h b c g).
  Definition icom_glue_def a T f B r r' c t b := eq_refl (icom_glue a T f B r r' c t b).
  Definition csubst1_def r a := eq_refl (csubst1 r a).
  Definition ty_dsubst1_glue r a T f B := eq_refl (ty_dsubst1 r (TGlue a T f B)).
  Definition tm_dsubst_equiv_fun sigma f := eq_refl (tm_dsubst sigma (equiv_fun f)).
  Definition ty_size_glue a T f B := eq_refl (ty_size (TGlue a T f B)).
  Definition ty_dsubst_hfiber := Loquat.CartesianGlue.ComGlueLaws.ty_dsubst_hfiber.
  Definition tm_dsubst_glue_to_fiber := Loquat.CartesianGlue.ComGlueLaws.tm_dsubst_glue_to_fiber.
  Definition tm_dsubst_contr_extend := Loquat.CartesianGlue.ComGlueLaws.tm_dsubst_contr_extend.
  Definition kan_ok_wglue := Loquat.CartesianGlue.WeakGlueTyping.kan_ok_wglue.
  Definition wglue_fun_eq := Loquat.CartesianGlue.WeakGlueTyping.wglue_fun_eq.
  Definition icom_glue_parts := Loquat.CartesianGlue.ComGlueTyping.icom_glue_parts.
  Definition has_ty_incl := Loquat.CartesianGlue.KanSystems.has_ty_incl.
  Definition has_ty_contr_extend := Loquat.CartesianGlue.FiberTyping.has_ty_contr_extend.
  Definition has_ty_equiv_contr := Loquat.CartesianGlue.FiberTyping.has_ty_equiv_contr.
  Definition csubst1_shift := Loquat.CartesianInterval.SyntaxLaws.csubst1_shift.
  Definition entails_subst := Loquat.CartesianInterval.Stability.entails_subst.
  Definition sat_nil := Loquat.CartesianInterval.Instances.sat_nil.
  Definition ocomp_glue_intro := Loquat.CartesianGlue.OpenGlueRules.ocomp_glue_intro.
  Definition ocomp_on_split := Loquat.CartesianGlue.OpenFiber.ocomp_on_split.
  Definition ocomp_equiv_fun := Loquat.CartesianGlue.OpenFiber.ocomp_equiv_fun.
  Definition ocompty_hfiber := Loquat.CartesianGlue.OpenFiber.ocompty_hfiber.
  Definition kan_comp_hfiber := Loquat.CartesianGlue.OpenFiber.kan_comp_hfiber.
  Definition ocomp_equiv_contr := Loquat.CartesianGlue.OpenFiber.ocomp_equiv_contr.
  Definition ocomp_contr_extend := Loquat.CartesianGlue.OpenFiber.ocomp_contr_extend.
  Definition ocomp_glue_to_fiber := Loquat.CartesianGlue.OpenFiber.ocomp_glue_to_fiber.
End R.
