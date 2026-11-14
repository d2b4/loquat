(** C3's row of the computability of weak glue and of the incoherent
    composition in a Glue type for open terms: the row of
    `RowOpenFiber.v`, with C3's [icom_glue], its definition and the
    computations of substitution of one dimension and of size at Glue
    types, and the laws, rules and lemmas that
    `LibCubical/OpenWeakGlueRow.v`'s [OpenWeakGlueJudgments] takes, each
    bound to C3's own; [wglue], its definition and the computation of
    [csubst1] are `RowWeakGlueTyping.v`'s since 2026-11-13.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require ComGlue ComGlueLaws ComGlueTyping FiberTyping OpenFiber
  OpenGlueRules RowOpenFiber WeakGlueTyping.
From Loquat.CartesianInterval Require Instances Stability.
From Loquat.LibCubical Require OpenWeakGlueRow.

Module R <: Loquat.LibCubical.OpenWeakGlueRow.OpenWeakGlueJudgments.
  Include Loquat.CartesianCircle.RowOpenFiber.R.
  Definition icom_glue := Loquat.CartesianCircle.ComGlue.icom_glue.
  Definition icom_glue_def a T f B r r' c t b := eq_refl (icom_glue a T f B r r' c t b).
  Definition ty_dsubst1_glue r a T f B := eq_refl (ty_dsubst1 r (TGlue a T f B)).
  Definition tm_dsubst_equiv_fun sigma f := eq_refl (tm_dsubst sigma (equiv_fun f)).
  Definition ty_size_glue a T f B := eq_refl (ty_size (TGlue a T f B)).
  Definition ty_dsubst_hfiber := Loquat.CartesianCircle.ComGlueLaws.ty_dsubst_hfiber.
  Definition tm_dsubst_glue_to_fiber := Loquat.CartesianCircle.ComGlueLaws.tm_dsubst_glue_to_fiber.
  Definition tm_dsubst_contr_extend := Loquat.CartesianCircle.ComGlueLaws.tm_dsubst_contr_extend.
  Definition kan_ok_wglue := Loquat.CartesianCircle.WeakGlueTyping.kan_ok_wglue.
  Definition wglue_fun_eq := Loquat.CartesianCircle.WeakGlueTyping.wglue_fun_eq.
  Definition icom_glue_parts := Loquat.CartesianCircle.ComGlueTyping.icom_glue_parts.
  Definition has_ty_contr_extend := Loquat.CartesianCircle.FiberTyping.has_ty_contr_extend.
  Definition has_ty_equiv_contr := Loquat.CartesianCircle.FiberTyping.has_ty_equiv_contr.
  Definition entails_subst := Loquat.CartesianInterval.Stability.entails_subst.
  Definition sat_nil := Loquat.CartesianInterval.Instances.sat_nil.
  Definition ocomp_glue_intro := Loquat.CartesianCircle.OpenGlueRules.ocomp_glue_intro.
  Definition ocomp_on_split := Loquat.CartesianCircle.OpenFiber.ocomp_on_split.
  Definition ocomp_equiv_fun := Loquat.CartesianCircle.OpenFiber.ocomp_equiv_fun.
  Definition ocompty_hfiber := Loquat.CartesianCircle.OpenFiber.ocompty_hfiber.
  Definition kan_comp_hfiber := Loquat.CartesianCircle.OpenFiber.kan_comp_hfiber.
  Definition ocomp_equiv_contr := Loquat.CartesianCircle.OpenFiber.ocomp_equiv_contr.
  Definition ocomp_contr_extend := Loquat.CartesianCircle.OpenFiber.ocomp_contr_extend.
  Definition ocomp_glue_to_fiber := Loquat.CartesianCircle.OpenFiber.ocomp_glue_to_fiber.
End R.
