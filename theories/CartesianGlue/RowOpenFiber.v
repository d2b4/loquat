(** C2's row of the computability of systems, of the homotopy fiber
    and of contractions for open terms: the row of `RowOpenKanPi.v`,
    with C2's [glue_to_fiber] and [contr_extend], their definitions
    and the computation of substitution of one term, and the laws, rules
    and lemmas that `LibCubical/OpenFiberRow.v`'s [OpenFiberJudgments]
    takes, each bound to C2's own; the laws of the fiber's path type
    are the second components of C2's laws of [hfiber].

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require ComGlue ComGlueLaws ContextLaws EquivTyping FiberTyping
  OpenGlueRules OpenIntro OpenKanPi OpenKanSigma RowOpenKanPi Shapes Syntax.
From Loquat.LibCubical Require OpenFiberRow.

Module R <: Loquat.LibCubical.OpenFiberRow.OpenFiberJudgments.
  Include Loquat.CartesianGlue.RowOpenKanPi.R.
  Definition glue_to_fiber := Loquat.CartesianGlue.ComGlue.glue_to_fiber.
  Definition contr_extend := Loquat.CartesianGlue.ComGlue.contr_extend.
  Definition glue_to_fiber_def a f g := eq_refl (glue_to_fiber a f g).
  Definition contr_extend_def A c b x := eq_refl (contr_extend A c b x).
  Definition ty_subst1_def u C := eq_refl (ty_subst1 u C).
  Definition ty_dsubst_dscons_dshift := Loquat.CartesianGlue.ContextLaws.ty_dsubst_dscons_dshift.
  Definition hfiber_path_ty := Loquat.CartesianGlue.FiberTyping.hfiber_path_ty.
  Definition ty_dsubst_fpath sigma B F v :=
    f_equal (fun X => match X with Loquat.CartesianGlue.Syntax.TSigma _ P => P | _ => X end)
      (Loquat.CartesianGlue.ComGlueLaws.ty_dsubst_hfiber sigma B B F v).
  Definition ty_ren_fpath xi B F v :=
    f_equal (fun X => match X with Loquat.CartesianGlue.Syntax.TSigma _ P => P | _ => X end)
      (Loquat.CartesianGlue.ComGlueLaws.ty_ren_hfiber xi B B F v).
  Definition ty_size_pos := Loquat.CartesianGlue.Shapes.ty_size_pos.
  Definition ty_dsubst_contractible := Loquat.CartesianGlue.ComGlueLaws.ty_dsubst_contractible.
  Definition contr_path_ty := Loquat.CartesianGlue.FiberTyping.contr_path_ty.
  Definition equiv_contr_ty := Loquat.CartesianGlue.FiberTyping.equiv_contr_ty.
  Definition hfiber_wf := Loquat.CartesianGlue.EquivTyping.hfiber_wf.
  Definition glue_to_fiber_parts := Loquat.CartesianGlue.FiberTyping.glue_to_fiber_parts.
  Definition kan_ok_contr_extend := Loquat.CartesianGlue.FiberTyping.kan_ok_contr_extend.
  Definition ocomp_app_here := Loquat.CartesianGlue.OpenKanPi.ocomp_app_here.
  Definition ocomp_pair := Loquat.CartesianGlue.OpenIntro.ocomp_pair.
  Definition ocomp_plam := Loquat.CartesianGlue.OpenIntro.ocomp_plam.
  Definition ocomp_unglue_any := Loquat.CartesianGlue.OpenGlueRules.ocomp_unglue_any.
  Definition kan_comp_sigma_parts := Loquat.CartesianGlue.OpenKanSigma.kan_comp_sigma_parts.
End R.
