(** C2's row of the typing of the fiber, of contractions and of
    [glue_to_fiber]: the row of `RowFillTyping.v`, with C2's [contr_extend]
    and [glue_to_fiber], their definitions, the computations of
    substitution and of dimension shift that `LibCubical/FiberTypingRow.v`'s
    [FiberTypingJudgments] takes, and its laws, rules and lemmas, each
    bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianGlue. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require ComGlue ComGlueLaws DimStability EquivTyping FillTyping
  Functionality Injectivity RowFillTyping SubstLaws SyntaxLaws Typing.
From Loquat.CartesianInterval Require Stability.
From Loquat.LibCubical Require FiberTypingRow.

Module R <: Loquat.LibCubical.FiberTypingRow.FiberTypingJudgments.
  Include Loquat.CartesianGlue.RowFillTyping.R.
  Definition contr_extend := Loquat.CartesianGlue.ComGlue.contr_extend.
  Definition glue_to_fiber := Loquat.CartesianGlue.ComGlue.glue_to_fiber.
  Definition contr_extend_def A c b x := eq_refl (contr_extend A c b x).
  Definition glue_to_fiber_def a f g := eq_refl (glue_to_fiber a f g).
  Definition ty_subst1_def u C := eq_refl (ty_subst1 u C).
  Definition hfiber_wf := Loquat.CartesianGlue.EquivTyping.hfiber_wf.
  Definition tm_dsubst1_shift := Loquat.CartesianGlue.SyntaxLaws.tm_dsubst1_shift.
  Definition ty_subst1_up := Loquat.CartesianGlue.SubstLaws.ty_subst1_up.
  Definition tm_subst_ext := Loquat.CartesianGlue.SubstLaws.tm_subst_ext.
  Definition ty_eq_subst1_arg := Loquat.CartesianGlue.Functionality.ty_eq_subst1_arg.
  Definition ty_subst_ext := Loquat.CartesianGlue.SubstLaws.ty_subst_ext.
  Definition ty_dsubst1_fill := Loquat.CartesianGlue.FillTyping.ty_dsubst1_fill.
  Definition T_snd := Loquat.CartesianGlue.Typing.T_snd.
  Definition T_pair := Loquat.CartesianGlue.Typing.T_pair.
  Definition E_fst_beta := Loquat.CartesianGlue.Typing.E_fst_beta.
  Definition E_snd_beta := Loquat.CartesianGlue.Typing.E_snd_beta.
  Definition wf_sigma_inv := Loquat.CartesianGlue.Injectivity.wf_sigma_inv.
  Definition TE_glue_face := Loquat.CartesianGlue.Typing.TE_glue_face.
  Definition E_unglue_face := Loquat.CartesianGlue.Typing.E_unglue_face.
  Definition cshift_ctx_cons a phi := eq_refl (cshift_ctx (a :: phi)).
  Definition ty_dshift_path A a0 a1 := eq_refl (ty_dshift (TPath A a0 a1)).
  Definition cof_le_cut := Loquat.CartesianInterval.Stability.cof_le_cut.
  Definition ty_subst_contractible := Loquat.CartesianGlue.ComGlueLaws.ty_subst_contractible.
  Definition ty_subst_hfiber := Loquat.CartesianGlue.ComGlueLaws.ty_subst_hfiber.
  Definition E_fst := Loquat.CartesianGlue.Typing.E_fst.
  Definition E_snd := Loquat.CartesianGlue.Typing.E_snd.
  Definition has_ty_dshift := Loquat.CartesianGlue.DimStability.has_ty_dshift.
  Definition tm_eq_dshift phi Gamma t u A (H : tm_eq phi Gamma t u A) :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianGlue.DimStability.judg_dsubst))) phi Gamma t u A H dshift.
  Definition T_plam_wf phi Gamma A t a0 a1 (_ : wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A) :=
    Loquat.CartesianGlue.Typing.T_plam phi Gamma A t a0 a1.
  Definition T_unglue_wf phi Gamma a T f B g (_ : wf_ty phi Gamma (TGlue a T f B)) :=
    Loquat.CartesianGlue.Typing.T_unglue phi Gamma a T f B g.
End R.
