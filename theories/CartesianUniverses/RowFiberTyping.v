(** C4's row of the typing of the fiber, of contractions and of
    [glue_to_fiber]: the row of `RowIsEquivTyping.v`, with C4's [contr_extend]
    and [glue_to_fiber], their definitions, the computations of
    substitution and of dimension shift that `LibCubical/FiberTypingRow.v`'s
    [FiberTypingJudgments] takes, and its laws, rules and lemmas, each
    bound to C4's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require ComGlue ComGlueLaws DimStability FillTyping
  RowIsEquivTyping SubstLaws SyntaxLaws Typing.
From Loquat.CartesianInterval Require Stability.
From Loquat.LibCubical Require FiberTypingRow.

Module R <: Loquat.LibCubical.FiberTypingRow.FiberTypingJudgments.
  Include Loquat.CartesianUniverses.RowIsEquivTyping.R.
  Definition contr_extend := Loquat.CartesianUniverses.ComGlue.contr_extend.
  Definition glue_to_fiber := Loquat.CartesianUniverses.ComGlue.glue_to_fiber.
  Definition contr_extend_def A c b x := eq_refl (contr_extend A c b x).
  Definition glue_to_fiber_def a f g := eq_refl (glue_to_fiber a f g).
  Definition scons_S u tau n := eq_refl (scons u tau (S n)).
  Definition tm_dsubst1_shift := Loquat.CartesianUniverses.SyntaxLaws.tm_dsubst1_shift.
  Definition ty_subst1_up := Loquat.CartesianUniverses.SubstLaws.ty_subst1_up.
  Definition ty_subst_ext := Loquat.CartesianUniverses.SubstLaws.ty_subst_ext.
  Definition ty_dsubst1_fill := Loquat.CartesianUniverses.FillTyping.ty_dsubst1_fill.
  Definition TE_glue_face := Loquat.CartesianUniverses.Typing.TE_glue_face.
  Definition E_fst_beta := Loquat.CartesianUniverses.Typing.E_fst_beta.
  Definition E_snd_beta := Loquat.CartesianUniverses.Typing.E_snd_beta.
  Definition E_unglue_face := Loquat.CartesianUniverses.Typing.E_unglue_face.
  Definition cshift_ctx_cons a phi := eq_refl (cshift_ctx (a :: phi)).
  Definition ty_dshift_path A a0 a1 := eq_refl (ty_dshift (TPath A a0 a1)).
  Definition cof_le_cut := Loquat.CartesianInterval.Stability.cof_le_cut.
  Definition ty_subst_contractible := Loquat.CartesianUniverses.ComGlueLaws.ty_subst_contractible.
  Definition ty_subst_hfiber := Loquat.CartesianUniverses.ComGlueLaws.ty_subst_hfiber.
  Definition E_fst := Loquat.CartesianUniverses.Typing.E_fst.
  Definition E_snd := Loquat.CartesianUniverses.Typing.E_snd.
  Definition has_ty_dshift := Loquat.CartesianUniverses.DimStability.has_ty_dshift.
  Definition tm_eq_dshift phi Gamma t u A (H : tm_eq phi Gamma t u A) :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianUniverses.DimStability.judg_dsubst))) phi Gamma t u A H dshift.
  Definition T_plam_wf := Loquat.CartesianUniverses.Typing.T_plam.
  Definition T_unglue_wf := Loquat.CartesianUniverses.Typing.T_unglue.
End R.
