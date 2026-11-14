(** C5's row of the typing of the fiber, of contractions and of
    [glue_to_fiber]: the row of `RowIsEquivTyping.v`, with C5's [contr_extend]
    and [glue_to_fiber], their definitions, the computations of
    substitution and of dimension shift that `LibCubical/FiberTypingRow.v`'s
    [FiberTypingJudgments] takes, and its laws, rules and lemmas, each
    bound to C5's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require ComGlue ComGlueLaws DimStability FillTyping
  RowIsEquivTyping SubstLaws SyntaxLaws Typing.
From Loquat.CartesianInterval_Conj Require Stability.
From Loquat.LibCubical Require FiberTypingRow.

Module R <: Loquat.LibCubical.FiberTypingRow.FiberTypingJudgments.
  Include Loquat.CartesianTarget.RowIsEquivTyping.R.
  Definition contr_extend := Loquat.CartesianTarget.ComGlue.contr_extend.
  Definition glue_to_fiber := Loquat.CartesianTarget.ComGlue.glue_to_fiber.
  Definition contr_extend_def A c b x := eq_refl (contr_extend A c b x).
  Definition glue_to_fiber_def a f g := eq_refl (glue_to_fiber a f g).
  Definition scons_S u tau n := eq_refl (scons u tau (S n)).
  Definition tm_dsubst1_shift := Loquat.CartesianTarget.SyntaxLaws.tm_dsubst1_shift.
  Definition ty_subst1_up := Loquat.CartesianTarget.SubstLaws.ty_subst1_up.
  Definition ty_subst_ext := Loquat.CartesianTarget.SubstLaws.ty_subst_ext.
  Definition ty_dsubst1_fill := Loquat.CartesianTarget.FillTyping.ty_dsubst1_fill.
  Definition TE_glue_face := Loquat.CartesianTarget.Typing.TE_glue_face.
  Definition E_fst_beta := Loquat.CartesianTarget.Typing.E_fst_beta.
  Definition E_snd_beta := Loquat.CartesianTarget.Typing.E_snd_beta.
  Definition E_unglue_face := Loquat.CartesianTarget.Typing.E_unglue_face.
  Definition cshift_ctx_cons a phi := eq_refl (cshift_ctx (a :: phi)).
  Definition ty_dshift_path A a0 a1 := eq_refl (ty_dshift (TPath A a0 a1)).
  Definition cof_le_cut := Loquat.CartesianInterval_Conj.Stability.cof_le_cut.
  Definition ty_subst_contractible := Loquat.CartesianTarget.ComGlueLaws.ty_subst_contractible.
  Definition ty_subst_hfiber := Loquat.CartesianTarget.ComGlueLaws.ty_subst_hfiber.
  Definition E_fst := Loquat.CartesianTarget.Typing.E_fst.
  Definition E_snd := Loquat.CartesianTarget.Typing.E_snd.
  Definition has_ty_dshift := Loquat.CartesianTarget.DimStability.has_ty_dshift.
  Definition tm_eq_dshift phi Gamma t u A (H : tm_eq phi Gamma t u A) :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianTarget.DimStability.judg_dsubst))) phi Gamma t u A H dshift.
  Definition T_plam_wf := Loquat.CartesianTarget.Typing.T_plam.
  Definition T_unglue_wf := Loquat.CartesianTarget.Typing.T_unglue.
End R.
