(** C4's row of the typing of weak glue: the row of
    `RowFiberTyping.v`, with C4's [wglue], its definition, the
    computations of dimension substitution and shift and the laws, rules
    and lemmas that `LibCubical/WeakGlueTypingRow.v`'s
    [WeakGlueJudgments] takes, each bound to C4's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require ComGlue DimStability FiberTyping FillTyping
  KanSystems RowFiberTyping Typing.
From Loquat.CartesianInterval Require Stability SyntaxLaws.
From Loquat.LibCubical Require WeakGlueTypingRow.

Module R <: Loquat.LibCubical.WeakGlueTypingRow.WeakGlueJudgments.
  Include Loquat.CartesianUniverses.RowFiberTyping.R.
  Definition wglue := Loquat.CartesianUniverses.ComGlue.wglue.
  Definition wglue_def a f B h b c g := eq_refl (wglue a f B h b c g).
  Definition csubst1_def r a := eq_refl (csubst1 r a).
  Definition csubst1_shift := Loquat.CartesianInterval.SyntaxLaws.csubst1_shift.
  Definition has_ty_incl := Loquat.CartesianUniverses.KanSystems.has_ty_incl.
  Definition hfiber_path_ty := Loquat.CartesianUniverses.FiberTyping.hfiber_path_ty.
  Definition glue_to_fiber_parts := Loquat.CartesianUniverses.FiberTyping.glue_to_fiber_parts.
  Definition T_glue := Loquat.CartesianUniverses.Typing.T_glue.
  Definition E_path_beta_wf := Loquat.CartesianUniverses.Typing.E_path_beta.
  Definition cshift_cor a c := eq_refl (cshift (cor a c)).
  Definition tm_dshift_plam t := eq_refl (tm_dshift (plam t)).
  Definition cof_le_cons_r := Loquat.CartesianInterval.Stability.cof_le_cons_r.
  Definition tm_dsubst1_fill_tube := Loquat.CartesianUniverses.FillTyping.tm_dsubst1_fill_tube.
  Definition has_ty_dsubst1 := Loquat.CartesianUniverses.DimStability.has_ty_dsubst1.
  Definition tm_eq_incl := Loquat.CartesianUniverses.KanSystems.tm_eq_incl.
  Definition papp_shift_end := Loquat.CartesianUniverses.FiberTyping.papp_shift_end.
  Definition has_ty_papp_shift := Loquat.CartesianUniverses.FiberTyping.has_ty_papp_shift.
  Definition tm_eq_papp_shift := Loquat.CartesianUniverses.FiberTyping.tm_eq_papp_shift.
  Definition fiber_snd_eq := Loquat.CartesianUniverses.FiberTyping.fiber_snd_eq.
End R.
