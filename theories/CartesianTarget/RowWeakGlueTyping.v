(** C5's row of the typing of weak glue: the row of
    `RowFiberTyping.v`, with C5's [wglue], its definition, the
    computations of dimension substitution and shift and the laws, rules
    and lemmas that `LibCubical/WeakGlueTypingRow.v`'s
    [WeakGlueJudgments] takes, each bound to C5's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require ComGlue DimStability FiberTyping FillTyping KanSystems
  RowFiberTyping Typing.
From Loquat.CartesianInterval_Conj Require Stability Syntax.
From Loquat.LibCubical Require WeakGlueTypingRow.

Module R <: Loquat.LibCubical.WeakGlueTypingRow.WeakGlueJudgments.
  Include Loquat.CartesianTarget.RowFiberTyping.R.
  Definition wglue := Loquat.CartesianTarget.ComGlue.wglue.
  Definition wglue_def a f B h b c g := eq_refl (wglue a f B h b c g).
  Definition csubst1_def r a := eq_refl (csubst1 r a).
  Definition csubst1_shift := Loquat.CartesianInterval_Conj.Syntax.csubst1_shift.
  Definition has_ty_incl := Loquat.CartesianTarget.KanSystems.has_ty_incl.
  Definition hfiber_path_ty := Loquat.CartesianTarget.FiberTyping.hfiber_path_ty.
  Definition glue_to_fiber_parts := Loquat.CartesianTarget.FiberTyping.glue_to_fiber_parts.
  Definition T_glue := Loquat.CartesianTarget.Typing.T_glue.
  Definition E_path_beta_wf := Loquat.CartesianTarget.Typing.E_path_beta.
  Definition cshift_cor a c := eq_refl (cshift (cor a c)).
  Definition tm_dshift_plam t := eq_refl (tm_dshift (plam t)).
  Definition cof_le_cons_r := Loquat.CartesianInterval_Conj.Stability.cof_le_cons_r.
  Definition tm_dsubst1_fill_tube := Loquat.CartesianTarget.FillTyping.tm_dsubst1_fill_tube.
  Definition has_ty_dsubst1 := Loquat.CartesianTarget.DimStability.has_ty_dsubst1.
  Definition tm_eq_incl := Loquat.CartesianTarget.KanSystems.tm_eq_incl.
  Definition papp_shift_end := Loquat.CartesianTarget.FiberTyping.papp_shift_end.
  Definition has_ty_papp_shift := Loquat.CartesianTarget.FiberTyping.has_ty_papp_shift.
  Definition tm_eq_papp_shift := Loquat.CartesianTarget.FiberTyping.tm_eq_papp_shift.
  Definition fiber_snd_eq := Loquat.CartesianTarget.FiberTyping.fiber_snd_eq.
End R.
