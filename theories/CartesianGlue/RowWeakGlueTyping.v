(** C2's row of the typing of weak glue: the row of
    `RowFiberTyping.v`, with C2's [wglue], its definition, the
    computations of dimension substitution and shift and the laws, rules
    and lemmas that `LibCubical/WeakGlueTypingRow.v`'s
    [WeakGlueJudgments] takes, each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianGlue. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require ComGlue DimStability FiberTyping FillTyping KanSystems
  RowFiberTyping Typing.
From Loquat.CartesianInterval Require Stability SyntaxLaws.
From Loquat.LibCubical Require WeakGlueTypingRow.

Module R <: Loquat.LibCubical.WeakGlueTypingRow.WeakGlueJudgments.
  Include Loquat.CartesianGlue.RowFiberTyping.R.
  Definition wglue := Loquat.CartesianGlue.ComGlue.wglue.
  Definition wglue_def a f B h b c g := eq_refl (wglue a f B h b c g).
  Definition csubst1_def r a := eq_refl (csubst1 r a).
  Definition csubst1_shift := Loquat.CartesianInterval.SyntaxLaws.csubst1_shift.
  Definition has_ty_incl := Loquat.CartesianGlue.KanSystems.has_ty_incl.
  Definition hfiber_path_ty := Loquat.CartesianGlue.FiberTyping.hfiber_path_ty.
  Definition glue_to_fiber_parts := Loquat.CartesianGlue.FiberTyping.glue_to_fiber_parts.
  Definition T_glue := Loquat.CartesianGlue.Typing.T_glue.
  Definition E_path_beta_wf phi Gamma A a0 a1 t r
    (H : has_ty phi Gamma (plam t) (TPath A a0 a1))
    (_ : has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A) :=
    Loquat.CartesianGlue.Typing.E_path_beta phi Gamma A a0 a1 t r H.
  Definition cshift_cor a c := eq_refl (cshift (cor a c)).
  Definition tm_dshift_plam t := eq_refl (tm_dshift (plam t)).
  Definition cof_le_cons_r := Loquat.CartesianInterval.Stability.cof_le_cons_r.
  Definition tm_dsubst1_fill_tube := Loquat.CartesianGlue.FillTyping.tm_dsubst1_fill_tube.
  Definition has_ty_dsubst1 := Loquat.CartesianGlue.DimStability.has_ty_dsubst1.
  Definition tm_eq_incl := Loquat.CartesianGlue.KanSystems.tm_eq_incl.
  Definition papp_shift_end := Loquat.CartesianGlue.FiberTyping.papp_shift_end.
  Definition has_ty_papp_shift := Loquat.CartesianGlue.FiberTyping.has_ty_papp_shift.
  Definition tm_eq_papp_shift := Loquat.CartesianGlue.FiberTyping.tm_eq_papp_shift.
  Definition fiber_snd_eq := Loquat.CartesianGlue.FiberTyping.fiber_snd_eq.
End R.
