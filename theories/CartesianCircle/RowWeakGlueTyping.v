(** C3's row of the typing of weak glue: the row of
    `RowFiberTyping.v`, with C3's [wglue], its definition, the
    computations of dimension substitution and shift and the laws, rules
    and lemmas that `LibCubical/WeakGlueTypingRow.v`'s
    [WeakGlueJudgments] takes, each bound to C3's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require ComGlue DimStability FiberTyping FillTyping KanSystems
  RowFiberTyping Typing.
From Loquat.CartesianInterval Require Stability SyntaxLaws.
From Loquat.LibCubical Require WeakGlueTypingRow.

Module R <: Loquat.LibCubical.WeakGlueTypingRow.WeakGlueJudgments.
  Include Loquat.CartesianCircle.RowFiberTyping.R.
  Definition wglue := Loquat.CartesianCircle.ComGlue.wglue.
  Definition wglue_def a f B h b c g := eq_refl (wglue a f B h b c g).
  Definition csubst1_def r a := eq_refl (csubst1 r a).
  Definition csubst1_shift := Loquat.CartesianInterval.SyntaxLaws.csubst1_shift.
  Definition has_ty_incl := Loquat.CartesianCircle.KanSystems.has_ty_incl.
  Definition hfiber_path_ty := Loquat.CartesianCircle.FiberTyping.hfiber_path_ty.
  Definition glue_to_fiber_parts := Loquat.CartesianCircle.FiberTyping.glue_to_fiber_parts.
  Definition T_glue := Loquat.CartesianCircle.Typing.T_glue.
  Definition E_path_beta_wf phi Gamma A a0 a1 t r
    (H : has_ty phi Gamma (plam t) (TPath A a0 a1))
    (_ : has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A) :=
    Loquat.CartesianCircle.Typing.E_path_beta phi Gamma A a0 a1 t r H.
  Definition cshift_cor a c := eq_refl (cshift (cor a c)).
  Definition tm_dshift_plam t := eq_refl (tm_dshift (plam t)).
  Definition cof_le_cons_r := Loquat.CartesianInterval.Stability.cof_le_cons_r.
  Definition tm_dsubst1_fill_tube := Loquat.CartesianCircle.FillTyping.tm_dsubst1_fill_tube.
  Definition has_ty_dsubst1 := Loquat.CartesianCircle.DimStability.has_ty_dsubst1.
  Definition tm_eq_incl := Loquat.CartesianCircle.KanSystems.tm_eq_incl.
  Definition papp_shift_end := Loquat.CartesianCircle.FiberTyping.papp_shift_end.
  Definition has_ty_papp_shift := Loquat.CartesianCircle.FiberTyping.has_ty_papp_shift.
  Definition tm_eq_papp_shift := Loquat.CartesianCircle.FiberTyping.tm_eq_papp_shift.
  Definition fiber_snd_eq := Loquat.CartesianCircle.FiberTyping.fiber_snd_eq.
End R.
