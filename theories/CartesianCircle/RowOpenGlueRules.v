(** C3's row of the computability of [glue] and [unglue]: the row of
    `RowOpenIntro.v`, with C3's renamings and reflection, and the
    computations, rules and lemmas that
    `LibCubical/OpenGlueRulesRow.v`'s [OpenGlueRulesJudgments] takes,
    each bound to C3's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Decision.
From Loquat.CartesianCircle Require ComGlueLaws ContextLaws OpenComputability OpenGlue
  OpenStability OpenTypes Reflection Renaming RowOpenIntro Typing.
From Loquat.LibCubical Require OpenGlueRulesRow.

Module R <: Loquat.LibCubical.OpenGlueRulesRow.OpenGlueRulesJudgments.
  Include Loquat.CartesianCircle.RowOpenIntro.R.
  Definition ren_ok := Loquat.CartesianCircle.ContextLaws.ren_ok.
  Definition neutral_at := Loquat.CartesianCircle.Reflection.neutral_at.
  Definition ty_dsubst_glue sigma a T f B := eq_refl (ty_dsubst sigma (TGlue a T f B)).
  Definition tm_dsubst_app_fun sigma f t := eq_refl (tm_dsubst sigma (app (equiv_fun f) t)).
  Definition ty_ren_glue xi a T f B := eq_refl (ty_ren xi (TGlue a T f B)).
  Definition tm_ren_app_fun xi f t := eq_refl (tm_ren xi (app (equiv_fun f) t)).
  Definition entails_dec := Loquat.CartesianInterval.Decision.entails_dec.
  Definition ty_dsubst_equiv := Loquat.CartesianCircle.ComGlueLaws.ty_dsubst_equiv.
  Definition T_glue := Loquat.CartesianCircle.Typing.T_glue.
  Definition T_unglue := Loquat.CartesianCircle.Typing.T_unglue.
  Definition TE_glue_face := Loquat.CartesianCircle.Typing.TE_glue_face.
  Definition E_glue_face := Loquat.CartesianCircle.Typing.E_glue_face.
  Definition E_unglue := Loquat.CartesianCircle.Typing.E_unglue.
  Definition E_unglue_face := Loquat.CartesianCircle.Typing.E_unglue_face.
  Definition E_unglue_beta := Loquat.CartesianCircle.Typing.E_unglue_beta.
  Definition wf_ctx_cof_weaken := Loquat.CartesianCircle.Renaming.wf_ctx_cof_weaken.
  Definition wf_ty_ren := Loquat.CartesianCircle.Renaming.wf_ty_ren.
  Definition has_ty_ren := Loquat.CartesianCircle.Renaming.has_ty_ren.
  Definition tm_eq_ren := Loquat.CartesianCircle.Renaming.tm_eq_ren.
  Definition ocompty_glue := Loquat.CartesianCircle.OpenTypes.ocompty_glue.
  Definition ocomp_glue := Loquat.CartesianCircle.OpenComputability.ocomp_glue.
  Definition reflect := Loquat.CartesianCircle.Reflection.reflect.
  Definition ocompty_ren := Loquat.CartesianCircle.OpenStability.ocompty_ren.
  Definition ocomp_ren := Loquat.CartesianCircle.OpenStability.ocomp_ren.
  Definition ocomp_unglue := Loquat.CartesianCircle.OpenComputability.ocomp_unglue.
  Definition ocomp_glue_face := Loquat.CartesianCircle.OpenComputability.ocomp_glue_face.
  Definition ocomp_equiv_app := Loquat.CartesianCircle.OpenGlue.ocomp_equiv_app.
  Definition has_ty_unglue_ann := Loquat.CartesianCircle.OpenGlue.has_ty_unglue_ann.
End R.
