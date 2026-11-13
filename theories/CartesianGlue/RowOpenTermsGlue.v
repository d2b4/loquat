(** C2's row of the term clause of the fundamental lemma of open terms for
    Glue types: the row of `RowOpenGlueRules.v`, with the definition of
    the computability of open terms, the computation of substitution
    at an equivalence's function, and the lemmas of C2's substitutions
    and computability that `LibCubical/OpenTermsGlueRow.v`'s
    [OpenTermsGlueJudgments] takes, each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require OpenGlueRules OpenTypeEqGlue RowOpenGlueRules.
From Loquat.LibCubical Require OpenTermsGlueRow.

Module R <: Loquat.LibCubical.OpenTermsGlueRow.OpenTermsGlueJudgments.
  Include Loquat.CartesianGlue.RowOpenGlueRules.R.
  Definition ofund_tm := Loquat.CartesianGlue.OpenTypeEqGlue.ofund_tm.
  Definition tm_subst_app_fun tau f t := eq_refl (tm_subst tau (app (equiv_fun f) t)).
  Definition ofund_tm_def phi Gamma t A := eq_refl (ofund_tm phi Gamma t A).
  Definition osub_wf : forall tau Gamma Delta, osub tau Gamma Delta -> wf_ctx nil Delta :=
    fun _ _ _ H => proj1 H.
  Definition osub_dstage := Loquat.CartesianGlue.OpenTypeEqGlue.osub_dstage.
  Definition ofund_ty_stage := Loquat.CartesianGlue.OpenTypeEqGlue.ofund_ty_stage.
  Definition ocomp_glue_intro := Loquat.CartesianGlue.OpenGlueRules.ocomp_glue_intro.
  Definition ocomp_unglue_any := Loquat.CartesianGlue.OpenGlueRules.ocomp_unglue_any.
End R.
