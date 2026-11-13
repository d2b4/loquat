(** C2's row of the term clause of the fundamental lemma of open terms
    for Glue types: the row of `RowOpenGlueRules.v`, with C2's
    computable substitutions, the definitions of the computability of
    open types and terms, the computations of substitution of terms at
    Glue types and at an equivalence's function, C1a's laws of
    instances, and the lemmas of C2's substitutions and computability
    that `LibCubical/OpenTermsGlueRow.v`'s [OpenTermsGlueJudgments]
    takes, each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances Stability.
From Loquat.CartesianGlue Require ComGlueLaws OpenGlueRules
  OpenInstances OpenSubst OpenTypeEqGlue RowOpenGlueRules Substitution.
From Loquat.LibCubical Require OpenTermsGlueRow.

Module R <: Loquat.LibCubical.OpenTermsGlueRow.OpenTermsGlueJudgments.
  Include Loquat.CartesianGlue.RowOpenGlueRules.R.
  Definition osub := Loquat.CartesianGlue.OpenSubst.osub.
  Definition ofund_ty := Loquat.CartesianGlue.OpenInstances.ofund_ty.
  Definition ofund_tm := Loquat.CartesianGlue.OpenTypeEqGlue.ofund_tm.
  Definition ty_subst_glue tau a T f B := eq_refl (ty_subst tau (TGlue a T f B)).
  Definition tm_subst_app_fun tau f t := eq_refl (tm_subst tau (app (equiv_fun f) t)).
  Definition ofund_ty_def phi Gamma A := eq_refl (ofund_ty phi Gamma A).
  Definition ofund_tm_def phi Gamma t A := eq_refl (ofund_tm phi Gamma t A).
  Definition sat_le := Loquat.CartesianInterval.Instances.sat_le.
  Definition sat_cons := Loquat.CartesianInterval.Instances.sat_cons.
  Definition sat_comp := Loquat.CartesianInterval.Instances.sat_comp.
  Definition cof_le_cons := Loquat.CartesianInterval.Stability.cof_le_cons.
  Definition ty_subst_equiv := Loquat.CartesianGlue.ComGlueLaws.ty_subst_equiv.
  Definition subst_ok_cof := Loquat.CartesianGlue.Substitution.subst_ok_cof.
  Definition wf_ty_os := Loquat.CartesianGlue.OpenSubst.wf_ty_os.
  Definition osub_wf : forall tau Gamma Delta, osub tau Gamma Delta -> wf_ctx nil Delta :=
    fun _ _ _ H => proj1 H.
  Definition osub_ok := Loquat.CartesianGlue.OpenSubst.osub_ok.
  Definition osub_dstage := Loquat.CartesianGlue.OpenTypeEqGlue.osub_dstage.
  Definition ofund_ty_stage := Loquat.CartesianGlue.OpenTypeEqGlue.ofund_ty_stage.
  Definition ocomp_glue_intro := Loquat.CartesianGlue.OpenGlueRules.ocomp_glue_intro.
  Definition ocomp_unglue_any := Loquat.CartesianGlue.OpenGlueRules.ocomp_unglue_any.
End R.
