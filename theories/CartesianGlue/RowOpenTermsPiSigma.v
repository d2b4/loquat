(** C2's row of the term clause of the fundamental lemma of open terms
    for the rules of Π, Σ and path types and of [com]: the row of
    `RowOpenKanPi.v`, with C2's [λ] and substitution of one term, the
    computations of substitution at [λ], and the laws, rules and
    lemmas that `LibCubical/OpenTermsPiSigmaRow.v`'s
    [OpenTermsPiSigmaJudgments] takes, each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianGlue Require ContextLaws OpenInstances OpenIntro OpenKanGlue OpenKanPi
  OpenSubst RowOpenKanPi SubstLaws Substitution Syntax Typing.
From Loquat.LibCubical Require OpenTermsPiSigmaRow.

Module R <: Loquat.LibCubical.OpenTermsPiSigmaRow.OpenTermsPiSigmaJudgments.
  Include Loquat.CartesianGlue.RowOpenKanPi.R.
  Definition lam := Loquat.CartesianGlue.Syntax.lam.
  Definition tm_subst1 := Loquat.CartesianGlue.Syntax.tm_subst1.
  Definition tm_dsubst_lam sigma t := eq_refl (tm_dsubst sigma (lam t)).
  Definition tm_subst_lam tau t := eq_refl (tm_subst tau (lam t)).
  Definition tm_ren_lam xi t := eq_refl (tm_ren xi (lam t)).
  Definition sat_up := Loquat.CartesianInterval.Instances.sat_up.
  Definition ty_stage := Loquat.CartesianGlue.OpenInstances.ty_stage.
  Definition ty_stage_up := Loquat.CartesianGlue.OpenInstances.ty_stage_up.
  Definition tm_stage_up := Loquat.CartesianGlue.OpenInstances.tm_stage_up.
  Definition tm_subst1_up := Loquat.CartesianGlue.SubstLaws.tm_subst1_up.
  Definition T_lam := Loquat.CartesianGlue.Typing.T_lam.
  Definition E_app_beta := Loquat.CartesianGlue.Typing.E_app_beta.
  Definition subst_ok_up := Loquat.CartesianGlue.Substitution.subst_ok_up.
  Definition osub_stage := Loquat.CartesianGlue.OpenInstances.osub_stage.
  Definition ocomp_pair := Loquat.CartesianGlue.OpenIntro.ocomp_pair.
  Definition ocomp_app_here := Loquat.CartesianGlue.OpenKanPi.ocomp_app_here.
  Definition dshift_ctx_dsubst1 := Loquat.CartesianGlue.ContextLaws.dshift_ctx_dsubst1.
  Definition tm_binder_inst := Loquat.CartesianGlue.OpenInstances.tm_binder_inst.
  Definition T_plam := Loquat.CartesianGlue.Typing.T_plam.
  Definition osub_dlift := Loquat.CartesianGlue.OpenSubst.osub_dlift.
  Definition kan_ok_inst_ctx := Loquat.CartesianGlue.OpenInstances.kan_ok_inst_ctx.
  Definition kan_ok_subst := Loquat.CartesianGlue.OpenInstances.kan_ok_subst.
  Definition ocomp_plam := Loquat.CartesianGlue.OpenIntro.ocomp_plam.
  Definition ocomp_com := Loquat.CartesianGlue.OpenKanGlue.ocomp_com.
End R.
