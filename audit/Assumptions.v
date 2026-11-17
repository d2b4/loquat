(** The headline theorems of every system, each checked for axioms.

    Source: Written here.

    System: audit. Layer: audit.

    License: MIT. *)

(** [scripts/check_assumptions.sh] compiles this file and fails unless
    every [Print Assumptions] below prints "Closed under the global
    context". Add a system's headline theorems here when they land. *)

(** * STLC *)

From Loquat.STLC Require Safety Determinism Normalization Canonicity
  Checker.

Print Assumptions Loquat.STLC.Substitution.typing_ren.
Print Assumptions Loquat.STLC.Substitution.typing_subst.
Print Assumptions Loquat.STLC.Safety.preservation.
Print Assumptions Loquat.STLC.Safety.progress.
Print Assumptions Loquat.STLC.Safety.type_safety.
Print Assumptions Loquat.STLC.Determinism.step_deterministic.
Print Assumptions Loquat.STLC.Normalization.normalization.
Print Assumptions Loquat.STLC.Canonicity.canonicity.
Print Assumptions Loquat.STLC.Canonicity.canonicity_arr.
Print Assumptions Loquat.STLC.Checker.infer_sound.
Print Assumptions Loquat.STLC.Checker.infer_complete.
Print Assumptions Loquat.STLC.Checker.check_correct.
Print Assumptions Loquat.STLC.Checker.has_type_dec.

(** * SystemT *)

From Loquat.SystemT Require Safety Determinism Normalization Canonicity
  Checker.

Print Assumptions Loquat.SystemT.Substitution.typing_ren.
Print Assumptions Loquat.SystemT.Substitution.typing_subst.
Print Assumptions Loquat.SystemT.Safety.preservation.
Print Assumptions Loquat.SystemT.Safety.progress.
Print Assumptions Loquat.SystemT.Safety.type_safety.
Print Assumptions Loquat.SystemT.Determinism.step_deterministic.
Print Assumptions Loquat.SystemT.Normalization.normalization.
Print Assumptions Loquat.SystemT.Canonicity.canonicity.
Print Assumptions Loquat.SystemT.Canonicity.canonicity_unique.
Print Assumptions Loquat.SystemT.Checker.infer_sound.
Print Assumptions Loquat.SystemT.Checker.infer_complete.
Print Assumptions Loquat.SystemT.Checker.check_correct.
Print Assumptions Loquat.SystemT.Checker.has_type_dec.

(** * STLC_Intrinsic *)

From Loquat.STLC_Intrinsic Require Syntax Safety Determinism Normalization
  Canonicity Checker.

Print Assumptions Loquat.STLC_Intrinsic.Syntax.ren.
Print Assumptions Loquat.STLC_Intrinsic.Syntax.subst.
Print Assumptions Loquat.STLC_Intrinsic.Safety.progress.
Print Assumptions Loquat.STLC_Intrinsic.Safety.type_safety.
Print Assumptions Loquat.STLC_Intrinsic.Determinism.step_deterministic.
Print Assumptions Loquat.STLC_Intrinsic.Normalization.normalization.
Print Assumptions Loquat.STLC_Intrinsic.Canonicity.canonicity.
Print Assumptions Loquat.STLC_Intrinsic.Canonicity.canonicity_arr.
Print Assumptions Loquat.STLC_Intrinsic.Checker.elab_sound.
Print Assumptions Loquat.STLC_Intrinsic.Checker.elab_complete.
Print Assumptions Loquat.STLC_Intrinsic.Checker.check_correct.
Print Assumptions Loquat.STLC_Intrinsic.Checker.typable_dec.

(** * STLC_Scoped *)

From Loquat.STLC_Scoped Require Substitution Safety Determinism
  Normalization Canonicity Checker.

Print Assumptions Loquat.STLC_Scoped.Substitution.typing_ren.
Print Assumptions Loquat.STLC_Scoped.Substitution.typing_subst.
Print Assumptions Loquat.STLC_Scoped.Substitution.typing_subst1.
Print Assumptions Loquat.STLC_Scoped.Safety.preservation.
Print Assumptions Loquat.STLC_Scoped.Safety.progress.
Print Assumptions Loquat.STLC_Scoped.Safety.type_safety.
Print Assumptions Loquat.STLC_Scoped.Determinism.step_deterministic.
Print Assumptions Loquat.STLC_Scoped.Normalization.normalization.
Print Assumptions Loquat.STLC_Scoped.Canonicity.canonicity.
Print Assumptions Loquat.STLC_Scoped.Canonicity.canonicity_arr.
Print Assumptions Loquat.STLC_Scoped.Checker.infer_sound.
Print Assumptions Loquat.STLC_Scoped.Checker.infer_complete.
Print Assumptions Loquat.STLC_Scoped.Checker.check_correct.
Print Assumptions Loquat.STLC_Scoped.Checker.has_type_dec.

(** * STLC_NbE *)

(** STLC_NbE extends STLC: its typing, its stability and its safety are
    STLC's, listed again here for this system. *)

From Loquat.STLC_NbE Require Conversion ConvStability.

Print Assumptions Loquat.STLC.Substitution.typing_ren.
Print Assumptions Loquat.STLC.Substitution.typing_subst.
Print Assumptions Loquat.STLC_NbE.Conversion.conv_typed.
Print Assumptions Loquat.STLC_NbE.ConvStability.conv_ren.
Print Assumptions Loquat.STLC_NbE.ConvStability.conv_subst.
Print Assumptions Loquat.STLC_NbE.ConvStability.step_conv.
Print Assumptions Loquat.STLC.Safety.preservation.
Print Assumptions Loquat.STLC.Safety.progress.
Print Assumptions Loquat.STLC.Safety.type_safety.

From Loquat.STLC_NbE Require Normalization Canonicity Checker.

Print Assumptions Loquat.STLC_NbE.LogicalRelation.reflect_reify.
Print Assumptions Loquat.STLC_NbE.Normalization.fundamental.
Print Assumptions Loquat.STLC_NbE.Normalization.nbe_sound.
Print Assumptions Loquat.STLC_NbE.Normalization.normalization.
Print Assumptions Loquat.STLC_NbE.Canonicity.canonicity.
Print Assumptions Loquat.STLC_NbE.Canonicity.canonicity_arr.
Print Assumptions Loquat.STLC_NbE.Checker.infer_sound.
Print Assumptions Loquat.STLC_NbE.Checker.infer_complete.
Print Assumptions Loquat.STLC_NbE.Checker.check_correct.
Print Assumptions Loquat.STLC_NbE.Checker.has_type_dec.
Print Assumptions Loquat.STLC_NbE.Checker.norm_correct.

(** * SystemF *)

From Loquat.SystemF Require Substitution Safety Normalization Consistency
  Checker.

Print Assumptions Loquat.SystemF.Substitution.typing_subst_ty.
Print Assumptions Loquat.SystemF.Substitution.typing_ren.
Print Assumptions Loquat.SystemF.Substitution.typing_subst.
Print Assumptions Loquat.SystemF.Safety.preservation.
Print Assumptions Loquat.SystemF.Safety.progress.
Print Assumptions Loquat.SystemF.Safety.type_safety.
Print Assumptions Loquat.SystemF.Normalization.normalization.
Print Assumptions Loquat.SystemF.Consistency.consistency.
Print Assumptions Loquat.SystemF.Consistency.canonicity_bool.
Print Assumptions Loquat.SystemF.Checker.infer_sound.
Print Assumptions Loquat.SystemF.Checker.infer_complete.
Print Assumptions Loquat.SystemF.Checker.check_correct.
Print Assumptions Loquat.SystemF.Checker.has_type_dec.

(** * Linear *)

From Loquat.Linear Require Substitution Safety Bound Normalization Checker.

Print Assumptions Loquat.Linear.Substitution.typing_weaken_at.
Print Assumptions Loquat.Linear.Substitution.typing_strengthen.
Print Assumptions Loquat.Linear.Substitution.typing_subst.
Print Assumptions Loquat.Linear.Safety.preservation.
Print Assumptions Loquat.Linear.Safety.progress.
Print Assumptions Loquat.Linear.Safety.type_safety.
Print Assumptions Loquat.Linear.Bound.usage.
Print Assumptions Loquat.Linear.Bound.step_size.
Print Assumptions Loquat.Linear.Bound.steps_bound.
Print Assumptions Loquat.Linear.Normalization.normalization.
Print Assumptions Loquat.Linear.Checker.infer_sound.
Print Assumptions Loquat.Linear.Checker.infer_complete.
Print Assumptions Loquat.Linear.Checker.check_correct.
Print Assumptions Loquat.Linear.Checker.has_type_dec.

(** * Graded *)

From Loquat.Graded Require Semiring Usage Substitution Safety Determinism
  Normalization UsageSubst Bound UsageInference Checker.

Print Assumptions Loquat.Graded.Semiring.linear.
Print Assumptions Loquat.Graded.Semiring.affine.
Print Assumptions Loquat.Graded.Semiring.counting.
Print Assumptions Loquat.Graded.Substitution.typing_ren.
Print Assumptions Loquat.Graded.Substitution.typing_subst.
Print Assumptions Loquat.Graded.Safety.preservation.
Print Assumptions Loquat.Graded.Safety.progress.
Print Assumptions Loquat.Graded.Safety.type_safety.
Print Assumptions Loquat.Graded.Determinism.step_deterministic.
Print Assumptions Loquat.Graded.Normalization.normalization.
Print Assumptions Loquat.Graded.UsageSubst.usage_weaken_at.
Print Assumptions Loquat.Graded.UsageSubst.usage_subst_at.
Print Assumptions Loquat.Graded.Bound.usage_preservation.
Print Assumptions Loquat.Graded.Bound.usage_steps.
Print Assumptions Loquat.Graded.Checker.infer_sound.
Print Assumptions Loquat.Graded.Checker.infer_complete.
Print Assumptions Loquat.Graded.UsageInference.usage_inference.
Print Assumptions Loquat.Graded.Checker.check_correct.
Print Assumptions Loquat.Graded.Checker.check_dec.

(** * Fuzz *)

From Loquat.Fuzz Require Grade Sensitivity Substitution Safety Determinism
  Normalization Bound SensInference Checker.

Print Assumptions Loquat.Fuzz.Sensitivity.sensitivities.
Print Assumptions Loquat.Fuzz.Grade.mul_assoc.
Print Assumptions Loquat.Fuzz.Grade.mul_add_r.
Print Assumptions Loquat.Fuzz.Grade.mul_mono.
Print Assumptions Loquat.Fuzz.Substitution.typing_ren.
Print Assumptions Loquat.Fuzz.Substitution.typing_subst.
Print Assumptions Loquat.Fuzz.Safety.preservation.
Print Assumptions Loquat.Fuzz.Safety.progress.
Print Assumptions Loquat.Fuzz.Safety.type_safety.
Print Assumptions Loquat.Fuzz.Determinism.step_deterministic.
Print Assumptions Loquat.Fuzz.Normalization.normalization.
Print Assumptions Loquat.Fuzz.Bound.metric_preservation.
Print Assumptions Loquat.Fuzz.Bound.sensitivity_num.
Print Assumptions Loquat.Fuzz.SensInference.sens_inference.
Print Assumptions Loquat.Fuzz.Checker.infer_sound.
Print Assumptions Loquat.Fuzz.Checker.infer_complete.
Print Assumptions Loquat.Fuzz.Checker.check_correct.
Print Assumptions Loquat.Fuzz.Checker.check_dec.

(** * NumFuzz *)

From Loquat.NumFuzz Require Weakening Substitution Safety Normalization
  Fundamental Bound Bounds ScaledBounds Annotated CheckerSound
  CheckerComplete.

Print Assumptions Loquat.NumFuzz.Weakening.typing_weaken_at.
Print Assumptions Loquat.NumFuzz.Weakening.typing_weaken.
Print Assumptions Loquat.NumFuzz.Substitution.typing_subst_at.
Print Assumptions Loquat.NumFuzz.Substitution.typing_subst1.
Print Assumptions Loquat.NumFuzz.Substitution.typing_subst2.
Print Assumptions Loquat.NumFuzz.Safety.preservation.
Print Assumptions Loquat.NumFuzz.Safety.progress.
Print Assumptions Loquat.NumFuzz.Safety.step_deterministic.
Print Assumptions Loquat.NumFuzz.Normalization.fundamental.
Print Assumptions Loquat.NumFuzz.Normalization.normalization.
Print Assumptions Loquat.NumFuzz.Normalization.normalization_mon.
Print Assumptions Loquat.NumFuzz.Fundamental.metric_preservation.
Print Assumptions Loquat.NumFuzz.Bound.error_soundness.
Print Assumptions Loquat.NumFuzz.Bound.error_sensitivity.
Print Assumptions Loquat.NumFuzz.Bounds.sat_badd.
Print Assumptions Loquat.NumFuzz.Bounds.sat_bmax.
Print Assumptions Loquat.NumFuzz.ScaledBounds.sat_bmul.
Print Assumptions Loquat.NumFuzz.ScaledBounds.bdiv_some.
Print Assumptions Loquat.NumFuzz.ScaledBounds.bdiv_none.
Print Assumptions Loquat.NumFuzz.ScaledBounds.common_scale.
Print Assumptions Loquat.NumFuzz.Annotated.atyped_erase.
Print Assumptions Loquat.NumFuzz.Annotated.typed_annotate.
Print Assumptions Loquat.NumFuzz.CheckerSound.synth_sound.
Print Assumptions Loquat.NumFuzz.CheckerSound.check_sound.
Print Assumptions Loquat.NumFuzz.CheckerComplete.synth_complete.
Print Assumptions Loquat.NumFuzz.CheckerComplete.check_correct.
Print Assumptions Loquat.NumFuzz.CheckerComplete.check_dec.

(** * Cost *)

From Loquat.Cost Require
  Substitution Safety Bound Determinism Normalization Canonicity Checker.

Print Assumptions Loquat.Cost.Substitution.typing_ren.
Print Assumptions Loquat.Cost.Substitution.typing_subst.
Print Assumptions Loquat.Cost.Safety.preservation.
Print Assumptions Loquat.Cost.Safety.progress.
Print Assumptions Loquat.Cost.Safety.exec_preservation.
Print Assumptions Loquat.Cost.Safety.exec_progress.
Print Assumptions Loquat.Cost.Safety.type_safety.
Print Assumptions Loquat.Cost.Bound.cost_bound.
Print Assumptions Loquat.Cost.Determinism.step_deterministic.
Print Assumptions Loquat.Cost.Normalization.normalization.
Print Assumptions Loquat.Cost.Normalization.exec_normalization.
Print Assumptions Loquat.Cost.Canonicity.canonicity.
Print Assumptions Loquat.Cost.Canonicity.exec_canonicity.
Print Assumptions Loquat.Cost.Checker.infer_sound.
Print Assumptions Loquat.Cost.Checker.infer_complete.
Print Assumptions Loquat.Cost.Checker.check_correct.
Print Assumptions Loquat.Cost.Checker.has_type_dec.

(** * AARA *)

From Loquat.AARA Require Substitution Safety Bound Checker.

Print Assumptions Loquat.AARA.Substitution.typing_app.
Print Assumptions Loquat.AARA.Substitution.typing_subst.
Print Assumptions Loquat.AARA.Safety.preservation.
Print Assumptions Loquat.AARA.Safety.progress.
Print Assumptions Loquat.AARA.Safety.type_safety.
Print Assumptions Loquat.AARA.Bound.cost_bound.
Print Assumptions Loquat.AARA.Bound.call_bound.
Print Assumptions Loquat.AARA.Checker.check_correct.
Print Assumptions Loquat.AARA.Checker.has_type_dec.

(** * Session *)

From Loquat.Session Require Renaming Safety Progress Checker.

Print Assumptions Loquat.Session.Renaming.typing_ren.
Print Assumptions Loquat.Session.Renaming.occurs_iff.
Print Assumptions Loquat.Session.Safety.preservation.
Print Assumptions Loquat.Session.Safety.comm_safe.
Print Assumptions Loquat.Session.Progress.progress.
Print Assumptions Loquat.Session.Progress.deadlock_freedom.
Print Assumptions Loquat.Session.Progress.no_closed.
Print Assumptions Loquat.Session.Checker.check_sound.
Print Assumptions Loquat.Session.Checker.check_complete.
Print Assumptions Loquat.Session.Checker.check_correct.
Print Assumptions Loquat.Session.Checker.has_type_dec.

From Loquat.Session Require RenamingSteps Hereditary Normalization.

Print Assumptions Loquat.Session.RenamingSteps.step_ren.
Print Assumptions Loquat.Session.Hereditary.hn_ren.
Print Assumptions Loquat.Session.Normalization.cut_HN.
Print Assumptions Loquat.Session.Normalization.typed_HN.
Print Assumptions Loquat.Session.Normalization.top_cut_elim.
Print Assumptions Loquat.Session.Normalization.pass_cut_elim.

(** * Certificates of the Dec cells *)

From Loquat.Certificates Require DecNonDependent.

Print Assumptions Loquat.Certificates.DecNonDependent.stlc_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.systemt_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.stlc_intrinsic_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.stlc_scoped_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.stlc_nbe_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.systemf_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.linear_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.graded_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.fuzz_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.numfuzz_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.cost_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.aara_dec.
Print Assumptions Loquat.Certificates.DecNonDependent.session_dec.

(** * Certificates of the Cons cells *)

From Loquat.Certificates Require ConsNonDependent.

Print Assumptions Loquat.Certificates.ConsNonDependent.stlc_canonical.
Print Assumptions Loquat.Certificates.ConsNonDependent.systemt_canonical.
Print Assumptions Loquat.Certificates.ConsNonDependent.stlc_intrinsic_canonical.
Print Assumptions Loquat.Certificates.ConsNonDependent.stlc_scoped_canonical.
Print Assumptions Loquat.Certificates.ConsNonDependent.stlc_nbe_canonical.
Print Assumptions Loquat.Certificates.ConsNonDependent.systemf_consistent.
Print Assumptions Loquat.Certificates.ConsNonDependent.cost_canonical.
Print Assumptions Loquat.Certificates.ConsNonDependent.session_consistent.

(** * Certificates of the Norm cells *)

From Loquat.Certificates Require NormNonDependent.

Print Assumptions Loquat.Certificates.NormNonDependent.stlc_normalizing.
Print Assumptions Loquat.Certificates.NormNonDependent.systemt_normalizing.
Print Assumptions Loquat.Certificates.NormNonDependent.stlc_intrinsic_normalizing.
Print Assumptions Loquat.Certificates.NormNonDependent.stlc_scoped_normalizing.
Print Assumptions Loquat.Certificates.NormNonDependent.stlc_nbe_normalizing.
Print Assumptions Loquat.Certificates.NormNonDependent.systemf_normalizing.
Print Assumptions Loquat.Certificates.NormNonDependent.linear_normalizing.
Print Assumptions Loquat.Certificates.NormNonDependent.graded_normalizing.
Print Assumptions Loquat.Certificates.NormNonDependent.fuzz_normalizing.
Print Assumptions Loquat.Certificates.NormNonDependent.numfuzz_normalizing.
Print Assumptions Loquat.Certificates.NormNonDependent.cost_normalizing.
Print Assumptions Loquat.Certificates.NormNonDependent.session_normalizing.
