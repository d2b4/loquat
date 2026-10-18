(** The headline theorems of the dependent ladder, each checked for
    axioms.

    Source: Written here.

    System: audit. Layer: audit.
    Dependencies: the headline files of the systems in section 6 of the
    system map.

    License: MIT. *)

(** [scripts/check_assumptions.sh] compiles every file in [audit/] and
    fails unless every [Print Assumptions] prints "Closed under the
    global context". The systems of sections 1 to 5 of the map are in
    [Assumptions.v]; this file holds the dependent ladder, so that
    neither file passes the size limit. *)

(** * MLTT (D1) *)

From Loquat.MLTT Require Syntax.All DeclarativeInduction Examples.

Print Assumptions Loquat.MLTT.Syntax.NormalForms.whne_uniq.
Print Assumptions Loquat.MLTT.Syntax.NormalForms.isType_uniq.
Print Assumptions Loquat.MLTT.Syntax.UntypedReduction.ored_det.
Print Assumptions Loquat.MLTT.Syntax.UntypedReduction.whred_det.
Print Assumptions Loquat.MLTT.Syntax.UntypedReductionLemmas.credalg_str.
Print Assumptions Loquat.MLTT.DeclarativeInduction.WfDeclInduction.
Print Assumptions Loquat.MLTT.DeclarativeInduction._termGen.
Print Assumptions Loquat.MLTT.Examples.red_typed.

From Loquat.MLTT.TypingProperties Require DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance Examples.
From Loquat.MLTT Require GenericDeterminism.

Print Assumptions Loquat.MLTT.TypingProperties.DeclarativeProperties.typing_wk.
Print Assumptions Loquat.MLTT.TypingProperties.DeclarativeBoundaries.boundary_tm_conv_ctx.
Print Assumptions Loquat.MLTT.TypingProperties.DeclarativeBoundaries.redtmdecl_wk.
Print Assumptions Loquat.MLTT.TypingProperties.WeakDeclarativeInstance.WeakDeclarativeTypingProperties.DeclarativeTypingProperties.
Print Assumptions Loquat.MLTT.GenericDeterminism.redtmwf_det.
Print Assumptions Loquat.MLTT.TypingProperties.Examples.ty_id_nat_wk.

From Loquat.MLTT Require LogicalRelation.
From Loquat.MLTT.LogicalRelation Require Examples.

Print Assumptions Loquat.MLTT.LogicalRelation.Definition.Universe.level_unique.
Print Assumptions Loquat.MLTT.LogicalRelation.Definition.Nat.NatRedTmEq.NatRedEqInduction.
Print Assumptions Loquat.MLTT.LogicalRelation.Definition.Def.redTyRecFwd.
Print Assumptions Loquat.MLTT.LogicalRelation.Examples.lr_zero.

From Loquat.MLTT.LogicalRelation Require Properties.

Print Assumptions Loquat.MLTT.LogicalRelation.Escape.escapeTm.
Print Assumptions Loquat.MLTT.LogicalRelation.Irrelevance.irrLR.
Print Assumptions Loquat.MLTT.LogicalRelation.Irrelevance.cumLR.
Print Assumptions Loquat.MLTT.LogicalRelation.Symmetry.symLR.
Print Assumptions Loquat.MLTT.LogicalRelation.Transitivity.transLR.
Print Assumptions Loquat.MLTT.LogicalRelation.TransitivityConsequences.perLRTm.
Print Assumptions Loquat.MLTT.LogicalRelation.Weakening.wkLR.
Print Assumptions Loquat.MLTT.LogicalRelation.Neutral.reflectLR.
Print Assumptions Loquat.MLTT.LogicalRelation.InstKripke.instKripkeSubstTm.
Print Assumptions Loquat.MLTT.LogicalRelation.Reduction.redSubstTmEq.
Print Assumptions Loquat.MLTT.LogicalRelation.Reduction.redTmFwd'.
Print Assumptions Loquat.MLTT.LogicalRelation.NormalRed.normRedΠ.

From Loquat.MLTT.LogicalRelation.Introductions Require Nat Empty.
From Loquat.MLTT.Validity Require Escape.

Print Assumptions Loquat.MLTT.LogicalRelation.Introductions.Application.appcongTerm.
Print Assumptions Loquat.MLTT.LogicalRelation.Introductions.Nat.natElimRedEq.
Print Assumptions Loquat.MLTT.LogicalRelation.Introductions.Empty.emptyElimRedEq.
Print Assumptions Loquat.MLTT.Validity.Irrelevance.transValid.
Print Assumptions Loquat.MLTT.Validity.IrrelevancePER.transValidTm.
Print Assumptions Loquat.MLTT.Validity.Escape.escapeValidTm.
Print Assumptions Loquat.MLTT.Validity.Escape.wkValidTm.
Print Assumptions Loquat.MLTT.Validity.Escape.substSTm.

From Loquat.MLTT.Validity.Introductions Require Var Pi Eta SimpleArr Nat Empty.

Print Assumptions Loquat.MLTT.Validity.Introductions.Var.varnValid.
Print Assumptions Loquat.MLTT.Validity.Introductions.Pi.PiValidU.
Print Assumptions Loquat.MLTT.Validity.Introductions.Application.appValid.
Print Assumptions Loquat.MLTT.Validity.Introductions.Lambda.lamValid.
Print Assumptions Loquat.MLTT.Validity.Introductions.Lambda.betaValid.
Print Assumptions Loquat.MLTT.Validity.Introductions.Eta.etaValid.
Print Assumptions Loquat.MLTT.Validity.Introductions.Nat.natElimValid.
Print Assumptions Loquat.MLTT.Validity.Introductions.Nat.natElimSuccValid.
Print Assumptions Loquat.MLTT.Validity.Introductions.Empty.emptyElimValid.

From Loquat.MLTT.Fundamental Require Fundamental.
From Loquat.MLTT.TypingProperties Require Substitution.

Print Assumptions Loquat.MLTT.Fundamental.Fundamental.Fundamental.
Print Assumptions Loquat.MLTT.Fundamental.Fundamental.Fundamental_subst_conv.
Print Assumptions Loquat.MLTT.TypingProperties.Substitution._typing_subst.
Print Assumptions Loquat.MLTT.TypingProperties.Substitution.TypingSubstLogRel.

From Loquat.MLTT.TypingProperties Require Boundary ConvCtx TypeConstructors
  SubjectReduction.

Print Assumptions Loquat.MLTT.TypingProperties.Boundary.boundary.
Print Assumptions Loquat.MLTT.TypingProperties.ConvCtx.stability.
Print Assumptions Loquat.MLTT.TypingProperties.TypeConstructors._ty_conv_inj.
Print Assumptions Loquat.MLTT.TypingProperties.SubjectReduction.subject_reduction_closed.
Print Assumptions Loquat.MLTT.TypingProperties.SubjectReduction.subject_reduction_type_closed.

From Loquat.MLTT.TypingProperties Require NormalisationDefinition Normalisation.

Print Assumptions Loquat.MLTT.TypingProperties.NormalisationDefinition.normalising_zero.
Print Assumptions Loquat.MLTT.TypingProperties.Normalisation._tm_norm.
Print Assumptions Loquat.MLTT.TypingProperties.Normalisation._ty_norm.
Print Assumptions Loquat.MLTT.TypingProperties.Normalisation.NormalisationLogRel.

From Loquat.MLTT.TypingProperties Require Consistency Canonicity.

Print Assumptions Loquat.MLTT.TypingProperties.Consistency.no_neutral_empty_ctx_closed.
Print Assumptions Loquat.MLTT.TypingProperties.Consistency.consistency_closed.
Print Assumptions Loquat.MLTT.TypingProperties.Canonicity.nat_canonicity.

From Loquat.MLTT.TypingProperties Require NeutralConv NeutralConvPER
  DeclarativeInstance.

Print Assumptions Loquat.MLTT.TypingProperties.NeutralConv.neu_inj_conv_neu.
Print Assumptions Loquat.MLTT.TypingProperties.NeutralConv.conv_neu_neu_inj.
Print Assumptions Loquat.MLTT.TypingProperties.NeutralConvPER.conv_neu_typing_unique.
Print Assumptions Loquat.MLTT.TypingProperties.NeutralConvPER.conv_neu_trans.
Print Assumptions Loquat.MLTT.TypingProperties.DeclarativeInstance.DeclarativeTypingProperties.DeclarativeTypingProperties.

From Loquat.MLTT Require AlgorithmicInstances AlgorithmicExamples.

Print Assumptions Loquat.MLTT.AlgorithmicInstances.AlgoConvInduction.
Print Assumptions Loquat.MLTT.AlgorithmicInstances.AlgoTypingInduction.
Print Assumptions Loquat.MLTT.AlgorithmicExamples.conv_tm_red_eta.
Print Assumptions Loquat.MLTT.AlgorithmicExamples.check_app.

From Loquat.MLTT.Algorithmic Require BundledConv ConvSoundness TypingSoundness
  Soundness.

Print Assumptions Loquat.MLTT.Algorithmic.BundledConv.algo_conv_discipline.
Print Assumptions Loquat.MLTT.Algorithmic.ConvSoundness.algo_conv_sound.
Print Assumptions Loquat.MLTT.Algorithmic.ConvSoundness.bn_conv_sound.
Print Assumptions Loquat.MLTT.Algorithmic.TypingSoundness.algo_typing_sound_generic.
Print Assumptions Loquat.MLTT.Algorithmic.TypingSoundness.algo_infer_unique.
Print Assumptions Loquat.MLTT.Algorithmic.TypingSoundness.bn_typing_sound.
Print Assumptions Loquat.MLTT.Algorithmic.Soundness.algo_conv_ty_sound_closed.
Print Assumptions Loquat.MLTT.Algorithmic.Soundness.algo_conv_tm_sound_closed.
Print Assumptions Loquat.MLTT.Algorithmic.Soundness.algo_wf_ty_sound_closed.
Print Assumptions Loquat.MLTT.Algorithmic.Soundness.algo_infer_sound_closed.
Print Assumptions Loquat.MLTT.Algorithmic.Soundness.algo_check_sound_closed.
Print Assumptions Loquat.MLTT.Algorithmic.Soundness.bn_conv_beta.

From Loquat.MLTT.Algorithmic Require ConvWeakening ConvProperties ConvConv
  ConvConvAlgo.

Print Assumptions Loquat.MLTT.Algorithmic.ConvWeakening.algo_conv_wk.
Print Assumptions Loquat.MLTT.Algorithmic.ConvWeakening.algo_conv_shift.
Print Assumptions Loquat.MLTT.Algorithmic.ConvProperties.algo_conv_wh.
Print Assumptions Loquat.MLTT.Algorithmic.ConvProperties.algo_conv_det.
Print Assumptions Loquat.MLTT.Algorithmic.ConvProperties.algo_conv_tm_ty.
Print Assumptions Loquat.MLTT.Algorithmic.ConvConv.bundled_conv_conv.
Print Assumptions Loquat.MLTT.Algorithmic.ConvConvAlgo.algo_conv_conv.

From Loquat.MLTT.Algorithmic Require ConvSymmetry ConvTransitivity.

Print Assumptions Loquat.MLTT.Algorithmic.ConvSymmetry.algo_conv_sym.
Print Assumptions Loquat.MLTT.Algorithmic.ConvTransitivity.algo_conv_trans.

From Loquat.MLTT.Algorithmic Require ConvInstances ConvNeuInstance
  IntermediateInstance ConvCompleteness.

Print Assumptions Loquat.MLTT.Algorithmic.ConvInstances.AlgorithmicConvTmProperties.ConvTypeAlgProperties.
Print Assumptions Loquat.MLTT.Algorithmic.ConvInstances.AlgorithmicConvTmProperties.ConvTermAlgProperties.
Print Assumptions Loquat.MLTT.Algorithmic.ConvNeuInstance.AlgorithmicConvProperties.ConvNeuAlgProperties.
Print Assumptions Loquat.MLTT.Algorithmic.IntermediateInstance.IntermediateTypingProperties.IntermediateTypingProperties.
Print Assumptions Loquat.MLTT.Algorithmic.ConvCompleteness.ConvImpliesLogRel.
Print Assumptions Loquat.MLTT.Algorithmic.ConvCompleteness.TypingImpliesLogRel.
Print Assumptions Loquat.MLTT.Algorithmic.ConvCompleteness.bni_conv_complete.
Print Assumptions Loquat.MLTT.Algorithmic.ConvCompleteness.algo_conv_ty_complete_closed.
Print Assumptions Loquat.MLTT.Algorithmic.ConvCompleteness.algo_conv_tm_complete_closed.

From Loquat.MLTT.Algorithmic Require TypingWeakening TypingShapes
  AlgorithmicInstance TypingCompleteness.

Print Assumptions Loquat.MLTT.Algorithmic.TypingWeakening.algo_typing_wk.
Print Assumptions Loquat.MLTT.Algorithmic.TypingWeakening.algo_typing_shift.
Print Assumptions Loquat.MLTT.Algorithmic.TypingWeakening.algo_typing_det.
Print Assumptions Loquat.MLTT.Algorithmic.TypingShapes.algo_typing_small_large.
Print Assumptions Loquat.MLTT.Algorithmic.TypingShapes.infer_U.
Print Assumptions Loquat.MLTT.Algorithmic.TypingShapes.infer_nat.
Print Assumptions Loquat.MLTT.Algorithmic.TypingShapes.infer_empty.
Print Assumptions Loquat.MLTT.Algorithmic.TypingShapes.infer_prod.
Print Assumptions Loquat.MLTT.Algorithmic.TypingShapes.infer_U_ty.
Print Assumptions Loquat.MLTT.Algorithmic.AlgorithmicInstance.AlgorithmicTypingProperties.AlgorithmicTypingProperties.
Print Assumptions Loquat.MLTT.Algorithmic.TypingCompleteness.bn_typing_complete.
Print Assumptions Loquat.MLTT.Algorithmic.TypingCompleteness.algo_wf_ty_complete_closed.
Print Assumptions Loquat.MLTT.Algorithmic.TypingCompleteness.algo_infer_complete_closed.
Print Assumptions Loquat.MLTT.Algorithmic.TypingCompleteness.algo_check_complete_closed.
Print Assumptions Loquat.MLTT.Algorithmic.TypingCompleteness.type_uniqueness.

From Loquat.MLTT.TypingProperties Require DeepNormDefinition
  DeepNormProperties.
From Loquat.MLTT.Algorithmic Require DeepNormalisation.

Print Assumptions Loquat.MLTT.TypingProperties.DeepNormDefinition.dnorm_succ_zero.
Print Assumptions Loquat.MLTT.TypingProperties.DeepNormDefinition.DeepNormInduction.
Print Assumptions Loquat.MLTT.TypingProperties.DeepNormProperties.dnf_whnf.
Print Assumptions Loquat.MLTT.TypingProperties.DeepNormProperties.dnf_ren.
Print Assumptions Loquat.MLTT.TypingProperties.DeepNormProperties.dnf_det.
Print Assumptions Loquat.MLTT.Algorithmic.DeepNormalisation.algo_conv_dnorm.
Print Assumptions Loquat.MLTT.Algorithmic.DeepNormalisation.CompleteAlgoNormalisation.
Print Assumptions Loquat.MLTT.Algorithmic.DeepNormalisation.dnorm_tm_closed.
Print Assumptions Loquat.MLTT.Algorithmic.DeepNormalisation.dnorm_ty_closed.

From Loquat.MLTT.Checker Require DecisionBasics ConvDecision
  ConvDecisionClosed.

Print Assumptions Loquat.MLTT.Checker.DecisionBasics.dneu_conv_ty.
Print Assumptions Loquat.MLTT.Checker.DecisionBasics.dneu_red_conv_ty.
Print Assumptions Loquat.MLTT.Checker.ConvDecision._conv_dec.
Print Assumptions Loquat.MLTT.Checker.ConvDecisionClosed.algo_conv_ty_dec.
Print Assumptions Loquat.MLTT.Checker.ConvDecisionClosed.algo_conv_tm_dec.
Print Assumptions Loquat.MLTT.Checker.ConvDecisionClosed.conv_ty_dec_closed.
Print Assumptions Loquat.MLTT.Checker.ConvDecisionClosed.conv_tm_dec_closed.

From Loquat.MLTT.Checker Require TypingDecision Decidability.

Print Assumptions Loquat.MLTT.Checker.TypingDecision.term_eq_dec.
Print Assumptions Loquat.MLTT.Checker.TypingDecision.in_ctx_dec.
Print Assumptions Loquat.MLTT.Checker.TypingDecision.check_dec.
Print Assumptions Loquat.MLTT.Checker.TypingDecision._typing_dec.
Print Assumptions Loquat.MLTT.Checker.Decidability.algo_infer_dec.
Print Assumptions Loquat.MLTT.Checker.Decidability.algo_wf_ty_dec.
Print Assumptions Loquat.MLTT.Checker.Decidability.algo_check_dec.
Print Assumptions Loquat.MLTT.Checker.Decidability.typing_dec.
Print Assumptions Loquat.MLTT.Checker.Decidability.well_typed_dec.
Print Assumptions Loquat.MLTT.Checker.Decidability.wf_ty_dec.
Print Assumptions Loquat.MLTT.Checker.Decidability.wf_ctx_dec.

From Loquat.MLTT Require UntypedConversion.
From Loquat.MLTT.Algorithmic Require UConvInvariants UConvSoundness.

Print Assumptions Loquat.MLTT.UntypedConversion.uconv_beta.
Print Assumptions Loquat.MLTT.UntypedConversion.uconv_eta.
Print Assumptions Loquat.MLTT.UntypedConversion.algo_uconv_wh.
Print Assumptions Loquat.MLTT.Algorithmic.UConvSoundness.uconv_sound_decl.
Print Assumptions Loquat.MLTT.Algorithmic.UConvSoundness.uconv_ty_sound_closed.
Print Assumptions Loquat.MLTT.Algorithmic.UConvSoundness.uconv_tm_sound_closed.
