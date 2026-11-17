(** The headline theorems of the dependent ladder's algorithms, each
    checked for axioms: D1's Dec, the typed against untyped
    conversion experiment run on D1, D2's Dec, and D2-W's Dec as far as
    it goes.

    Source: Written here.

    System: audit. Layer: audit.

    License: MIT. *)

(** [scripts/check_assumptions.sh] compiles every file in [audit/] and
    fails unless every [Print Assumptions] prints "Closed under the
    global context". The other properties of the ladder are in
    [Dependent.v]; this file is split from it to keep both under the
    size limit. *)

(** * MLTT (D1), algorithms *)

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
  IntermediateInstance ConvCompleteness TypingCompleteness.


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
From Loquat.MLTT.Algorithmic Require UConvInvariants UConvSoundness
  UConvStrengthening UConvCompleteness UConvInvariantsRed UConvTyped
  UConvClosed UTyping UTypingTyped.
From Loquat.MLTT.Checker Require UTypingDecision.

Print Assumptions Loquat.MLTT.UntypedConversion.uconv_beta.
Print Assumptions Loquat.MLTT.UntypedConversion.uconv_eta.
Print Assumptions Loquat.MLTT.UntypedConversion.algo_uconv_wh.
Print Assumptions Loquat.MLTT.Algorithmic.UConvSoundness.uconv_sound_decl.
Print Assumptions Loquat.MLTT.Algorithmic.UConvSoundness.uconv_ty_sound_closed.
Print Assumptions Loquat.MLTT.Algorithmic.UConvSoundness.uconv_tm_sound_closed.
Print Assumptions Loquat.MLTT.Algorithmic.UConvStrengthening.algo_uconv_str.
Print Assumptions Loquat.MLTT.Algorithmic.UConvCompleteness.bundled_conv_uconv.
Print Assumptions Loquat.MLTT.Algorithmic.UConvCompleteness.uconv_ty_complete_closed.
Print Assumptions Loquat.MLTT.Algorithmic.UConvCompleteness.uconv_tm_complete_closed.
Print Assumptions Loquat.MLTT.Algorithmic.UConvInvariantsRed.ne_conv_conv.
Print Assumptions Loquat.MLTT.Algorithmic.UConvInvariantsRed.conv_wh_conv_red.
Print Assumptions Loquat.MLTT.Algorithmic.UConvTyped.uconv_tconv.
Print Assumptions Loquat.MLTT.Algorithmic.UConvClosed.uconv_ty_tconv_closed.
Print Assumptions Loquat.MLTT.Algorithmic.UConvClosed.uconv_tm_tconv_closed.
Print Assumptions Loquat.MLTT.Algorithmic.UConvClosed.uconv_ty_decl_iff.
Print Assumptions Loquat.MLTT.Algorithmic.UConvClosed.uconv_tm_decl_iff.
Print Assumptions Loquat.MLTT.Algorithmic.UTyping.ual_check_id.
Print Assumptions Loquat.MLTT.Algorithmic.UTyping.ual_check_beta.
Print Assumptions Loquat.MLTT.Algorithmic.UTyping.ual_wf_ty_sound_closed.
Print Assumptions Loquat.MLTT.Algorithmic.UTyping.ual_infer_sound_closed.
Print Assumptions Loquat.MLTT.Algorithmic.UTyping.ual_check_sound_closed.
Print Assumptions Loquat.MLTT.Algorithmic.UTypingTyped.ual_al_typing.
Print Assumptions Loquat.MLTT.Algorithmic.UTypingTyped.al_ual_typing.
Print Assumptions Loquat.MLTT.Checker.UTypingDecision.ual_wf_ty_complete_closed.
Print Assumptions Loquat.MLTT.Checker.UTypingDecision.ual_infer_complete_closed.
Print Assumptions Loquat.MLTT.Checker.UTypingDecision.ual_check_complete_closed.
Print Assumptions Loquat.MLTT.Checker.UTypingDecision.ual_infer_dec.
Print Assumptions Loquat.MLTT.Checker.UTypingDecision.ual_wf_ty_dec.
Print Assumptions Loquat.MLTT.Checker.UTypingDecision.ual_check_dec.

(** * MLTTSigmaId (D2), algorithms *)

From Loquat.MLTTSigmaId.TypingProperties Require NeutralConv NeutralConvPER
  DeclarativeInstance.

Print Assumptions Loquat.MLTTSigmaId.TypingProperties.NeutralConv.neu_inj_conv_neu.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.NeutralConv.conv_neu_neu_inj.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.NeutralConvPER.conv_neu_typing_unique.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.NeutralConvPER.conv_neu_trans.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.DeclarativeInstance.DeclarativeTypingProperties.DeclarativeTypingProperties.

From Loquat.MLTTSigmaId Require AlgorithmicInstances AlgorithmicExamples.

Print Assumptions Loquat.MLTTSigmaId.AlgorithmicInstances.AlgoConvInduction.
Print Assumptions Loquat.MLTTSigmaId.AlgorithmicInstances.AlgoTypingInduction.
Print Assumptions Loquat.MLTTSigmaId.AlgorithmicExamples.conv_tm_red_pair_eta.
Print Assumptions Loquat.MLTTSigmaId.AlgorithmicExamples.inf_pair.
Print Assumptions Loquat.MLTTSigmaId.AlgorithmicExamples.inf_refl.

From Loquat.MLTTSigmaId.Algorithmic Require BundledConv ConvSoundness TypingSoundness
  Soundness.

Print Assumptions Loquat.MLTTSigmaId.Algorithmic.BundledConv.algo_conv_discipline.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvSoundness.algo_conv_sound.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvSoundness.bn_conv_sound.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingSoundness.algo_typing_sound_generic.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingSoundness.algo_infer_unique.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingSoundness.bn_typing_sound.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.Soundness.algo_conv_ty_sound_closed.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.Soundness.algo_conv_tm_sound_closed.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.Soundness.algo_wf_ty_sound_closed.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.Soundness.algo_infer_sound_closed.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.Soundness.algo_check_sound_closed.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.Soundness.bn_conv_beta.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.Soundness.bn_check_pair.

From Loquat.MLTTSigmaId.Algorithmic Require ConvWeakening ConvProperties ConvConv
  ConvConvAlgo.

Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvWeakening.algo_conv_wk.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvWeakening.algo_conv_shift.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvProperties.algo_conv_wh.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvProperties.algo_conv_det.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvProperties.algo_conv_tm_ty.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvConv.bundled_conv_conv.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvConvAlgo.algo_conv_conv.

From Loquat.MLTTSigmaId.Algorithmic Require ConvSymmetry ConvTransitivity.

Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvSymmetry.algo_conv_sym.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvTransitivity.algo_conv_trans.

From Loquat.MLTTSigmaId.Algorithmic Require ConvInstances ConvNeuInstance
  IntermediateInstance ConvCompleteness TypingCompleteness.


Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvInstances.AlgorithmicConvTmProperties.ConvTypeAlgProperties.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvInstances.AlgorithmicConvTmProperties.ConvTermAlgProperties.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvNeuInstance.AlgorithmicConvProperties.ConvNeuAlgProperties.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.IntermediateInstance.IntermediateTypingProperties.IntermediateTypingProperties.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvCompleteness.ConvImpliesLogRel.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvCompleteness.TypingImpliesLogRel.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvCompleteness.bni_conv_complete.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvCompleteness.algo_conv_ty_complete_closed.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.ConvCompleteness.algo_conv_tm_complete_closed.

From Loquat.MLTTSigmaId.Algorithmic Require TypingWeakening TypingShapes
  AlgorithmicInstance TypingCompleteness.

Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingWeakening.algo_typing_wk.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingWeakening.algo_typing_shift.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingWeakening.algo_typing_det.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingShapes.algo_typing_small_large.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingShapes.infer_U.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingShapes.infer_nat.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingShapes.infer_empty.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingShapes.infer_prod.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingShapes.infer_sig.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingShapes.infer_U_ty.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.AlgorithmicInstance.AlgorithmicTypingProperties.AlgorithmicTypingProperties.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingCompleteness.bn_typing_complete.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingCompleteness.algo_wf_ty_complete_closed.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingCompleteness.algo_infer_complete_closed.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingCompleteness.algo_check_complete_closed.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.TypingCompleteness.type_uniqueness.

From Loquat.MLTTSigmaId.Checker Require DecisionBasics ConvDecision
  ConvDecisionClosed.

Print Assumptions Loquat.MLTTSigmaId.Checker.DecisionBasics.dneu_conv_ty.
Print Assumptions Loquat.MLTTSigmaId.Checker.DecisionBasics.dneu_red_conv_ty.
Print Assumptions Loquat.MLTTSigmaId.Checker.ConvDecision._conv_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.ConvDecisionClosed.algo_conv_ty_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.ConvDecisionClosed.algo_conv_tm_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.ConvDecisionClosed.conv_ty_dec_closed.
Print Assumptions Loquat.MLTTSigmaId.Checker.ConvDecisionClosed.conv_tm_dec_closed.

From Loquat.MLTTSigmaId.Checker Require TypingDecision Decidability.

Print Assumptions Loquat.MLTTSigmaId.Checker.TypingDecision.term_eq_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.TypingDecision.in_ctx_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.TypingDecision.check_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.TypingDecision._typing_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.Decidability.algo_infer_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.Decidability.algo_wf_ty_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.Decidability.algo_check_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.Decidability.typing_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.Decidability.well_typed_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.Decidability.wf_ty_dec.
Print Assumptions Loquat.MLTTSigmaId.Checker.Decidability.wf_ctx_dec.

(** * MLTTSigmaId_WeakJ (D2-W), algorithms *)

From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require NeutralConv NeutralConvPER
  DeclarativeInstance.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.NeutralConv.neu_inj_conv_neu.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.NeutralConv.conv_neu_neu_inj.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.NeutralConvPER.conv_neu_typing_unique.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.NeutralConvPER.conv_neu_trans.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance.DeclarativeTypingProperties.DeclarativeTypingProperties.

From Loquat.MLTTSigmaId_WeakJ Require AlgorithmicInstances AlgorithmicExamples.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.AlgorithmicInstances.AlgoConvInduction.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.AlgorithmicInstances.AlgoTypingInduction.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.AlgorithmicExamples.conv_neu_idelim_refl.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.AlgorithmicExamples.inf_idelim_comp.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.AlgorithmicExamples.inf_pair.

From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require BundledConv ConvSoundness TypingSoundness
  Soundness.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.BundledConv.algo_conv_discipline.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvSoundness.algo_conv_sound.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvSoundness.bn_conv_sound.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingSoundness.algo_typing_sound_generic.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingSoundness.algo_infer_unique.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingSoundness.bn_typing_sound.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.Soundness.algo_conv_ty_sound_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.Soundness.algo_conv_tm_sound_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.Soundness.algo_wf_ty_sound_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.Soundness.algo_infer_sound_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.Soundness.algo_check_sound_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.Soundness.bn_conv_beta.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.Soundness.bn_check_pair.

From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require ConvWeakening ConvProperties ConvConv
  ConvConvAlgo.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvWeakening.algo_conv_wk.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvWeakening.algo_conv_shift.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvProperties.algo_conv_wh.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvProperties.algo_conv_det.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvProperties.algo_conv_tm_ty.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvConv.bundled_conv_conv.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvConvAlgo.algo_conv_conv.

From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require ConvSymmetry ConvTransitivity.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvSymmetry.algo_conv_sym.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvTransitivity.algo_conv_trans.

From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require ConvInstances ConvNeuInstance
  IntermediateInstance ConvCompleteness TypingCompleteness.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvInstances.AlgorithmicConvTmProperties.ConvTypeAlgProperties.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvInstances.AlgorithmicConvTmProperties.ConvTermAlgProperties.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvNeuInstance.AlgorithmicConvProperties.ConvNeuAlgProperties.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.IntermediateInstance.IntermediateTypingProperties.IntermediateTypingProperties.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvCompleteness.ConvImpliesLogRel.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvCompleteness.TypingImpliesLogRel.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvCompleteness.bni_conv_complete.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvCompleteness.algo_conv_ty_complete_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.ConvCompleteness.algo_conv_tm_complete_closed.

From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require TypingWeakening TypingShapes
  AlgorithmicInstance TypingCompleteness.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingWeakening.algo_typing_wk.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingWeakening.algo_typing_shift.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingWeakening.algo_typing_det.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingShapes.algo_typing_small_large.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingShapes.infer_U.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingShapes.infer_nat.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingShapes.infer_empty.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingShapes.infer_prod.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingShapes.infer_sig.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingShapes.infer_U_ty.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.AlgorithmicInstance.AlgorithmicTypingProperties.AlgorithmicTypingProperties.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingCompleteness.bn_typing_complete.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingCompleteness.algo_wf_ty_complete_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingCompleteness.algo_infer_complete_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingCompleteness.algo_check_complete_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.TypingCompleteness.type_uniqueness.

From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require DeepNormDefinition
  DeepNormProperties.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require DeepNormalisation.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.DeepNormDefinition.dnorm_succ_zero.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.DeepNormDefinition.DeepNormInduction.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.DeepNormProperties.dnf_whnf.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.DeepNormProperties.dnf_ren.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.DeepNormProperties.dnf_det.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.DeepNormalisation.algo_conv_dnorm.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.DeepNormalisation.CompleteAlgoNormalisation.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.DeepNormalisation.dnorm_tm_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Algorithmic.DeepNormalisation.dnorm_ty_closed.

From Loquat.MLTTSigmaId_WeakJ.Checker Require DecisionBasics ConvDecision
  ConvDecisionClosed.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.DecisionBasics.dneu_conv_ty.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.DecisionBasics.dneu_red_conv_ty.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.ConvDecision._conv_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.ConvDecisionClosed.algo_conv_ty_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.ConvDecisionClosed.algo_conv_tm_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.ConvDecisionClosed.conv_ty_dec_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.ConvDecisionClosed.conv_tm_dec_closed.

From Loquat.MLTTSigmaId_WeakJ.Checker Require TypingDecision Decidability.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.TypingDecision.term_eq_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.TypingDecision.in_ctx_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.TypingDecision.check_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.TypingDecision._typing_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.Decidability.algo_infer_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.Decidability.algo_wf_ty_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.Decidability.algo_check_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.Decidability.typing_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.Decidability.well_typed_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.Decidability.wf_ty_dec.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Checker.Decidability.wf_ctx_dec.

(** * MLTTUniverses (D3), algorithms *)

From Loquat.MLTTUniverses.Algorithmic Require ConvProperties ConvWeakening
  TypingWeakening ConvSoundness TypingSoundness ConvConv ConvSymmetry
  ConvTransitivity IntermediateConv IntermediateNeu IntermediateTyping
  IntermediateInstance ConvCompleteness TypingCompleteness.

Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvProperties.algo_conv_det.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvProperties.algo_conv_tm_el.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvWeakening.algo_conv_wk.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.TypingWeakening.algo_typing_wk.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.TypingWeakening.algo_typing_det.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvSoundness.algo_conv_sound.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvSoundness.algo_conv_sound_ty.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvSoundness.algo_conv_sound_tm.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.TypingSoundness.algo_typing_sound_generic.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.TypingSoundness.algo_infer_unique.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.TypingSoundness.algo_context_sound.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.TypingSoundness.algo_typing_sound.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.TypingSoundness.inf_conv_decl.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvConv.algo_conv_conv.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvSymmetry.algo_conv_retype.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvSymmetry.algo_conv_sym.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvTransitivity.algo_conv_trans.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.IntermediateConv.IntermediateConvProperties.ConvTypeIntProperties.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.IntermediateConv.IntermediateConvProperties.ConvTermIntProperties.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.IntermediateNeu.IntermediateNeuProperties.ConvNeuIntProperties.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.IntermediateTyping.IntermediateWfTypingProperties.WfCtxIntProperties.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.IntermediateTyping.IntermediateWfTypingProperties.WfTypeIntProperties.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.IntermediateTyping.IntermediateWfTypingProperties.TypingIntProperties.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.IntermediateInstance.IntermediateTypingProperties.RedTypeIntProperties.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.IntermediateInstance.IntermediateTypingProperties.RedTermIntProperties.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.IntermediateInstance.IntermediateTypingProperties.IntermediateTypingProperties.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvCompleteness.algo_conv_ty_complete.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.ConvCompleteness.algo_conv_tm_complete.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.TypingCompleteness.algo_wf_ctx_complete.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.TypingCompleteness.algo_wf_ty_complete.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.TypingCompleteness.algo_infer_complete.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.TypingCompleteness.algo_check_complete.

From Loquat.MLTTUniverses.TypingProperties Require DeepNormProperties.
From Loquat.MLTTUniverses.Checker Require DeepNormType.

Print Assumptions Loquat.MLTTUniverses.TypingProperties.DeepNormProperties.dnf_whnf.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.DeepNormProperties.dnf_det.
Print Assumptions Loquat.MLTTUniverses.Checker.DeepNormType.dnorm_tm_type.
Print Assumptions Loquat.MLTTUniverses.Checker.DeepNormType.dnorm_ty_type.
Print Assumptions Loquat.MLTTUniverses.Checker.DeepNormType.dneu_type.
Print Assumptions Loquat.MLTTUniverses.Checker.DeepNormType.dnorm_tm_complete_type.
Print Assumptions Loquat.MLTTUniverses.Checker.DeepNormType.dnorm_ty_complete_type.

From Loquat.MLTTUniverses.Checker Require DecisionBasics ConvDecision
  ConvDecisionClosed.

Print Assumptions Loquat.MLTTUniverses.Checker.DecisionBasics.dneu_conv_ty.
Print Assumptions Loquat.MLTTUniverses.Checker.DecisionBasics.dneu_red_conv_ty.
Print Assumptions Loquat.MLTTUniverses.Checker.ConvDecision._conv_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.ConvDecisionClosed.algo_conv_ty_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.ConvDecisionClosed.algo_conv_tm_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.ConvDecisionClosed.conv_ty_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.ConvDecisionClosed.conv_tm_dec.

From Loquat.MLTTUniverses.Checker Require CheckDecision TypingDecision
  Decidability.

Print Assumptions Loquat.MLTTUniverses.Checker.CheckDecision.term_eq_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.CheckDecision.check_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.TypingDecision._typing_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.Decidability.algo_infer_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.Decidability.algo_wf_ty_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.Decidability.algo_check_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.Decidability.typing_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.Decidability.well_typed_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.Decidability.wf_ty_dec.
Print Assumptions Loquat.MLTTUniverses.Checker.Decidability.wf_ctx_dec.

(** * MLTTUnivalence (D4), algorithms *)

From Loquat.MLTTUnivalence Require Decidability.

Print Assumptions Loquat.MLTTUnivalence.Decidability.d4_wf_ctx_dec.
Print Assumptions Loquat.MLTTUnivalence.Decidability.d4_wf_ty_dec.
Print Assumptions Loquat.MLTTUnivalence.Decidability.d4_typing_dec.
Print Assumptions Loquat.MLTTUnivalence.Decidability.d4_well_typed_dec.
Print Assumptions Loquat.MLTTUnivalence.Decidability.d4_conv_ty_dec.
Print Assumptions Loquat.MLTTUnivalence.Decidability.d4_conv_tm_dec.
Print Assumptions Loquat.MLTTUnivalence.Decidability.not_ty_ua_var_nat.
Print Assumptions Loquat.MLTTUnivalence.Decidability.typing_dec_ua_var.
Print Assumptions Loquat.MLTTUnivalence.Decidability.typing_dec_ua_var_nat.

(** * MLTTTarget (D5), algorithms *)

From Loquat.MLTTTarget.Algorithmic Require ConvProperties ConvWeakening
  TypingWeakening ConvSoundness TypingSoundness ConvConv ConvSymmetry
  ConvTransitivity IntermediateConv IntermediateNeu IntermediateTyping
  IntermediateInstance ConvCompleteness TypingCompleteness.

Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvProperties.algo_conv_det.
Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvProperties.algo_conv_tm_el.
Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvWeakening.algo_conv_wk.
Print Assumptions Loquat.MLTTTarget.Algorithmic.TypingWeakening.algo_typing_wk.
Print Assumptions Loquat.MLTTTarget.Algorithmic.TypingWeakening.algo_typing_det.
Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvSoundness.algo_conv_sound.
Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvSoundness.algo_conv_sound_ty.
Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvSoundness.algo_conv_sound_tm.
Print Assumptions Loquat.MLTTTarget.Algorithmic.TypingSoundness.algo_typing_sound_generic.
Print Assumptions Loquat.MLTTTarget.Algorithmic.TypingSoundness.algo_infer_unique.
Print Assumptions Loquat.MLTTTarget.Algorithmic.TypingSoundness.algo_context_sound.
Print Assumptions Loquat.MLTTTarget.Algorithmic.TypingSoundness.algo_typing_sound.
Print Assumptions Loquat.MLTTTarget.Algorithmic.TypingSoundness.inf_conv_decl.
Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvConv.algo_conv_conv.
Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvSymmetry.algo_conv_retype.
Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvSymmetry.algo_conv_sym.
Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvTransitivity.algo_conv_trans.
Print Assumptions Loquat.MLTTTarget.Algorithmic.IntermediateConv.IntermediateConvProperties.ConvTypeIntProperties.
Print Assumptions Loquat.MLTTTarget.Algorithmic.IntermediateConv.IntermediateConvProperties.ConvTermIntProperties.
Print Assumptions Loquat.MLTTTarget.Algorithmic.IntermediateNeu.IntermediateNeuProperties.ConvNeuIntProperties.
Print Assumptions Loquat.MLTTTarget.Algorithmic.IntermediateTyping.IntermediateWfTypingProperties.WfCtxIntProperties.
Print Assumptions Loquat.MLTTTarget.Algorithmic.IntermediateTyping.IntermediateWfTypingProperties.WfTypeIntProperties.
Print Assumptions Loquat.MLTTTarget.Algorithmic.IntermediateTyping.IntermediateWfTypingProperties.TypingIntProperties.
Print Assumptions Loquat.MLTTTarget.Algorithmic.IntermediateInstance.IntermediateTypingProperties.RedTypeIntProperties.
Print Assumptions Loquat.MLTTTarget.Algorithmic.IntermediateInstance.IntermediateTypingProperties.RedTermIntProperties.
Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvCompleteness.algo_conv_ty_complete.
Print Assumptions Loquat.MLTTTarget.Algorithmic.ConvCompleteness.algo_conv_tm_complete.
Print Assumptions Loquat.MLTTTarget.Algorithmic.TypingCompleteness.algo_wf_ctx_complete.
Print Assumptions Loquat.MLTTTarget.Algorithmic.TypingCompleteness.algo_wf_ty_complete.
Print Assumptions Loquat.MLTTTarget.Algorithmic.TypingCompleteness.algo_infer_complete.
Print Assumptions Loquat.MLTTTarget.Algorithmic.TypingCompleteness.algo_check_complete.

From Loquat.MLTTTarget.TypingProperties Require DeepNormProperties.
From Loquat.MLTTTarget.Checker Require DeepNormType.

Print Assumptions Loquat.MLTTTarget.TypingProperties.DeepNormProperties.dnf_whnf.
Print Assumptions Loquat.MLTTTarget.TypingProperties.DeepNormProperties.dnf_det.
Print Assumptions Loquat.MLTTTarget.Checker.DeepNormType.dnorm_tm_type.
Print Assumptions Loquat.MLTTTarget.Checker.DeepNormType.dnorm_ty_type.
Print Assumptions Loquat.MLTTTarget.Checker.DeepNormType.dneu_type.
Print Assumptions Loquat.MLTTTarget.Checker.DeepNormType.dnorm_tm_complete_type.
Print Assumptions Loquat.MLTTTarget.Checker.DeepNormType.dnorm_ty_complete_type.

From Loquat.MLTTTarget.Checker Require DecisionBasics ConvDecision
  ConvDecisionClosed.

Print Assumptions Loquat.MLTTTarget.Checker.DecisionBasics.dneu_conv_ty.
Print Assumptions Loquat.MLTTTarget.Checker.DecisionBasics.dneu_red_conv_ty.
Print Assumptions Loquat.MLTTTarget.Checker.ConvDecision._conv_dec.
Print Assumptions Loquat.MLTTTarget.Checker.ConvDecisionClosed.algo_conv_ty_dec.
Print Assumptions Loquat.MLTTTarget.Checker.ConvDecisionClosed.algo_conv_tm_dec.
Print Assumptions Loquat.MLTTTarget.Checker.ConvDecisionClosed.conv_ty_dec.
Print Assumptions Loquat.MLTTTarget.Checker.ConvDecisionClosed.conv_tm_dec.

From Loquat.MLTTTarget.Checker Require CheckDecision TypingDecision
  Decidability.

Print Assumptions Loquat.MLTTTarget.Checker.CheckDecision.term_eq_dec.
Print Assumptions Loquat.MLTTTarget.Checker.CheckDecision.check_dec.
Print Assumptions Loquat.MLTTTarget.Checker.TypingDecision._typing_dec.
Print Assumptions Loquat.MLTTTarget.Checker.Decidability.algo_infer_dec.
Print Assumptions Loquat.MLTTTarget.Checker.Decidability.algo_wf_ty_dec.
Print Assumptions Loquat.MLTTTarget.Checker.Decidability.algo_check_dec.
Print Assumptions Loquat.MLTTTarget.Checker.Decidability.typing_dec.
Print Assumptions Loquat.MLTTTarget.Checker.Decidability.well_typed_dec.
Print Assumptions Loquat.MLTTTarget.Checker.Decidability.wf_ty_dec.
Print Assumptions Loquat.MLTTTarget.Checker.Decidability.wf_ctx_dec.

From Loquat.MLTTTarget Require DecidabilityAxioms.

Print Assumptions Loquat.MLTTTarget.DecidabilityAxioms.d5_wf_ctx_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityAxioms.d5_wf_ty_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityAxioms.d5_typing_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityAxioms.d5_well_typed_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityAxioms.d5_conv_ty_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityAxioms.d5_conv_tm_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityAxioms.not_ty_ua_var_nat.
Print Assumptions Loquat.MLTTTarget.DecidabilityAxioms.typing_dec_ua_var.
Print Assumptions Loquat.MLTTTarget.DecidabilityAxioms.typing_dec_ua_var_nat.

From Loquat.MLTTTarget Require DecidabilityFunext.

Print Assumptions Loquat.MLTTTarget.DecidabilityFunext.d5_funext_wf_ctx_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityFunext.d5_funext_wf_ty_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityFunext.d5_funext_typing_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityFunext.d5_funext_well_typed_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityFunext.d5_funext_conv_ty_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityFunext.d5_funext_conv_tm_dec.
Print Assumptions Loquat.MLTTTarget.DecidabilityFunext.not_ty_funext_var_nat.
Print Assumptions Loquat.MLTTTarget.DecidabilityFunext.typing_dec_funext_var.
Print Assumptions Loquat.MLTTTarget.DecidabilityFunext.typing_dec_funext_var_nat.

(** * Certificates of the Dec cells *)

From Loquat.Certificates Require DecDependent.

Print Assumptions Loquat.Certificates.DecDependent.D1.deciders.
Print Assumptions Loquat.Certificates.DecDependent.D2.deciders.
Print Assumptions Loquat.Certificates.DecDependent.D2W.deciders.
Print Assumptions Loquat.Certificates.DecDependent.D3.deciders.
Print Assumptions Loquat.Certificates.DecDependent.D4.deciders.
Print Assumptions Loquat.Certificates.DecDependent.D5.deciders.
Print Assumptions Loquat.Certificates.DecDependent.D5Sig.deciders.
