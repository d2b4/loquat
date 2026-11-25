(** The headline theorems of the dependent ladder, each checked for
    axioms.

    Source: Written here.

    System: audit. Layer: audit.

    License: MIT. *)

(** [scripts/check_assumptions.sh] compiles every file in [audit/] and
    fails unless every [Print Assumptions] prints "Closed under the
    global context". The systems of sections 1 to 5 of the map are in
    [Assumptions.v]; this file holds the dependent ladder except its
    algorithms, which are in [DependentDec.v], so that no file passes
    the size limit. *)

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

(** * MLTTSigmaId (D2) *)

From Loquat.MLTTSigmaId Require Syntax.All DeclarativeInduction Examples.

Print Assumptions Loquat.MLTTSigmaId.Syntax.NormalForms.whne_uniq.
Print Assumptions Loquat.MLTTSigmaId.Syntax.NormalForms.isId_uniq.
Print Assumptions Loquat.MLTTSigmaId.Syntax.UntypedReduction.ored_det.
Print Assumptions Loquat.MLTTSigmaId.Syntax.UntypedReduction.whred_det.
Print Assumptions Loquat.MLTTSigmaId.Syntax.UntypedReductionLemmas.credalg_str.
Print Assumptions Loquat.MLTTSigmaId.DeclarativeInduction.WfDeclInduction.
Print Assumptions Loquat.MLTTSigmaId.DeclarativeInduction._termGen.
Print Assumptions Loquat.MLTTSigmaId.Examples.conv_pair_eta.
Print Assumptions Loquat.MLTTSigmaId.Examples.conv_idelim_refl.
Print Assumptions Loquat.MLTTSigmaId.Examples.neu_conv_idelim.

From Loquat.MLTTSigmaId.TypingProperties Require DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance Examples.
From Loquat.MLTTSigmaId Require GenericDeterminism.

Print Assumptions Loquat.MLTTSigmaId.TypingProperties.DeclarativeProperties.typing_wk.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.DeclarativeBoundaries.boundary_tm_conv_ctx.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.DeclarativeBoundaries.redtmdecl_wk.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.WeakDeclarativeInstance.WeakDeclarativeTypingProperties.DeclarativeTypingProperties.
Print Assumptions Loquat.MLTTSigmaId.GenericDeterminism.redtmwf_det.
Print Assumptions Loquat.MLTTSigmaId.GenericDeterminism.isWfPair_isPair.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.Examples.ty_pair_wk.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.Examples.conv_pair_eta_wk.

From Loquat.MLTTSigmaId Require LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Examples.

Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Definition.Def.level_unique.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Definition.Def.NatRedTmEq.NatRedEqInduction.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Definition.Def.IdRedTmEq.IdPropEq_isId.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Definition.Def.redTyRecFwd.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Examples.lr_zero.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Examples.lr_sig_nat.

From Loquat.MLTTSigmaId.LogicalRelation Require Properties.

Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Inversion.escapeTm.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Inversion.irrLR.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Inversion.cumLR.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Inversion.irrΣ.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Inversion.irrId.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.symLR.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.symLRΣ.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.symLRId.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.transLR.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.transLRΣ.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.transLRId.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.perLRTm.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.wkLR.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.wkLRΣ.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.reflectLR.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.reflect_Sig.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.reflect_Id.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.instKripkeSubstTm.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.redSubstTmEq.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Transitivity.redTmFwd'.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Inversion.normRedΣ.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Inversion.normRedId.

From Loquat.MLTTSigmaId.LogicalRelation.Introductions Require Sigma Id.
From Loquat.MLTTSigmaId.Validity Require Escape.

Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Introductions.Sigma.natElimRedEq.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Introductions.Sigma.emptyElimRedEq.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Introductions.Sigma.appcongTerm.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Introductions.Sigma.sndRed.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Introductions.Sigma.sigEtaRed.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Introductions.Sigma.pairCongRed.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Introductions.Id.reflCongRed.
Print Assumptions Loquat.MLTTSigmaId.LogicalRelation.Introductions.Id.idElimCongRed.
Print Assumptions Loquat.MLTTSigmaId.Validity.Escape.transValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Escape.transValidTm.
Print Assumptions Loquat.MLTTSigmaId.Validity.Escape.escapeValidTm.
Print Assumptions Loquat.MLTTSigmaId.Validity.Escape.wkValidTm.
Print Assumptions Loquat.MLTTSigmaId.Validity.Escape.substSTm.

From Loquat.MLTTSigmaId.Validity.Introductions Require Sigma IdElim.

Print Assumptions Loquat.MLTTSigmaId.Validity.Escape.varnValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.PiValidU.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.appValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.lamValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.betaValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.etaValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.natElimValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.natElimSuccValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.emptyElimValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.SigValidU.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.fstValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.sndValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.pairCongValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.Sigma.sigEtaValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.IdElim.IdValidU.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.IdElim.reflValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.IdElim.IdElimValid.
Print Assumptions Loquat.MLTTSigmaId.Validity.Introductions.IdElim.IdElimReflValid.

From Loquat.MLTTSigmaId.Fundamental Require Fundamental.
From Loquat.MLTTSigmaId.TypingProperties Require Substitution.

Print Assumptions Loquat.MLTTSigmaId.Fundamental.Fundamental.Fundamental.
Print Assumptions Loquat.MLTTSigmaId.Fundamental.Fundamental.Fundamental_subst_conv.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.Substitution._typing_subst.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.Substitution.TypingSubstLogRel.

From Loquat.MLTTSigmaId.TypingProperties Require Boundary ConvCtx TypeConstructors
  SubjectReduction.

Print Assumptions Loquat.MLTTSigmaId.TypingProperties.Boundary.boundary.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.ConvCtx.stability.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.ConvCtx.idElimMotiveCtxConv.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.TypeConstructors._ty_conv_inj.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.SubjectReduction.subject_reduction_closed.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.SubjectReduction.subject_reduction_type_closed.

From Loquat.MLTTSigmaId.TypingProperties Require NormalisationDefinition Normalisation.

Print Assumptions Loquat.MLTTSigmaId.TypingProperties.NormalisationDefinition.normalising_zero.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.Normalisation._tm_norm.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.Normalisation._ty_norm.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.Normalisation.NormalisationLogRel.

From Loquat.MLTTSigmaId.TypingProperties Require Consistency Canonicity.

Print Assumptions Loquat.MLTTSigmaId.TypingProperties.Consistency.no_neutral_empty_ctx_closed.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.Consistency.consistency_closed.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.Canonicity.nat_canonicity.

From Loquat.MLTTSigmaId.TypingProperties Require DeepNormDefinition
  DeepNormProperties.
From Loquat.MLTTSigmaId.Algorithmic Require DeepNormalisation.

Print Assumptions Loquat.MLTTSigmaId.TypingProperties.DeepNormDefinition.dnorm_succ_zero.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.DeepNormDefinition.DeepNormInduction.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.DeepNormProperties.dnf_whnf.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.DeepNormProperties.dnf_ren.
Print Assumptions Loquat.MLTTSigmaId.TypingProperties.DeepNormProperties.dnf_det.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.DeepNormalisation.algo_conv_dnorm.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.DeepNormalisation.CompleteAlgoNormalisation.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.DeepNormalisation.dnorm_tm_closed.
Print Assumptions Loquat.MLTTSigmaId.Algorithmic.DeepNormalisation.dnorm_ty_closed.

(** * MLTTUniverses (D3) *)

From Loquat.MLTTUniverses Require Syntax.All DeclarativeInduction
  ExamplesUniverses.

Print Assumptions Loquat.MLTTUniverses.Syntax.NormalForms.whne_uniq.
Print Assumptions Loquat.MLTTUniverses.Syntax.NormalFormsRen.whne_ren.
Print Assumptions Loquat.MLTTUniverses.Syntax.UntypedReduction.ored_det.
Print Assumptions Loquat.MLTTUniverses.Syntax.UntypedReduction.whred_det.
Print Assumptions Loquat.MLTTUniverses.Syntax.UntypedReductionLemmas.credalg_str.
Print Assumptions Loquat.MLTTUniverses.DeclarativeInduction.WfDeclInduction.
Print Assumptions Loquat.MLTTUniverses.DeclarativeInduction._termGen.
Print Assumptions Loquat.MLTTUniverses.DeclarativeInduction.neutral_ty_inv.
Print Assumptions Loquat.MLTTUniverses.ExamplesUniverses.ty_poly_id.
Print Assumptions Loquat.MLTTUniverses.ExamplesUniverses.conv_el_lift.
Print Assumptions Loquat.MLTTUniverses.ExamplesUniverses.neu_conv_lift.

From Loquat.MLTTUniverses.TypingProperties Require DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance Examples.
From Loquat.MLTTUniverses Require GenericDeterminism.

Print Assumptions Loquat.MLTTUniverses.TypingProperties.DeclarativeProperties.typing_wk.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.DeclarativeBoundaries.boundary_tm_conv_ctx.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.DeclarativeBoundaries.redtmdecl_wk.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.DeclarativeBoundaries.redtydecl_el.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.WeakDeclarativeInstance.WeakDeclarativeTypingProperties.DeclarativeTypingProperties.
Print Assumptions Loquat.MLTTUniverses.GenericDeterminism.redtmwf_det.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Examples.ty_code_wk.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Examples.conv_el_lift_wk.

From Loquat.MLTTUniverses.TypingProperties Require Substitution.

Print Assumptions Loquat.MLTTUniverses.TypingProperties.Substitution.well_subst_lift.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Substitution.well_subst_single.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Substitution.typing_subst.

From Loquat.MLTTUniverses.LogicalRelation Require Examples Escape Cumulativity
  Irrelevance Symmetry Transitivity Weakening Reduction Neutral Inversion.
From Loquat.MLTTUniverses.LogicalRelation Require Conversion.
From Loquat.MLTTUniverses.LogicalRelation.Introductions Require Pi Lambda Universe
  Nat Empty Sigma SigmaPair Id Codes.

Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Definition.Def.LogRelBelow_lt.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Examples.red_U0.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Examples.red_code_U0.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Examples.red_arr_nat.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Escape.escape.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Escape.escapeTm.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Escape.escape_RedTyEq.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Escape.escape_RedTmEq.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Cumulativity.LogRel_cumu.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Cumulativity.RedTyEq_cumu.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Cumulativity.RedTmEq_cumu.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Irrelevance.LogRel_irrel.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Irrelevance.LogRel_irrel_tm.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Irrelevance.RedTmEq_level.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Symmetry.LogRel_sym.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Symmetry.RedTyEq_sym.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Symmetry.LogRel_tm_sym.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Symmetry.RedTmEq_sym.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Symmetry.LogRel_irrel_right.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Transitivity.LogRel_trans.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Transitivity.RedTyEq_trans.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Transitivity.LogRel_tm_trans.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Transitivity.LogRel_PER.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Transitivity.RedTmEq_trans.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Weakening.LogRel_wk.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Weakening.RedTyEq_wk.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Weakening.RedTmEq_wk.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Reduction.LogRel_redSubst.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Reduction.RedTyEq_redSubst.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Reduction.LogRel_redSubstTm.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Reduction.LogRel_redSubstTmEq.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Reduction.RedTmEq_redSubst.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Neutral.LogRel_reflect.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Neutral.RedTmEq_neu.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Neutral.RedTyEq_neu.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Neutral.RedTmEq_var0.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Inversion.LogRel_prod_inv.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Inversion.LogRel_sig_inv.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Pi.RedTyEq_prod.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Pi.RedTyEq_prod_dom.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Pi.RedTyEq_cod_subst.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Pi.RedTmEq_app.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Pi.RedTyEq_arr.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Lambda.RedTmEq_lam.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Lambda.RedTmEq_funext.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Lambda.RedTmEq_eta.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Inversion.LogRel_U_inv.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Inversion.LogRel_nat_inv.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Inversion.LogRel_empty_inv.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Inversion.LogRel_Id_inv.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Conversion.RedTmEq_conv.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Universe.RedTyEq_U.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Universe.RedTmEq_U_El.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Universe.RedTmEq_U_intro.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Nat.RedTyEq_nat.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Nat.RedTmEq_zero.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Nat.RedTmEq_succ.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Nat.RedTmEq_cNat.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Nat.RedTmEq_natElim.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Empty.RedTyEq_empty.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Empty.RedTmEq_cEmpty.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Empty.RedTmEq_emptyElim.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Sigma.RedTyEq_sig.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Sigma.RedTyEq_sig_dom.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Sigma.RedTyEq_sig_cod.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Sigma.RedTmEq_fst.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Sigma.RedTmEq_snd.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.SigmaPair.RedTmEq_pair.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Id.RedTyEq_Id.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Id.RedTmEq_cId.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Id.RedTmEq_refl_gen.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Id.RedTmEq_refl.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Id.RedTmEq_IdElim.

Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.SigmaPair.RedTmEq_sig_ext.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.SigmaPair.RedTmEq_pair_eta.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Codes.RedTmEq_cU.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Codes.RedTmEq_cProd.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Codes.RedTmEq_cSig.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Universe.RedTmEq_U_El_lifts.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Universe.RedTmEq_U_intro_red.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Universe.RedTmEq_cLift.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Introductions.Universe.RedTyEq_El_lift.

From Loquat.MLTTUniverses.Validity Require Validity Properties Escape.

Print Assumptions Loquat.MLTTUniverses.Validity.Validity.valid_empty.
Print Assumptions Loquat.MLTTUniverses.Validity.Properties.VCtx_irrel.
Print Assumptions Loquat.MLTTUniverses.Validity.Properties.VCtx_sym.
Print Assumptions Loquat.MLTTUniverses.Validity.Properties.VCtx_trans.
Print Assumptions Loquat.MLTTUniverses.Validity.Properties.VCtx_ext.
Print Assumptions Loquat.MLTTUniverses.Validity.Properties.VCtx_wk.
Print Assumptions Loquat.MLTTUniverses.Validity.Escape.VCtx_id.
Print Assumptions Loquat.MLTTUniverses.Validity.Escape.VTyEq_RedTyEq.
Print Assumptions Loquat.MLTTUniverses.Validity.Escape.VTmEq_RedTmEq.
Print Assumptions Loquat.MLTTUniverses.Validity.Escape.VTyEq_escape.
Print Assumptions Loquat.MLTTUniverses.Validity.Escape.VTmEq_escape.

From Loquat.MLTTUniverses.Validity Require Structural.
From Loquat.MLTTUniverses.Validity.Introductions Require Universe.

Print Assumptions Loquat.MLTTUniverses.Validity.Structural.VTyEq_sym.
Print Assumptions Loquat.MLTTUniverses.Validity.Structural.VTyEq_trans.
Print Assumptions Loquat.MLTTUniverses.Validity.Structural.VTmEq_sym.
Print Assumptions Loquat.MLTTUniverses.Validity.Structural.VTmEq_trans.
Print Assumptions Loquat.MLTTUniverses.Validity.Structural.VTyEq_cumu.
Print Assumptions Loquat.MLTTUniverses.Validity.Structural.VTmEq_cumu.
Print Assumptions Loquat.MLTTUniverses.Validity.Structural.VTmEq_conv.
Print Assumptions Loquat.MLTTUniverses.Validity.Structural.VTmEq_ty.
Print Assumptions Loquat.MLTTUniverses.Validity.Structural.VCtx_snoc.
Print Assumptions Loquat.MLTTUniverses.Validity.Structural.VTmEq_var.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Universe.VTyEq_U.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Universe.VTyEq_El.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Universe.VTmEq_cLift.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Universe.VTyEq_El_lift.

From Loquat.MLTTUniverses.Validity Require Substitution.
From Loquat.MLTTUniverses.Validity.Introductions Require Nat Empty Pi.

Print Assumptions Loquat.MLTTUniverses.Validity.Substitution.VCtx_scons.
Print Assumptions Loquat.MLTTUniverses.Validity.Substitution.VCtx_up.
Print Assumptions Loquat.MLTTUniverses.Validity.Substitution.VTyEq_subst1.
Print Assumptions Loquat.MLTTUniverses.Validity.Substitution.VTmEq_subst1.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Nat.VTyEq_nat.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Nat.VTmEq_zero.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Nat.VTmEq_succ.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Nat.VTmEq_cNat.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Nat.VTyEq_elimSuccHypTy.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Nat.VTmEq_natElim.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Empty.VTyEq_empty.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Empty.VTmEq_cEmpty.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Empty.VTmEq_emptyElim.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Pi.VTyEq_prod.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Pi.VTyEq_arr.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Pi.VTmEq_app.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Pi.VTmEq_cProd.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Pi.VTmEq_lam.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Pi.VTmEq_beta.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Pi.VTmEq_eta.

From Loquat.MLTTUniverses.Validity.Introductions Require Sigma.

Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Sigma.VTyEq_sig.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Sigma.VTmEq_fst.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Sigma.VTmEq_snd.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Sigma.VTmEq_cSig.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Sigma.VTmEq_pair.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Sigma.VTmEq_fst_beta.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Sigma.VTmEq_snd_beta.

From Loquat.MLTTUniverses.Validity.Introductions Require Id.

Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Id.VTyEq_Id.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Id.VTmEq_refl.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Id.VTmEq_cId.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Id.VTyEq_idElimMotive_subst.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Id.VTmEq_IdElim.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Id.VTmEq_IdElim_refl.
Print Assumptions Loquat.MLTTUniverses.Validity.Structural.VCtx_conv_snoc.

From Loquat.MLTTUniverses.Validity Require Expansion.
From Loquat.MLTTUniverses.Validity.Introductions Require Decoding LiftCodes.

Print Assumptions Loquat.MLTTUniverses.Validity.Expansion.VTyEq_red_l.
Print Assumptions Loquat.MLTTUniverses.Validity.Expansion.VTmEq_red_l.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Decoding.VTmEq_cU.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Decoding.VTyEq_El_cU.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Decoding.VTyEq_El_cNat.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Decoding.VTyEq_El_cEmpty.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Decoding.VTyEq_El_cProd.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Decoding.VTyEq_El_cSig.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Decoding.VTyEq_El_cId.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.LiftCodes.VTmEq_cLift_cU.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.LiftCodes.VTmEq_cLift_cNat.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.LiftCodes.VTmEq_cLift_cEmpty.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.LiftCodes.VTmEq_cLift_cProd.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.LiftCodes.VTmEq_cLift_cSig.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.LiftCodes.VTmEq_cLift_cId.

Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Nat.VTmEq_natElim_zero.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Nat.VTmEq_natElim_succ.
Print Assumptions Loquat.MLTTUniverses.Validity.Introductions.Sigma.VTmEq_pair_eta.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Substitution.typing_subst1.

From Loquat.MLTTUniverses.Fundamental Require Fundamental.

Print Assumptions Loquat.MLTTUniverses.Fundamental.Fundamental.Fundamental.

From Loquat.MLTTUniverses.TypingProperties Require SubstitutionConv.

Print Assumptions Loquat.MLTTUniverses.TypingProperties.SubstitutionConv.typing_subst_conv.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.SubstitutionConv.typing_subst1_conv.

From Loquat.MLTTUniverses.TypingProperties Require TypeConstructors.

Print Assumptions Loquat.MLTTUniverses.TypingProperties.TypeConstructors.RedTyEq_hd_view.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.TypeConstructors.ty_conv_inj.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.TypeConstructors.univ_ty_inj.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.TypeConstructors.prod_ty_inj.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.TypeConstructors.sig_ty_inj.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.TypeConstructors.id_ty_inj.

From Loquat.MLTTUniverses.TypingProperties Require Boundary SubjectReduction.

Print Assumptions Loquat.MLTTUniverses.TypingProperties.Boundary.boundary_ty_conv.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Boundary.boundary_tm_conv.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Boundary.boundary_tm.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.SubjectReduction.subject_reduction.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.SubjectReduction.subject_reduction_type.

From Loquat.MLTTUniverses.LogicalRelation Require Normalising.
From Loquat.MLTTUniverses.TypingProperties Require NormalisationDefinition
  Normalisation NormalisationType.

Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Normalising.LR_norm.
Print Assumptions Loquat.MLTTUniverses.LogicalRelation.Normalising.LR_norm_tm.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.NormalisationDefinition.normalising_zero.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Normalisation.ty_conv_norm.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Normalisation.tm_conv_norm.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Normalisation.ty_norm.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Normalisation.tm_norm.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.NormalisationType.ored_dec.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.NormalisationType.normalising_type.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.NormalisationType.ty_norm_type.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.NormalisationType.tm_norm_type.

From Loquat.MLTTUniverses.TypingProperties Require DeepNormDefinition.
From Loquat.MLTTUniverses.Algorithmic Require DeepNormalisation.

Print Assumptions Loquat.MLTTUniverses.TypingProperties.DeepNormDefinition.dnorm_succ_zero.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.DeepNormDefinition.dnorm_code_arrow.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.DeepNormDefinition.DeepNormInduction.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.DeepNormalisation.algo_conv_dnorm.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.DeepNormalisation.dnorm_tm_complete.
Print Assumptions Loquat.MLTTUniverses.Algorithmic.DeepNormalisation.dnorm_ty_complete.

From Loquat.MLTTUniverses.TypingProperties Require Consistency Canonicity.

Print Assumptions Loquat.MLTTUniverses.TypingProperties.Consistency.no_neutral_empty_ctx.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Consistency.consistency.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Canonicity.nat_red_canonicity.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Canonicity.nat_canonicity.

From Loquat.MLTTUniverses.TypingProperties Require Stability ConvCtx.

Print Assumptions Loquat.MLTTUniverses.TypingProperties.Stability._stability.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Stability._stability1.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.Stability.elimSuccHypTy_conv.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.ConvCtx.stability.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.ConvCtx.stability1.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.ConvCtx.conv_ctx_trans.
Print Assumptions Loquat.MLTTUniverses.TypingProperties.ConvCtx.idElimMotiveCtxConv.

From Loquat.MLTTUniverses.TypingProperties Require TypeUniqueness.

Print Assumptions Loquat.MLTTUniverses.TypingProperties.TypeUniqueness.type_uniq.

(** * MLTTUnivalence (D4) *)

From Loquat.MLTTUnivalence Require Axioms AxiomsTyping Weakening Examples.

Print Assumptions Loquat.MLTTUnivalence.Axioms.UA_ren.
Print Assumptions Loquat.MLTTUnivalence.Axioms.Equiv_subst.
Print Assumptions Loquat.MLTTUnivalence.AxiomsTyping.wft_UA.
Print Assumptions Loquat.MLTTUnivalence.AxiomsTyping.wft_Resize.
Print Assumptions Loquat.MLTTUnivalence.AxiomsTyping.wfc_axioms.
Print Assumptions Loquat.MLTTUnivalence.Examples.ty_ua_center.
Print Assumptions Loquat.MLTTUnivalence.Weakening.ty_ua_axiom.
Print Assumptions Loquat.MLTTUnivalence.Weakening.ty_resize_axiom.
Print Assumptions Loquat.MLTTUnivalence.Examples.ty_ua_center_wk.

From Loquat.MLTTUnivalence Require Metatheory.

Print Assumptions Loquat.MLTTUnivalence.Metatheory.ty_ua_center_subst.
Print Assumptions Loquat.MLTTUnivalence.Metatheory.red_ua_redex.
Print Assumptions Loquat.MLTTUnivalence.Metatheory.norm_ua_center.
Print Assumptions Loquat.MLTTUnivalence.Metatheory.whne_ua_center.

(** * MLTTTarget (D5) *)

From Loquat.MLTTTarget Require Syntax.All DeclarativeInduction
  ExamplesUniverses ExamplesUnitBoolSum.

Print Assumptions Loquat.MLTTTarget.Syntax.NormalForms.whne_uniq.
Print Assumptions Loquat.MLTTTarget.Syntax.NormalFormsRen.whne_ren.
Print Assumptions Loquat.MLTTTarget.Syntax.UntypedReduction.ored_det.
Print Assumptions Loquat.MLTTTarget.Syntax.UntypedReduction.whred_det.
Print Assumptions Loquat.MLTTTarget.Syntax.UntypedReductionLemmas.credalg_str.
Print Assumptions Loquat.MLTTTarget.DeclarativeInduction.WfDeclInduction.
Print Assumptions Loquat.MLTTTarget.DeclarativeInduction._termGen.
Print Assumptions Loquat.MLTTTarget.DeclarativeInduction.neutral_ty_inv.
Print Assumptions Loquat.MLTTTarget.ExamplesUniverses.ty_poly_id.
Print Assumptions Loquat.MLTTTarget.ExamplesUnitBoolSum.ty_sum_elim.
Print Assumptions Loquat.MLTTTarget.ExamplesUnitBoolSum.wf_large_elim.
Print Assumptions Loquat.MLTTTarget.ExamplesUnitBoolSum.conv_unit_eta.
Print Assumptions Loquat.MLTTTarget.ExamplesUnitBoolSum.conv_sumelim_inr.
Print Assumptions Loquat.MLTTTarget.ExamplesUnitBoolSum.neu_conv_boolelim.

From Loquat.MLTTTarget.TypingProperties Require DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance Examples.
From Loquat.MLTTTarget Require GenericDeterminism.

Print Assumptions Loquat.MLTTTarget.TypingProperties.DeclarativeProperties.typing_wk.
Print Assumptions Loquat.MLTTTarget.TypingProperties.DeclarativeBoundaries.boundary_tm_conv_ctx.
Print Assumptions Loquat.MLTTTarget.TypingProperties.DeclarativeBoundaries.redtmdecl_wk.
Print Assumptions Loquat.MLTTTarget.TypingProperties.WeakDeclarativeInstance.WeakDeclarativeTypingProperties.DeclarativeTypingProperties.
Print Assumptions Loquat.MLTTTarget.GenericDeterminism.redtmwf_det.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Examples.ty_sum_elim_wk.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Examples.conv_unit_eta_wk.

From Loquat.MLTTTarget.TypingProperties Require Substitution.

Print Assumptions Loquat.MLTTTarget.TypingProperties.Substitution.typing_subst.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Substitution.typing_subst1.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Examples.ty_sum_elim_subst.

From Loquat.MLTTTarget Require Axioms AxiomsTyping AxiomsWeakening
  ExamplesAxioms.

Print Assumptions Loquat.MLTTTarget.Axioms.UA_ren.
Print Assumptions Loquat.MLTTTarget.Axioms.Equiv_subst.
Print Assumptions Loquat.MLTTTarget.AxiomsTyping.wft_UA.
Print Assumptions Loquat.MLTTTarget.AxiomsTyping.wft_Resize.
Print Assumptions Loquat.MLTTTarget.AxiomsTyping.wfc_axioms.
Print Assumptions Loquat.MLTTTarget.AxiomsWeakening.ty_ua_axiom.
Print Assumptions Loquat.MLTTTarget.AxiomsWeakening.ty_resize_axiom.
Print Assumptions Loquat.MLTTTarget.ExamplesAxioms.ty_ua_center.
Print Assumptions Loquat.MLTTTarget.ExamplesAxioms.ty_ua_center_sum.
Print Assumptions Loquat.MLTTTarget.ExamplesAxioms.ty_ua_center_wk.

From Loquat.MLTTTarget Require Funext ExamplesFunext.

Print Assumptions Loquat.MLTTTarget.Funext.Funext_ren.
Print Assumptions Loquat.MLTTTarget.Funext.wft_Funext.
Print Assumptions Loquat.MLTTTarget.Funext.wfc_funext_axioms.
Print Assumptions Loquat.MLTTTarget.Funext.ty_funext_axiom.
Print Assumptions Loquat.MLTTTarget.ExamplesFunext.ty_funext_axiom_nat.
Print Assumptions Loquat.MLTTTarget.ExamplesFunext.ty_funext_unit_family.

From Loquat.MLTTTarget Require ExcludedMiddle ExcludedMiddleResize
  ExcludedMiddleCons.

Print Assumptions Loquat.MLTTTarget.ExcludedMiddle.wfc_lem_axioms.
Print Assumptions Loquat.MLTTTarget.ExcludedMiddle.ty_lem_ua_axiom.
Print Assumptions Loquat.MLTTTarget.ExcludedMiddle.ty_lem_axiom.
Print Assumptions Loquat.MLTTTarget.ExcludedMiddleResize.ty_lem_resize.
Print Assumptions Loquat.MLTTTarget.ExcludedMiddleResize.ty_lem_resize_axiom.
Print Assumptions Loquat.MLTTTarget.ExcludedMiddleCons.well_resize_subst.
Print Assumptions Loquat.MLTTTarget.ExcludedMiddleCons.no_empty_axioms_of_lem_axioms.

(** * D5-Sig, a global signature over D5 *)

From Loquat.MLTTTarget.Signature Require Properties Stability Reduction
  SubjectReduction Normalisation Decidability Examples.

Print Assumptions Loquat.MLTTTarget.Signature.Properties.wf_sig_ctx.
Print Assumptions Loquat.MLTTTarget.Signature.Properties.sig_axiom_typed.
Print Assumptions Loquat.MLTTTarget.Signature.Properties.sig_opaque_typed.
Print Assumptions Loquat.MLTTTarget.Signature.Properties.sig_def_typed.
Print Assumptions Loquat.MLTTTarget.Signature.Properties.sig_delta.
Print Assumptions Loquat.MLTTTarget.Signature.Examples.wf_sig_nat.
Print Assumptions Loquat.MLTTTarget.Signature.Examples.conv_sig_delta.
Print Assumptions Loquat.MLTTTarget.Signature.Examples.not_conv_sig_opaque.
Print Assumptions Loquat.MLTTTarget.Signature.Stability.sig_wk.
Print Assumptions Loquat.MLTTTarget.Signature.Stability.sig_const_typed.
Print Assumptions Loquat.MLTTTarget.Signature.Stability.sig_inst.
Print Assumptions Loquat.MLTTTarget.Signature.Stability.sig_axiom_def.
Print Assumptions Loquat.MLTTTarget.Signature.Examples.ty_sig_axiom_n.
Print Assumptions Loquat.MLTTTarget.Signature.Reduction.sig_red_elab.
Print Assumptions Loquat.MLTTTarget.Signature.Reduction.sig_red_star_elab.
Print Assumptions Loquat.MLTTTarget.Signature.SubjectReduction.sig_subject_reduction.
Print Assumptions Loquat.MLTTTarget.Signature.SubjectReduction.sig_subject_reduction_raw.
Print Assumptions Loquat.MLTTTarget.Signature.SubjectReduction.sig_subject_reduction_type.
Print Assumptions Loquat.MLTTTarget.Signature.SubjectReduction.sig_subject_reduction_raw_ty.
Print Assumptions Loquat.MLTTTarget.Signature.Examples.red_sig_delta.
Print Assumptions Loquat.MLTTTarget.Signature.Examples.no_red_sig_opaque.
Print Assumptions Loquat.MLTTTarget.Signature.Normalisation.sig_unfold_head.
Print Assumptions Loquat.MLTTTarget.Signature.Normalisation.sig_red_rigid.
Print Assumptions Loquat.MLTTTarget.Signature.Normalisation.sig_norm_elab.
Print Assumptions Loquat.MLTTTarget.Signature.Normalisation.sig_tm_norm.
Print Assumptions Loquat.MLTTTarget.Signature.Normalisation.sig_ty_norm.
Print Assumptions Loquat.MLTTTarget.Signature.Examples.not_whnf_sig_def.
Print Assumptions Loquat.MLTTTarget.Signature.Examples.norm_sig_def_succ.
Print Assumptions Loquat.MLTTTarget.Signature.Decidability.sig_wf_dec.
Print Assumptions Loquat.MLTTTarget.Signature.Decidability.sig_wf_ty_dec.
Print Assumptions Loquat.MLTTTarget.Signature.Decidability.sig_typing_dec.
Print Assumptions Loquat.MLTTTarget.Signature.Decidability.sig_conv_ty_dec.
Print Assumptions Loquat.MLTTTarget.Signature.Decidability.sig_conv_tm_dec.
Print Assumptions Loquat.MLTTTarget.Signature.Examples.dec_conv_sig_delta.
Print Assumptions Loquat.MLTTTarget.Signature.Examples.dec_not_conv_sig_opaque.

From Loquat.MLTTTarget.LogicalRelation Require Examples Escape Cumulativity
  Irrelevance Symmetry Transitivity Weakening Conversion Reduction Neutral.

Print Assumptions Loquat.MLTTTarget.LogicalRelation.Definition.Def.LogRelBelow_lt.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Examples.red_U0.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Examples.red_arr_nat.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Examples.red_sum_bool_unit.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Examples.red_inl_true.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Escape.escape.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Escape.escapeTm.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Escape.escape_RedTyEq.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Escape.escape_RedTmEq.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Cumulativity.LogRel_cumu.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Cumulativity.RedTyEq_cumu.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Cumulativity.RedTmEq_cumu.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Irrelevance.LogRel_irrel.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Irrelevance.LogRel_irrel_tm.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Irrelevance.RedTmEq_level.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Symmetry.LogRel_sym.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Symmetry.RedTyEq_sym.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Symmetry.LogRel_tm_sym.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Symmetry.RedTmEq_sym.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Symmetry.LogRel_irrel_right.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Transitivity.LogRel_trans.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Transitivity.RedTyEq_trans.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Transitivity.LogRel_tm_trans.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Transitivity.LogRel_PER.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Transitivity.RedTmEq_trans.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Weakening.LogRel_wk.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Weakening.RedTyEq_wk.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Weakening.RedTmEq_wk.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Conversion.RedTmEq_conv.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Reduction.LogRel_redSubst.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Reduction.RedTyEq_redSubst.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Reduction.LogRel_redSubstTm.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Reduction.LogRel_redSubstTmEq.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Reduction.RedTmEq_redSubst.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Neutral.LogRel_reflect.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Neutral.RedTmEq_neu.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Neutral.RedTyEq_neu.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Neutral.RedTmEq_var0.

From Loquat.MLTTTarget.LogicalRelation Require Inversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Pi Lambda Universe
  Nat Empty Sigma SigmaPair Id Codes.

Print Assumptions Loquat.MLTTTarget.LogicalRelation.Inversion.LogRel_prod_inv.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Inversion.LogRel_sig_inv.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Pi.RedTyEq_prod.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Pi.RedTyEq_prod_dom.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Pi.RedTyEq_cod_subst.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Pi.RedTmEq_app.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Pi.RedTyEq_arr.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Lambda.RedTmEq_lam.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Lambda.RedTmEq_funext.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Lambda.RedTmEq_eta.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Inversion.LogRel_U_inv.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Inversion.LogRel_nat_inv.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Inversion.LogRel_empty_inv.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Inversion.LogRel_Id_inv.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Universe.RedTyEq_U.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Universe.RedTmEq_U_El.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Universe.RedTmEq_U_intro.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Nat.RedTyEq_nat.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Nat.RedTmEq_zero.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Nat.RedTmEq_succ.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Nat.RedTmEq_cNat.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Nat.RedTmEq_natElim.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Empty.RedTyEq_empty.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Empty.RedTmEq_cEmpty.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Empty.RedTmEq_emptyElim.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Sigma.RedTyEq_sig.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Sigma.RedTyEq_sig_dom.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Sigma.RedTyEq_sig_cod.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Sigma.RedTmEq_fst.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Sigma.RedTmEq_snd.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.SigmaPair.RedTmEq_pair.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Id.RedTyEq_Id.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Id.RedTmEq_cId.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Id.RedTmEq_refl_gen.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Id.RedTmEq_refl.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Id.RedTmEq_IdElim.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.SigmaPair.RedTmEq_sig_ext.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.SigmaPair.RedTmEq_pair_eta.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Codes.RedTmEq_cU.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Codes.RedTmEq_cProd.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Codes.RedTmEq_cSig.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Universe.RedTmEq_U_El_lifts.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Universe.RedTmEq_U_intro_red.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Universe.RedTmEq_cLift.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Universe.RedTyEq_El_lift.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Inversion.LogRel_unit_inv.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Inversion.LogRel_bool_inv.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Inversion.LogRel_sum_inv.

From Loquat.MLTTTarget.LogicalRelation.Introductions Require Unit Bool Sum.

Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Unit.RedTyEq_unit.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Unit.RedTmEq_tt.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Unit.RedTmEq_unit_eta.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Unit.RedTmEq_cUnit.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Bool.RedTyEq_bool.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Bool.RedTmEq_true.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Bool.RedTmEq_false.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Bool.RedTmEq_cBool.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Bool.RedTmEq_boolElim.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Sum.RedTyEq_sum.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Sum.RedTmEq_cSum.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Sum.RedTmEq_inl_gen.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Sum.RedTmEq_inr_gen.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Sum.RedTmEq_inl.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.Sum.RedTmEq_inr.

From Loquat.MLTTTarget.LogicalRelation.Introductions Require SumElim.

Print Assumptions Loquat.MLTTTarget.LogicalRelation.Introductions.SumElim.RedTmEq_sumElim.

From Loquat.MLTTTarget.Validity Require Validity Properties Escape Structural
  Substitution Expansion.
From Loquat.MLTTTarget.Validity.Introductions Require Universe.

Print Assumptions Loquat.MLTTTarget.Validity.Validity.valid_empty.
Print Assumptions Loquat.MLTTTarget.Validity.Properties.VCtx_irrel.
Print Assumptions Loquat.MLTTTarget.Validity.Properties.VCtx_sym.
Print Assumptions Loquat.MLTTTarget.Validity.Properties.VCtx_trans.
Print Assumptions Loquat.MLTTTarget.Validity.Properties.VCtx_ext.
Print Assumptions Loquat.MLTTTarget.Validity.Properties.VCtx_wk.
Print Assumptions Loquat.MLTTTarget.Validity.Escape.VCtx_id.
Print Assumptions Loquat.MLTTTarget.Validity.Escape.VTyEq_RedTyEq.
Print Assumptions Loquat.MLTTTarget.Validity.Escape.VTmEq_RedTmEq.
Print Assumptions Loquat.MLTTTarget.Validity.Escape.VTyEq_escape.
Print Assumptions Loquat.MLTTTarget.Validity.Escape.VTmEq_escape.
Print Assumptions Loquat.MLTTTarget.Validity.Structural.VTyEq_sym.
Print Assumptions Loquat.MLTTTarget.Validity.Structural.VTyEq_trans.
Print Assumptions Loquat.MLTTTarget.Validity.Structural.VTmEq_sym.
Print Assumptions Loquat.MLTTTarget.Validity.Structural.VTmEq_trans.
Print Assumptions Loquat.MLTTTarget.Validity.Structural.VTyEq_cumu.
Print Assumptions Loquat.MLTTTarget.Validity.Structural.VTmEq_cumu.
Print Assumptions Loquat.MLTTTarget.Validity.Structural.VTmEq_conv.
Print Assumptions Loquat.MLTTTarget.Validity.Structural.VTmEq_ty.
Print Assumptions Loquat.MLTTTarget.Validity.Structural.VCtx_snoc.
Print Assumptions Loquat.MLTTTarget.Validity.Structural.VTmEq_var.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Universe.VTyEq_U.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Universe.VTyEq_El.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Universe.VTmEq_cLift.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Universe.VTyEq_El_lift.

From Loquat.MLTTTarget.Validity.Introductions Require Empty Nat Pi
  Sigma Id Unit Bool Sum SumElim Decoding LiftCodes
  CodesUnitBoolSum.

Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Nat.VTyEq_nat.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Nat.VTmEq_zero.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Nat.VTmEq_succ.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Nat.VTmEq_cNat.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Nat.VTyEq_elimSuccHypTy.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Nat.VTmEq_natElim.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Empty.VTyEq_empty.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Empty.VTmEq_cEmpty.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Empty.VTmEq_emptyElim.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Pi.VTyEq_prod.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Pi.VTyEq_arr.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Pi.VTmEq_app.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Pi.VTmEq_cProd.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Pi.VTmEq_lam.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Pi.VTmEq_beta.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Pi.VTmEq_eta.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sigma.VTyEq_sig.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sigma.VTmEq_fst.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sigma.VTmEq_snd.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sigma.VTmEq_cSig.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sigma.VTmEq_pair.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sigma.VTmEq_fst_beta.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sigma.VTmEq_snd_beta.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Id.VTyEq_Id.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Id.VTmEq_refl.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Id.VTmEq_cId.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Id.VTyEq_idElimMotive_subst.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Id.VTmEq_IdElim.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Id.VTmEq_IdElim_refl.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Nat.VTmEq_natElim_zero.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Nat.VTmEq_natElim_succ.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Unit.VTyEq_unit.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Unit.VTmEq_tt.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Unit.VTmEq_unit_eta.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Unit.VTmEq_cUnit.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Bool.VTyEq_bool.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Bool.VTmEq_true.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Bool.VTmEq_false.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Bool.VTmEq_cBool.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Bool.VTmEq_boolElim.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Bool.VTmEq_boolElim_true.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Bool.VTmEq_boolElim_false.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sum.VTyEq_sum.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sum.VTmEq_cSum.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sum.VTmEq_inl.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sum.VTmEq_inr.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.SumElim.VTmEq_sumElim.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.SumElim.VTmEq_sumElim_inl.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.SumElim.VTmEq_sumElim_inr.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Decoding.VTmEq_cU.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Decoding.VTyEq_El_cU.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Decoding.VTyEq_El_cNat.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Decoding.VTyEq_El_cEmpty.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Decoding.VTyEq_El_cProd.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Decoding.VTyEq_El_cSig.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Decoding.VTyEq_El_cId.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.LiftCodes.VTmEq_cLift_cU.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.LiftCodes.VTmEq_cLift_cNat.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.LiftCodes.VTmEq_cLift_cEmpty.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.LiftCodes.VTmEq_cLift_cProd.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.LiftCodes.VTmEq_cLift_cSig.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.LiftCodes.VTmEq_cLift_cId.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.CodesUnitBoolSum.VTyEq_El_cUnit.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.CodesUnitBoolSum.VTyEq_El_cBool.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.CodesUnitBoolSum.VTyEq_El_cSum.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.CodesUnitBoolSum.VTmEq_cLift_cUnit.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.CodesUnitBoolSum.VTmEq_cLift_cBool.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.CodesUnitBoolSum.VTmEq_cLift_cSum.

From Loquat.MLTTTarget.Fundamental Require Fundamental.

Print Assumptions Loquat.MLTTTarget.Fundamental.Fundamental.Fundamental.
Print Assumptions Loquat.MLTTTarget.Validity.Introductions.Sigma.VTmEq_pair_eta.
Print Assumptions Loquat.MLTTTarget.Validity.Substitution.VCtx_scons.
Print Assumptions Loquat.MLTTTarget.Validity.Substitution.VCtx_up.
Print Assumptions Loquat.MLTTTarget.Validity.Substitution.VTyEq_subst1.
Print Assumptions Loquat.MLTTTarget.Validity.Substitution.VTmEq_subst1.
Print Assumptions Loquat.MLTTTarget.Validity.Structural.VCtx_conv_snoc.
Print Assumptions Loquat.MLTTTarget.Validity.Expansion.VTyEq_red_l.
Print Assumptions Loquat.MLTTTarget.Validity.Expansion.VTmEq_red_l.

From Loquat.MLTTTarget.TypingProperties Require SubstitutionConv
  TypeConstructors Boundary SubjectReductionSteps.

Print Assumptions Loquat.MLTTTarget.TypingProperties.SubstitutionConv.typing_subst_conv.
Print Assumptions Loquat.MLTTTarget.TypingProperties.SubstitutionConv.typing_subst1_conv.
Print Assumptions Loquat.MLTTTarget.TypingProperties.TypeConstructors.RedTyEq_hd_view.
Print Assumptions Loquat.MLTTTarget.TypingProperties.TypeConstructors.ty_conv_inj.
Print Assumptions Loquat.MLTTTarget.TypingProperties.TypeConstructors.sum_ty_inj.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Boundary.boundary_ty_conv.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Boundary.boundary_tm_conv.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Boundary.boundary_tm.
Print Assumptions Loquat.MLTTTarget.TypingProperties.SubjectReductionSteps.subject_reduction.
Print Assumptions Loquat.MLTTTarget.TypingProperties.SubjectReductionSteps.subject_reduction_type.

From Loquat.MLTTTarget.LogicalRelation Require Normalising.
From Loquat.MLTTTarget.TypingProperties Require NormalisationDefinition
  Normalisation NormalisationType.

Print Assumptions Loquat.MLTTTarget.LogicalRelation.Normalising.LR_norm.
Print Assumptions Loquat.MLTTTarget.LogicalRelation.Normalising.LR_norm_tm.
Print Assumptions Loquat.MLTTTarget.TypingProperties.NormalisationDefinition.normalising_zero.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Normalisation.ty_conv_norm.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Normalisation.tm_conv_norm.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Normalisation.ty_norm.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Normalisation.tm_norm.
Print Assumptions Loquat.MLTTTarget.TypingProperties.NormalisationType.ored_dec.
Print Assumptions Loquat.MLTTTarget.TypingProperties.NormalisationType.normalising_type.
Print Assumptions Loquat.MLTTTarget.TypingProperties.NormalisationType.ty_norm_type.
Print Assumptions Loquat.MLTTTarget.TypingProperties.NormalisationType.tm_norm_type.

From Loquat.MLTTTarget.TypingProperties Require Stability ConvCtx.

Print Assumptions Loquat.MLTTTarget.TypingProperties.Stability._stability.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Stability._stability1.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Stability.elimSuccHypTy_conv.
Print Assumptions Loquat.MLTTTarget.TypingProperties.ConvCtx.stability.
Print Assumptions Loquat.MLTTTarget.TypingProperties.ConvCtx.stability1.
Print Assumptions Loquat.MLTTTarget.TypingProperties.ConvCtx.conv_ctx_trans.
Print Assumptions Loquat.MLTTTarget.TypingProperties.ConvCtx.idElimMotiveCtxConv.

From Loquat.MLTTTarget.TypingProperties Require TypeUniqueness.

Print Assumptions Loquat.MLTTTarget.TypingProperties.TypeUniqueness.type_uniq.

From Loquat.MLTTTarget.TypingProperties Require DeepNormDefinition.
From Loquat.MLTTTarget.Algorithmic Require DeepNormalisation.

Print Assumptions Loquat.MLTTTarget.TypingProperties.DeepNormDefinition.dnorm_succ_zero.
Print Assumptions Loquat.MLTTTarget.TypingProperties.DeepNormDefinition.dnorm_code_arrow.
Print Assumptions Loquat.MLTTTarget.TypingProperties.DeepNormDefinition.dnorm_code_sum.
Print Assumptions Loquat.MLTTTarget.TypingProperties.DeepNormDefinition.dnorm_inl_true.
Print Assumptions Loquat.MLTTTarget.TypingProperties.DeepNormDefinition.DeepNormInduction.
Print Assumptions Loquat.MLTTTarget.Algorithmic.DeepNormalisation.algo_conv_dnorm.
Print Assumptions Loquat.MLTTTarget.Algorithmic.DeepNormalisation.dnorm_tm_complete.
Print Assumptions Loquat.MLTTTarget.Algorithmic.DeepNormalisation.dnorm_ty_complete.

From Loquat.MLTTTarget.TypingProperties Require Consistency.

Print Assumptions Loquat.MLTTTarget.TypingProperties.Consistency.no_neutral_empty_ctx.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Consistency.consistency.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Consistency.nat_canonicity.
Print Assumptions Loquat.MLTTTarget.TypingProperties.Consistency.bool_canonicity.

(** * D5-Lvl, declarations binding level variables over D5-Sig *)

From Loquat.MLTTTarget.Levels Require LevelExpr LevelAtoms LevelPaths LevelPathsWalks
  LevelPathsCycles LevelEntail LevelEntailComplete LevelEntailSplit.

Print Assumptions Loquat.MLTTTarget.Levels.LevelExpr.leval_lsub.
Print Assumptions Loquat.MLTTTarget.Levels.LevelExpr.csat1_csub.
Print Assumptions Loquat.MLTTTarget.Levels.LevelAtoms.lnf_le.
Print Assumptions Loquat.MLTTTarget.Levels.LevelAtoms.lnf_attained.
Print Assumptions Loquat.MLTTTarget.Levels.LevelAtoms.gedges_valid.
Print Assumptions Loquat.MLTTTarget.Levels.LevelPaths.dist_sound.
Print Assumptions Loquat.MLTTTarget.Levels.LevelPathsWalks.dist_walk.
Print Assumptions Loquat.MLTTTarget.Levels.LevelPathsWalks.dist_complete.
Print Assumptions Loquat.MLTTTarget.Levels.LevelPathsCycles.closed_nonneg.
Print Assumptions Loquat.MLTTTarget.Levels.LevelPathsCycles.shorten.
Print Assumptions Loquat.MLTTTarget.Levels.LevelPathsCycles.dist_triangle.
Print Assumptions Loquat.MLTTTarget.Levels.LevelPathsCycles.dist_self.
Print Assumptions Loquat.MLTTTarget.Levels.LevelEntail.entails_k_sound.
Print Assumptions Loquat.MLTTTarget.Levels.LevelEntail.entails_split_sound.
Print Assumptions Loquat.MLTTTarget.Levels.LevelEntailComplete.passign_valid.
Print Assumptions Loquat.MLTTTarget.Levels.LevelEntailComplete.entails_k_complete.
Print Assumptions Loquat.MLTTTarget.Levels.LevelEntailComplete.entails_k_iff.
Print Assumptions Loquat.MLTTTarget.Levels.LevelEntail.centails_sound.
Print Assumptions Loquat.MLTTTarget.Levels.LevelEntail.lentails_dec_sound.
Print Assumptions Loquat.MLTTTarget.Levels.LevelEntailSplit.entails_split_complete.
Print Assumptions Loquat.MLTTTarget.Levels.LevelEntailSplit.entails_split_iff.
Print Assumptions Loquat.MLTTTarget.Levels.LevelEntailSplit.centails_iff.
Print Assumptions Loquat.MLTTTarget.Levels.LevelEntailSplit.lentails_dec_iff.

From Loquat.MLTTTarget.Levels Require LevelTerms LevelTermSubst.

Print Assumptions Loquat.MLTTTarget.Levels.LevelTerms.pinst_ext.
Print Assumptions Loquat.MLTTTarget.Levels.LevelTerms.pinst_plsub.
Print Assumptions Loquat.MLTTTarget.Levels.LevelTermSubst.pinst_pren.
Print Assumptions Loquat.MLTTTarget.Levels.LevelTermSubst.pinst_psubst.
Print Assumptions Loquat.MLTTTarget.Levels.LevelTermSubst.pinst_psubst1.

From Loquat.MLTTTarget.Levels Require LevelConstRen LevelSigJudgments.

Print Assumptions Loquat.MLTTTarget.Levels.LevelConstRen.pinst_kren.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSigJudgments.isig_wf.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSigJudgments.psig_const.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSigJudgments.psig_const_conv.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSigJudgments.fits_exist.

From Loquat.MLTTTarget.Levels Require LevelCtx LevelCtxJudgments.

Print Assumptions Loquat.MLTTTarget.Levels.LevelCtx.pinst_kel.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtx.wk_pctx.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtx.uok_union.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxJudgments.ptm_var.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxJudgments.ptm_app.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxJudgments.ptm_conv.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxJudgments.psig_in_ctx.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxJudgments.ptm_const.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxJudgments.id_Tu.

From Loquat.MLTTTarget.Levels Require LevelCtxCodes.

Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxCodes.ptm_cU.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxCodes.ptm_cProd.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxCodes.ptm_lift.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxCodes.pconv_el_prod.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxCodes.pconv_el_lift.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxCodes.pconv_inst.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxCodes.pconv_trans.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxCodes.pconv_prod.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxCodes.pconv_el.

From Loquat.MLTTTarget.Levels Require LevelSubstJudgments LevelCtxStability.

Print Assumptions Loquat.MLTTTarget.Levels.LevelSubstJudgments.pwf_ctx_lsub.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSubstJudgments.pwf_ty_lsub.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSubstJudgments.ptm_lsub.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSubstJudgments.pconv_ty_lsub.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSubstJudgments.pconv_tm_lsub.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxStability.pwf_ty_wk.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxStability.ptm_wk.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxStability.pconv_ty_wk.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxStability.pconv_tm_wk.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxStability.pwf_ty_subst1.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxStability.ptm_subst1.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxStability.pconv_ty_subst1.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCtxStability.pconv_tm_subst1.

From Loquat.MLTTTarget.Levels Require LevelSigWeakening.

Print Assumptions Loquat.MLTTTarget.Levels.LevelSigWeakening.pwf_ctx_sig_wk.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSigWeakening.pwf_ty_sig_wk.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSigWeakening.ptm_sig_wk.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSigWeakening.pconv_ty_sig_wk.
Print Assumptions Loquat.MLTTTarget.Levels.LevelSigWeakening.pconv_tm_sig_wk.

From Loquat.MLTTTarget.Levels Require LevelReduction.

Print Assumptions Loquat.MLTTTarget.Levels.LevelReduction.psubject_reduction.
Print Assumptions Loquat.MLTTTarget.Levels.LevelReduction.psubject_reduction_raw.
Print Assumptions Loquat.MLTTTarget.Levels.LevelReduction.psubject_reduction_type.
Print Assumptions Loquat.MLTTTarget.Levels.LevelReduction.psubject_reduction_type_raw.
Print Assumptions Loquat.MLTTTarget.Levels.LevelReduction.psubject_reduction_inst.
Print Assumptions Loquat.MLTTTarget.Levels.LevelReduction.pred_star_inst.

From Loquat.MLTTTarget.Levels Require LevelLiftSteps.

Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftSteps.plred_star_inst.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftSteps.plsubject_reduction.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftSteps.plsubject_reduction_type.

From Loquat.MLTTTarget.Levels Require LevelLiftConv.

Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftConv.pconvtm_lift_refl.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftConv.pconvtm_lift_lift.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftConv.pconvtm_lift_gapb.

From Loquat.MLTTTarget.Levels Require LevelLiftNeu.

Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftNeu.lifts_neutral_conv_gap.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftNeu.plift_neutral_gap.

From Loquat.MLTTTarget.Levels Require LevelConstUnfold.

Print Assumptions Loquat.MLTTTarget.Levels.LevelConstUnfold.pinst_pdelta.
Print Assumptions Loquat.MLTTTarget.Levels.LevelConstUnfold.pinst_pax.

From Loquat.MLTTTarget.Levels Require LevelLiftLeaf.

Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftLeaf.leaf_ok_typed.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftLeaf.lift_step_typed.

From Loquat.MLTTTarget.Levels Require LevelLiftStuck.

Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftStuck.pinst_nostep.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftStuck.ptm_stuck_whnf.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftStuck.pty_stuck_whnf.

From Loquat.MLTTTarget.Levels Require LevelLiftStuckTyped.

Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftStuckTyped.inst_gaps_zero.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftStuckTyped.ptm_spine_ok.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftStuckTyped.ptm_stuck_typed_whnf.

From Loquat.MLTTTarget.Levels Require LevelLiftNorm.

Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftNorm.plstep_spec.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftNorm.plnorm_fuel.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftNorm.ptm_plwhnf.
Print Assumptions Loquat.MLTTTarget.Levels.LevelLiftNorm.pty_plwhnf.

From Loquat.MLTTTarget.Levels Require LevelNormalisation.

Print Assumptions Loquat.MLTTTarget.Levels.LevelNormalisation.ptm_norm.
Print Assumptions Loquat.MLTTTarget.Levels.LevelNormalisation.pty_norm.
Print Assumptions Loquat.MLTTTarget.Levels.LevelNormalisation.ptm_norm_inst.
Print Assumptions Loquat.MLTTTarget.Levels.LevelNormalisation.pty_norm_inst.
Print Assumptions Loquat.MLTTTarget.Levels.LevelNormalisation.pstep_spec.

From Loquat.MLTTTarget.Levels Require LevelCheck LevelCheckSound.

Print Assumptions Loquat.MLTTTarget.Levels.LevelCheck.peqb_inst.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCheck.pwh_red.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCheckSound.checker_sound.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCheckSound.pcheck_sound.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCheckSound.lifted_var.
Print Assumptions Loquat.MLTTTarget.Levels.LevelCheckSound.beta_var.

(** * MLTTSigmaId_WeakJ (D2-W) *)

From Loquat.MLTTSigmaId_WeakJ Require Syntax.All DeclarativeInduction
  Examples.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.Syntax.NormalForms.whne_uniq.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Syntax.NormalForms.isId_uniq.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Syntax.NormalFormsRen.whne_ren.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Syntax.UntypedReduction.ored_det.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Syntax.UntypedReduction.whred_det.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Syntax.UntypedReductionLemmas.credalg_str.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.DeclarativeInduction.WfDeclInduction.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.DeclarativeInduction._termGen.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Examples.conv_pair_eta.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Examples.nored_idelim_refl.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Examples.ty_idelim_comp.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Examples.conv_idelim_comp.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Examples.neu_conv_idelim.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Examples.neu_conv_idelim_comp.

From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance Examples.
From Loquat.MLTTSigmaId_WeakJ Require GenericDeterminism.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.DeclarativeProperties.typing_wk.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.DeclarativeBoundaries.boundary_tm_conv_ctx.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.DeclarativeBoundaries.redtmdecl_wk.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.WeakDeclarativeInstance.WeakDeclarativeTypingProperties.DeclarativeTypingProperties.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.GenericDeterminism.redtmwf_det.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.GenericDeterminism.isWfPair_isPair.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.Examples.ty_pair_wk.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.Examples.ty_idelim_comp_wk.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.Examples.conv_idelim_comp_wk.

From Loquat.MLTTSigmaId_WeakJ Require LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Examples.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition.Def.level_unique.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition.Def.NatRedTmEq.NatRedEqInduction.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition.Def.IdRedTmEq.IdPropEq_isId.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition.Def.redTyRecFwd.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Examples.lr_zero.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Examples.lr_sig_nat.

From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Properties.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Inversion.escapeTm.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Inversion.irrLR.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Inversion.cumLR.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Inversion.irrΣ.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Inversion.irrId.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.symLR.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.symLRΣ.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.symLRId.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.transLR.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.transLRΣ.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.transLRId.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.perLRTm.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.wkLR.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.wkLRΣ.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.reflectLR.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.reflect_Sig.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.reflect_Id.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.instKripkeSubstTm.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.redSubstTmEq.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Transitivity.redTmFwd'.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Inversion.normRedΣ.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Inversion.normRedId.

From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions Require Sigma Id.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Escape.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Sigma.natElimRedEq.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Sigma.emptyElimRedEq.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Sigma.appcongTerm.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Sigma.sndRed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Sigma.sigEtaRed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Sigma.pairCongRed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Id.reflCongRed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Id.idElimCongRed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Escape.transValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Escape.transValidTm.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Escape.escapeValidTm.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Escape.wkValidTm.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Escape.substSTm.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Id.idElimCompCongRed.

From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Sigma IdElim.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Escape.varnValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.PiValidU.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.appValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.lamValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.betaValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.etaValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.natElimValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.natElimSuccValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.emptyElimValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.SigValidU.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.fstValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.sndValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.pairCongValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.Sigma.sigEtaValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.IdElim.IdValidU.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.IdElim.reflValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.IdElim.IdElimValid.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Validity.Introductions.IdElim.IdElimCompValid.

From Loquat.MLTTSigmaId_WeakJ.Fundamental Require Fundamental.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Substitution.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.Fundamental.Fundamental.Fundamental.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Fundamental.Fundamental.Fundamental_subst_conv.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.Substitution._typing_subst.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.Substitution.TypingSubstLogRel.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.Fundamental.CasesId.FundTmEqIdElimComp.

From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Boundary ConvCtx TypeConstructors
  SubjectReduction.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.Boundary.boundary.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.ConvCtx.stability.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.ConvCtx.idElimMotiveCtxConv.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.TypeConstructors._ty_conv_inj.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.SubjectReduction.subject_reduction_closed.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.SubjectReduction.subject_reduction_type_closed.

From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require NormalisationDefinition Normalisation.

Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.NormalisationDefinition.normalising_zero.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.Normalisation._tm_norm.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.Normalisation._ty_norm.
Print Assumptions Loquat.MLTTSigmaId_WeakJ.TypingProperties.Normalisation.NormalisationLogRel.

From Loquat.MLTTSigmaId_WeakJ_to_MLTTSigmaId Require Typing Consistency.

Print Assumptions Loquat.MLTTSigmaId_WeakJ_to_MLTTSigmaId.Typing.tr_typing.
Print Assumptions Loquat.MLTTSigmaId_WeakJ_to_MLTTSigmaId.Consistency.consistency_closed.

From Loquat.MLTTUnivalence_to_MLTTTarget Require Syntax Typing Consistency.

Print Assumptions Loquat.MLTTUnivalence_to_MLTTTarget.Syntax.tr_subst.
Print Assumptions Loquat.MLTTUnivalence_to_MLTTTarget.Syntax.tr_axioms.
Print Assumptions Loquat.MLTTUnivalence_to_MLTTTarget.Syntax.tr_ua_axioms.
Print Assumptions Loquat.MLTTUnivalence_to_MLTTTarget.Typing.tr_typing.
Print Assumptions Loquat.MLTTUnivalence_to_MLTTTarget.Consistency.no_empty_d4_axioms_of_lem_axioms.
Print Assumptions Loquat.MLTTUnivalence_to_MLTTTarget.Consistency.no_empty_d4_ua_axioms_of_d5.

From Loquat.MLTTTarget_to_CartesianTarget Require Translation TranslationForms
  TranslationTyping TranslationId TranslationJ TranslationUa Consistency.

Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.Translation.tr_ren.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.Translation.tr_subst.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.TranslationForms.typed_not_type.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.TranslationForms.step_app_typed.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.TranslationTyping.tr_decl.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.TranslationId.tr_refl_case.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.TranslationId.tr_refl_cong_case.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.TranslationJ.tr_idelim_case.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.TranslationJ.tr_idelim_cong_case.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.TranslationJ.tr_idelim_refl_case.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.TranslationJ.tr_judgments.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.TranslationUa.ua_subst_ok.
Print Assumptions Loquat.MLTTTarget_to_CartesianTarget.Consistency.no_empty_ua_axioms.

(** * Certificates of the Cons cells of section 6 *)

From Loquat.Certificates Require ConsDependent.

Print Assumptions Loquat.Certificates.ConsDependent.D1.consistent.
Print Assumptions Loquat.Certificates.ConsDependent.D1.canonical.
Print Assumptions Loquat.Certificates.ConsDependent.D2.consistent.
Print Assumptions Loquat.Certificates.ConsDependent.D2.canonical.
Print Assumptions Loquat.Certificates.ConsDependent.D2W.consistent.
Print Assumptions Loquat.Certificates.ConsDependent.D3.consistent.
Print Assumptions Loquat.Certificates.ConsDependent.D3.canonical.
Print Assumptions Loquat.Certificates.ConsDependent.D4.cons_ua_axioms.
Print Assumptions Loquat.Certificates.ConsDependent.D4.cons_axioms_of_lem_axioms.
Print Assumptions Loquat.Certificates.ConsDependent.D5.consistent.
Print Assumptions Loquat.Certificates.ConsDependent.D5.canonical.
Print Assumptions Loquat.Certificates.ConsDependent.D5.cons_ua_axioms.
Print Assumptions Loquat.Certificates.ConsDependent.D5.cons_axioms_of_lem_axioms.

(** * Certificates of the Norm cells of section 6 *)

From Loquat.Certificates Require NormDependent.

Print Assumptions Loquat.Certificates.NormDependent.D1.normalizing.
Print Assumptions Loquat.Certificates.NormDependent.D2.normalizing.
Print Assumptions Loquat.Certificates.NormDependent.D2W.normalizing.
Print Assumptions Loquat.Certificates.NormDependent.D3.normalizing.
Print Assumptions Loquat.Certificates.NormDependent.D4.normalizing.
Print Assumptions Loquat.Certificates.NormDependent.D5.normalizing.
Print Assumptions Loquat.Certificates.NormDependent.D5Sig.normalizing.
Print Assumptions Loquat.Certificates.NormDependent.D5Lvl.normalizing.
