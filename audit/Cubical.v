(** The headline theorems of the cubical branch, each checked for
    axioms.

    Source: Written here.

    System: audit. Layer: audit.

    License: MIT. *)

(** [scripts/check_assumptions.sh] compiles every file in [audit/] and
    fails unless every [Print Assumptions] prints "Closed under the
    global context". This file holds the systems of section 7 of the
    map. *)

(** * CartesianInterval (C1a) *)

From Loquat.CartesianInterval Require Stability Semantics Decision.

Print Assumptions Loquat.CartesianInterval.Stability.entails_weaken.
Print Assumptions Loquat.CartesianInterval.Stability.entails_subst.
Print Assumptions Loquat.CartesianInterval.Stability.entails_cut.
Print Assumptions Loquat.CartesianInterval.Semantics.entails_sound.
Print Assumptions Loquat.CartesianInterval.Semantics.consistent.
Print Assumptions Loquat.CartesianInterval.Decision.decide_sound.
Print Assumptions Loquat.CartesianInterval.Decision.decide_complete.
Print Assumptions Loquat.CartesianInterval.Decision.entails_complete.
Print Assumptions Loquat.CartesianInterval.Decision.entails_dec.
Print Assumptions Loquat.CartesianInterval.Decision.entails_nil_or.

From Loquat.CartesianInterval Require EqnSort Faces FacesCanon Unifiers.

Print Assumptions Loquat.CartesianInterval.EqnSort.sorted_unique.
Print Assumptions Loquat.CartesianInterval.Faces.faces_sound.
Print Assumptions Loquat.CartesianInterval.Faces.faces_cover.
Print Assumptions Loquat.CartesianInterval.FacesCanon.faces_equiv.
Print Assumptions Loquat.CartesianInterval.Unifiers.face_unifier.
Print Assumptions Loquat.CartesianInterval.Unifiers.sat_face.

(** * CartesianInterval_Conj (C1a-Conj) *)

From Loquat.CartesianInterval_Conj Require Stability CofEquality Semantics Decision.

Print Assumptions Loquat.CartesianInterval_Conj.Stability.entails_weaken.
Print Assumptions Loquat.CartesianInterval_Conj.Stability.entails_subst.
Print Assumptions Loquat.CartesianInterval_Conj.Stability.entails_cut.
Print Assumptions Loquat.CartesianInterval_Conj.CofEquality.cof_eq_entails.
Print Assumptions Loquat.CartesianInterval_Conj.CofEquality.cof_eq_hyp.
Print Assumptions Loquat.CartesianInterval_Conj.CofEquality.cof_eq_subst.
Print Assumptions Loquat.CartesianInterval_Conj.Semantics.entails_sound.
Print Assumptions Loquat.CartesianInterval_Conj.Semantics.consistent.
Print Assumptions Loquat.CartesianInterval_Conj.Decision.decide_sound.
Print Assumptions Loquat.CartesianInterval_Conj.Decision.decide_complete.
Print Assumptions Loquat.CartesianInterval_Conj.Decision.entails_complete.
Print Assumptions Loquat.CartesianInterval_Conj.Decision.entails_dec.
Print Assumptions Loquat.CartesianInterval_Conj.Decision.cof_eq_dec.

(** * CartesianPaths (C1b) *)

From Loquat.CartesianPaths Require CofStability DimStability Renaming
  Substitution SubjectReduction Consistency DimConv Restriction Injectivity
  Computability ComPathTyping KanComputability Functionality Fundamental
  Canonicity NormalForms OpenComputability Reflection CtxConv NormalSystems
  OpenKan OpenSubst OpenIf OpenFundamental Normalization.

Print Assumptions Loquat.CartesianPaths.CofStability.judg_cof_le.
Print Assumptions Loquat.CartesianPaths.CofStability.has_ty_cof_cut.
Print Assumptions Loquat.CartesianPaths.DimStability.judg_dsubst.
Print Assumptions Loquat.CartesianPaths.DimStability.has_ty_dsubst1.
Print Assumptions Loquat.CartesianPaths.Renaming.judg_ren.
Print Assumptions Loquat.CartesianPaths.Renaming.has_ty_weaken.
Print Assumptions Loquat.CartesianPaths.Substitution.judg_subst.
Print Assumptions Loquat.CartesianPaths.Substitution.has_ty_subst1.
Print Assumptions Loquat.CartesianPaths.DimConv.judg_dsubst_conv.
Print Assumptions Loquat.CartesianPaths.Restriction.tm_eq_of_instances.
Print Assumptions Loquat.CartesianPaths.SubjectReduction.red_tm_eq.
Print Assumptions Loquat.CartesianPaths.SubjectReduction.reds_tm_eq.
Print Assumptions Loquat.CartesianPaths.SubjectReduction.red_det.
Print Assumptions Loquat.CartesianPaths.Consistency.judg_sound.
Print Assumptions Loquat.CartesianPaths.Consistency.consistency.
Print Assumptions Loquat.CartesianPaths.Injectivity.ty_eq_inv.
Print Assumptions Loquat.CartesianPaths.Injectivity.path_eq_inv.
Print Assumptions Loquat.CartesianPaths.Injectivity.bool_path_neq.
Print Assumptions Loquat.CartesianPaths.Computability.computable_dsubst.
Print Assumptions Loquat.CartesianPaths.Computability.computable_tm_eq.
Print Assumptions Loquat.CartesianPaths.Computability.computable_conv.
Print Assumptions Loquat.CartesianPaths.ComPathTyping.kan_ok_path_body.
Print Assumptions Loquat.CartesianPaths.ComPathTyping.has_ty_com_path.
Print Assumptions Loquat.CartesianPaths.KanComputability.computable_com.
Print Assumptions Loquat.CartesianPaths.Functionality.judg_subst_eq.
Print Assumptions Loquat.CartesianPaths.Functionality.ty_eq_subst1.
Print Assumptions Loquat.CartesianPaths.Fundamental.fundamental.
Print Assumptions Loquat.CartesianPaths.Canonicity.canonicity.
Print Assumptions Loquat.CartesianPaths.Canonicity.canonicity_disj.
Print Assumptions Loquat.CartesianPaths.Canonicity.no_path_true_false.
Print Assumptions Loquat.CartesianPaths.NormalForms.normal_ren.
Print Assumptions Loquat.CartesianPaths.OpenComputability.ocomp_dsubst.
Print Assumptions Loquat.CartesianPaths.OpenComputability.ocomp_tm_eq.
Print Assumptions Loquat.CartesianPaths.OpenComputability.ocomp_conv.
Print Assumptions Loquat.CartesianPaths.OpenComputability.ocomp_weaken.
Print Assumptions Loquat.CartesianPaths.Reflection.reflect.
Print Assumptions Loquat.CartesianPaths.Reflection.reflect_var.
Print Assumptions Loquat.CartesianPaths.Reflection.reify.
Print Assumptions Loquat.CartesianPaths.Reflection.reify_ty.
Print Assumptions Loquat.CartesianPaths.CtxConv.has_ty_unifier.
Print Assumptions Loquat.CartesianPaths.CtxConv.tm_eq_unifier.
Print Assumptions Loquat.CartesianPaths.NormalSystems.sys_build.
Print Assumptions Loquat.CartesianPaths.NormalSystems.tube_sys.
Print Assumptions Loquat.CartesianPaths.OpenKan.com_bool_nf.
Print Assumptions Loquat.CartesianPaths.OpenKan.ocomp_com.
Print Assumptions Loquat.CartesianPaths.OpenIf.ocomp_if.
Print Assumptions Loquat.CartesianPaths.OpenFundamental.fundamental_open.
Print Assumptions Loquat.CartesianPaths.Normalization.normalization.
Print Assumptions Loquat.CartesianPaths.Normalization.normalization_ty.
Print Assumptions Loquat.CartesianPaths.Normalization.normalization_inst.

From Loquat.CartesianPaths Require NormalTrees.

Print Assumptions Loquat.CartesianPaths.NormalTrees.ty_eq_unifier.
Print Assumptions Loquat.CartesianPaths.NormalTrees.face_nf.
Print Assumptions Loquat.CartesianPaths.NormalTrees.face_nf_ty.
Print Assumptions Loquat.CartesianPaths.NormalTrees.branches_build.
Print Assumptions Loquat.CartesianPaths.NormalTrees.tree_build.
Print Assumptions Loquat.CartesianPaths.NormalTrees.normalization_hyp.
Print Assumptions Loquat.CartesianPaths.NormalTrees.normalization_hyp_split.

From Loquat.CartesianPaths Require Evaluation VcomLaws EvalTmSubst.

Print Assumptions Loquat.CartesianPaths.ReadingLaws.readback_ext.
Print Assumptions Loquat.CartesianPaths.VcomLaws.vcom_ext.
Print Assumptions Loquat.CartesianPaths.EvalLaws.eval_ext_all.
Print Assumptions Loquat.CartesianPaths.EvalLaws.eval_nat_all.
Print Assumptions Loquat.CartesianPaths.EvalSubst.eval_dsubst_all.
Print Assumptions Loquat.CartesianPaths.EvalSubst.eval_ren_all.
Print Assumptions Loquat.CartesianPaths.RenLaws.vcom_ren.
Print Assumptions Loquat.CartesianPaths.EvalRen.eval_vren_all.
Print Assumptions Loquat.CartesianPaths.EvalTmSubst.eval_subst_all.
Print Assumptions Loquat.CartesianPaths.EvalTmSubst.evalty_subst1.

From Loquat.CartesianPaths Require NbeModel.

Print Assumptions Loquat.CartesianPaths.EvalStage.eval_dsubst1.
Print Assumptions Loquat.CartesianPaths.EvalStage.evalty_dsubst1.
Print Assumptions Loquat.CartesianPaths.TypedReadings.rreflect_typed.
Print Assumptions Loquat.CartesianPaths.TypedReadings.rwf_ren.
Print Assumptions Loquat.CartesianPaths.NbeModel.typed_shift.
Print Assumptions Loquat.CartesianPaths.NbeModel.nbe_good_dshift.

From Loquat.CartesianPaths Require NbeRules.

Print Assumptions Loquat.CartesianPaths.NbeRules.sem_split.
Print Assumptions Loquat.CartesianPaths.NbeRules.eval_split_r.
Print Assumptions Loquat.CartesianPaths.NbeRules.sem_wf_path.
Print Assumptions Loquat.CartesianPaths.NbeRules.sem_papp.
Print Assumptions Loquat.CartesianPaths.NbeRules.sem_plam.
Print Assumptions Loquat.CartesianPaths.NbeRules.sem_eta.

From Loquat.CartesianPaths Require NbeNatural.

Print Assumptions Loquat.CartesianPaths.NbeNatural.nbe_natural_dshift.
Print Assumptions Loquat.CartesianPaths.NbeNatural.nat_split.
Print Assumptions Loquat.CartesianPaths.NbeNatural.nat_papp.
Print Assumptions Loquat.CartesianPaths.NbeNatural.nat_plam.
Print Assumptions Loquat.CartesianPaths.NbeNatural.sem_if.

From Loquat.CartesianPaths Require NbeTypeNatural.

Print Assumptions Loquat.CartesianPaths.NbeTypeNatural.rreflect_nat.
Print Assumptions Loquat.CartesianPaths.NbeTypeNatural.tnat_path.
Print Assumptions Loquat.CartesianPaths.NbeTypeNatural.nat_if.

From Loquat.CartesianPaths Require VcomTyping NbeCom.

Print Assumptions Loquat.CartesianPaths.VcomTyping.vcom_typed.
Print Assumptions Loquat.CartesianPaths.VcomTyping.vcom_canon.
Print Assumptions Loquat.CartesianPaths.NbeCom.sem_com.
Print Assumptions Loquat.CartesianPaths.NbeCom.sem_com_tube.
Print Assumptions Loquat.CartesianPaths.NbeCom.sem_com_refl.
Print Assumptions Loquat.CartesianPaths.NbeCom.sem_com_canon.

From Loquat.CartesianPaths Require NbeComEq.

Print Assumptions Loquat.CartesianPaths.NbeComEq.vcom_cof.
Print Assumptions Loquat.CartesianPaths.NbeComEq.sem_com_cong.
Print Assumptions Loquat.CartesianPaths.NbeComEq.sem_com_path.

From Loquat.CartesianPaths Require VcomNatural.

Print Assumptions Loquat.CartesianPaths.VcomNatural.tube_canon_hit.
Print Assumptions Loquat.CartesianPaths.VcomNatural.vcom_nat.

From Loquat.CartesianPaths Require NbeComNatural.

Print Assumptions Loquat.CartesianPaths.NbeComNatural.nat_com.

From Loquat.CartesianPaths Require NbeEnv.

Print Assumptions Loquat.CartesianPaths.NbeEnv.nbe_good_cof.
Print Assumptions Loquat.CartesianPaths.NbeEnv.nbe_natural_cof.
Print Assumptions Loquat.CartesianPaths.NbeEnv.nbe_good_econs.
Print Assumptions Loquat.CartesianPaths.NbeEnv.nbe_natural_econs.
Print Assumptions Loquat.CartesianPaths.NbeEnv.nbe_good_dup.
Print Assumptions Loquat.CartesianPaths.NbeEnv.nbe_natural_dup.

From Loquat.CartesianPaths Require NbeSemantic NbeSemCof NbeSemPaths NbeSemIf.

Print Assumptions Loquat.CartesianPaths.NbeSemantic.rwf_shape.
Print Assumptions Loquat.CartesianPaths.NbeSemantic.fund_T_conv.
Print Assumptions Loquat.CartesianPaths.NbeSemantic.fund_E_conv.
Print Assumptions Loquat.CartesianPaths.NbeSemCof.fund_T_split.
Print Assumptions Loquat.CartesianPaths.NbeSemCof.fund_TE_split.
Print Assumptions Loquat.CartesianPaths.NbeSemCof.fund_E_split_r.
Print Assumptions Loquat.CartesianPaths.NbeSemCof.fund_E_split.
Print Assumptions Loquat.CartesianPaths.NbeSemPaths.fund_TE_path.
Print Assumptions Loquat.CartesianPaths.NbeSemPaths.fund_T_plam.
Print Assumptions Loquat.CartesianPaths.NbeSemPaths.fund_E_papp.
Print Assumptions Loquat.CartesianPaths.NbeSemIf.nbe_env_motive.
Print Assumptions Loquat.CartesianPaths.NbeSemIf.fund_T_if.
Print Assumptions Loquat.CartesianPaths.NbeSemIf.fund_E_if.

From Loquat.CartesianPaths Require NbeSemCom NbeFundamental NbeCompleteness.

Print Assumptions Loquat.CartesianPaths.NbeSemCom.fund_T_com.
Print Assumptions Loquat.CartesianPaths.NbeSemCom.fund_E_com.
Print Assumptions Loquat.CartesianPaths.NbeSemCom.fund_E_com_refl.
Print Assumptions Loquat.CartesianPaths.NbeSemCom.fund_E_com_canon.
Print Assumptions Loquat.CartesianPaths.NbeFundamental.nbe_fundamental.
Print Assumptions Loquat.CartesianPaths.NbeCompleteness.env_nbe.
Print Assumptions Loquat.CartesianPaths.NbeCompleteness.nbe_complete.
Print Assumptions Loquat.CartesianPaths.NbeCompleteness.nbe_complete_ty.

From Loquat.CartesianPaths Require Gluing.

Print Assumptions Loquat.CartesianPaths.Gluing.glue_dsubst.
Print Assumptions Loquat.CartesianPaths.Gluing.glue_tm_eq.
Print Assumptions Loquat.CartesianPaths.Gluing.glue_conv.
Print Assumptions Loquat.CartesianPaths.Gluing.glue_reify.

From Loquat.CartesianPaths Require GluingReflection.

Print Assumptions Loquat.CartesianPaths.GluingReflection.glue_of_rglue.
Print Assumptions Loquat.CartesianPaths.GluingReflection.rglue_of_glue.
Print Assumptions Loquat.CartesianPaths.GluingReflection.rglue_reflect.
Print Assumptions Loquat.CartesianPaths.GluingReflection.glue_reflect.
Print Assumptions Loquat.CartesianPaths.GluingReflection.glue_ty_reify.

From Loquat.CartesianPaths Require GluingRenaming.

Print Assumptions Loquat.CartesianPaths.GluingRenaming.rglue_ren.
Print Assumptions Loquat.CartesianPaths.GluingRenaming.glue_ren.
Print Assumptions Loquat.CartesianPaths.GluingRenaming.rglue_ty_ren.
Print Assumptions Loquat.CartesianPaths.GluingRenaming.glue_ty_ren.

From Loquat.CartesianPaths Require GluingComBool.

Print Assumptions Loquat.CartesianPaths.GluingComBool.rglue_com_bool.

From Loquat.CartesianPaths Require GluingCom.

Print Assumptions Loquat.CartesianPaths.GluingCom.rglue_com.

From Loquat.CartesianPaths Require GluingFundamental Decision.

Print Assumptions Loquat.CartesianPaths.GluingFundamental.glue_fundamental.
Print Assumptions Loquat.CartesianPaths.GluingFundamental.glue_env_env.
Print Assumptions Loquat.CartesianPaths.Decision.norm_sound.
Print Assumptions Loquat.CartesianPaths.Decision.normty_sound.
Print Assumptions Loquat.CartesianPaths.Decision.tm_eq_norm.
Print Assumptions Loquat.CartesianPaths.Decision.ty_eq_normty.
Print Assumptions Loquat.CartesianPaths.Decision.tm_eq_dec.
Print Assumptions Loquat.CartesianPaths.Decision.ty_eq_dec.

From Loquat.CartesianPaths Require FaceDecision.

Print Assumptions Loquat.CartesianPaths.FaceDecision.tm_eq_on_faces.
Print Assumptions Loquat.CartesianPaths.FaceDecision.ty_eq_on_faces.
Print Assumptions Loquat.CartesianPaths.FaceDecision.tm_eq_hyp_dec.
Print Assumptions Loquat.CartesianPaths.FaceDecision.ty_eq_hyp_dec.

From Loquat.CartesianPaths Require Inversion TypeSplit.
Print Assumptions Loquat.CartesianPaths.Inversion.has_ty_inv.
Print Assumptions Loquat.CartesianPaths.Inversion.has_ty_absurd.
Print Assumptions Loquat.CartesianPaths.TypeSplit.ty_split_correct.

From Loquat.CartesianPaths Require SplitCheck CheckerSound CheckerComplete CheckerDecision.
Print Assumptions Loquat.CartesianPaths.FaceDecision.conv_ty_spec.
Print Assumptions Loquat.CartesianPaths.FaceDecision.conv_tm_spec.
Print Assumptions Loquat.CartesianPaths.SplitCheck.split_check_sound.
Print Assumptions Loquat.CartesianPaths.SplitCheck.split_check_complete.
Print Assumptions Loquat.CartesianPaths.CheckerSound.checker_sound.
Print Assumptions Loquat.CartesianPaths.CheckerComplete.checker_complete.
Print Assumptions Loquat.CartesianPaths.CheckerDecision.check_ctx_spec.
Print Assumptions Loquat.CartesianPaths.CheckerDecision.check_ty_spec.
Print Assumptions Loquat.CartesianPaths.CheckerDecision.check_spec.
Print Assumptions Loquat.CartesianPaths.CheckerDecision.infer_sound.
Print Assumptions Loquat.CartesianPaths.CheckerDecision.infer_complete.
Print Assumptions Loquat.CartesianPaths.CheckerDecision.wf_ctx_dec.
Print Assumptions Loquat.CartesianPaths.CheckerDecision.wf_ty_dec.
Print Assumptions Loquat.CartesianPaths.CheckerDecision.has_ty_dec.
Print Assumptions Loquat.CartesianPaths.CheckerDecision.typable_dec.

(** * CartesianPaths_SNe (C1b-SNe) *)

From Loquat.CartesianPaths_SNe Require Stability Inversion Reflection
  Normalization Completeness Idempotence Decision SubjectReduction
  Canonicity CheckerSound CheckerComplete CheckerDecision.

Print Assumptions Loquat.CartesianPaths_SNe.Stability.judg_dsubst.
Print Assumptions Loquat.CartesianPaths_SNe.Stability.judg_ren.
Print Assumptions Loquat.CartesianPaths_SNe.Inversion.ty_eq_inv.
Print Assumptions Loquat.CartesianPaths_SNe.SubjectReduction.red_tm_eq.
Print Assumptions Loquat.CartesianPaths_SNe.SubjectReduction.reds_tm_eq.
Print Assumptions Loquat.CartesianPaths_SNe.SubjectReduction.red_det.
Print Assumptions Loquat.CartesianPaths_SNe.Reflection.reflect.
Print Assumptions Loquat.CartesianPaths_SNe.Reflection.reflect_stabilized.
Print Assumptions Loquat.CartesianPaths_SNe.Reflection.reify.
Print Assumptions Loquat.CartesianPaths_SNe.Reflection.reify_ty.
Print Assumptions Loquat.CartesianPaths_SNe.Normalization.fundamental.
Print Assumptions Loquat.CartesianPaths_SNe.Normalization.normalization.
Print Assumptions Loquat.CartesianPaths_SNe.Normalization.normalization_ty.
Print Assumptions Loquat.CartesianPaths_SNe.Canonicity.consistency.
Print Assumptions Loquat.CartesianPaths_SNe.Canonicity.canonicity.
Print Assumptions Loquat.CartesianPaths_SNe.Canonicity.no_path_true_false.
Print Assumptions Loquat.CartesianPaths_SNe.Completeness.fundamental_model.
Print Assumptions Loquat.CartesianPaths_SNe.Completeness.completeness.
Print Assumptions Loquat.CartesianPaths_SNe.Completeness.completeness_ty.
Print Assumptions Loquat.CartesianPaths_SNe.Idempotence.eval_normal.
Print Assumptions Loquat.CartesianPaths_SNe.Decision.norm_sound.
Print Assumptions Loquat.CartesianPaths_SNe.Decision.normty_sound.
Print Assumptions Loquat.CartesianPaths_SNe.Decision.tm_eq_norm.
Print Assumptions Loquat.CartesianPaths_SNe.Decision.ty_eq_normty.
Print Assumptions Loquat.CartesianPaths_SNe.Decision.tm_eq_dec.
Print Assumptions Loquat.CartesianPaths_SNe.Decision.ty_eq_dec.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerSound.checker_sound_k.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerComplete.has_ty_inv.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerComplete.checker_complete_k.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerDecision.check_ctx_spec.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerDecision.check_ty_spec.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerDecision.check_spec.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerSound.infer_sound.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerDecision.infer_complete.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerDecision.wf_ctx_dec.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerDecision.wf_ty_dec.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerDecision.has_ty_dec.
Print Assumptions Loquat.CartesianPaths_SNe.CheckerDecision.typable_dec.

(** * CartesianPiSigma (C1c) *)

From Loquat.CartesianPiSigma Require CofStability DimStability Renaming
  Substitution SubjectReduction ModelComAll Consistency Injectivity NormalForms
  OpenStability OpenConversion ReflectionTypes Functionality OpenIf DimConv CtxConv
  NormalSystems ComPathTyping FillTyping ComPiSigmaTyping ComPiSigmaSteps OpenKan
  OpenKanPath OpenKanSigma OpenKanPi TypingInversion Presupposition
  OpenTypeConv OpenInstances OpenIntro OpenFundamental Normalization NormalTrees
  ClosedComputability ClosedTypes ClosedConversion Restriction ClosedKan
  ClosedKanPath ClosedKanSigma ClosedKanPi ClosedSubst ClosedIntro
  ClosedFundamental Canonicity Fuel ReadingLaws EvalRen StageLaws EvalStageExt
  EvalStage Similarity EvalSimilar Computations NbePer NbePerLaws NbeCtx
  NbeRegular NbePerExt NbePerShift NbePerRen
  NbeCofinal NbeGlue NbeGlueBool NbeNePair NbeGlueSigma NbeNeApp NbeGluePi NbeNePath NbeGluePath
  NbeReify NbeSemJudg NbeSemForm NbeSimClo NbeSim NbeSubst NbeSemVar
  NbeSemIf NbeBeta NbeSemPi NbeSemSigma NbeSemPath NbePlam NbeSemPathLam
  NbeSplit NbeSemSplit.

Print Assumptions Loquat.CartesianPiSigma.CofStability.judg_cof_le.
Print Assumptions Loquat.CartesianPiSigma.CofStability.has_ty_cof_cut.
Print Assumptions Loquat.CartesianPiSigma.DimStability.judg_dsubst.
Print Assumptions Loquat.CartesianPiSigma.DimStability.has_ty_dsubst1.
Print Assumptions Loquat.CartesianPiSigma.Renaming.judg_ren.
Print Assumptions Loquat.CartesianPiSigma.Renaming.has_ty_weaken.
Print Assumptions Loquat.CartesianPiSigma.Substitution.judg_subst.
Print Assumptions Loquat.CartesianPiSigma.Substitution.has_ty_subst1.
Print Assumptions Loquat.CartesianPiSigma.SubjectReduction.red_tm_eq.
Print Assumptions Loquat.CartesianPiSigma.SubjectReduction.reds_tm_eq.
Print Assumptions Loquat.CartesianPiSigma.SubjectReduction.red_det.
Print Assumptions Loquat.CartesianPiSigma.ModelReduction.whstep_det.
Print Assumptions Loquat.CartesianPiSigma.ModelPer.sty_whstep.
Print Assumptions Loquat.CartesianPiSigma.ModelPer.core_all.
Print Assumptions Loquat.CartesianPiSigma.ModelComAll.com_ok_all.
Print Assumptions Loquat.CartesianPiSigma.Consistency.judg_sound.
Print Assumptions Loquat.CartesianPiSigma.Consistency.consistency.
Print Assumptions Loquat.CartesianPiSigma.Injectivity.ty_eq_inv.
Print Assumptions Loquat.CartesianPiSigma.Injectivity.pi_eq_inv.
Print Assumptions Loquat.CartesianPiSigma.Injectivity.sigma_eq_inv.
Print Assumptions Loquat.CartesianPiSigma.Injectivity.path_eq_inv.
Print Assumptions Loquat.CartesianPiSigma.NormalForms.normal_ren.
Print Assumptions Loquat.CartesianPiSigma.OpenStability.ocomp_dsubst.
Print Assumptions Loquat.CartesianPiSigma.OpenStability.ocompty_dsubst.
Print Assumptions Loquat.CartesianPiSigma.OpenStability.ocomp_ren.
Print Assumptions Loquat.CartesianPiSigma.OpenStability.ocompty_ren.
Print Assumptions Loquat.CartesianPiSigma.OpenConversion.ocomp_conv.
Print Assumptions Loquat.CartesianPiSigma.OpenConversion.ocomp_tm_eq.
Print Assumptions Loquat.CartesianPiSigma.Reflection.reflect_reify.
Print Assumptions Loquat.CartesianPiSigma.Reflection.reflect_var.
Print Assumptions Loquat.CartesianPiSigma.ReflectionTypes.reify_ty.
Print Assumptions Loquat.CartesianPiSigma.Functionality.judg_subst_eq.
Print Assumptions Loquat.CartesianPiSigma.Functionality.ty_eq_subst1_arg.
Print Assumptions Loquat.CartesianPiSigma.OpenIf.ocomp_if.
Print Assumptions Loquat.CartesianPiSigma.DimConv.judg_dsubst_conv.
Print Assumptions Loquat.CartesianPiSigma.CtxConv.has_ty_unifier.
Print Assumptions Loquat.CartesianPiSigma.CtxConv.tm_eq_unifier.
Print Assumptions Loquat.CartesianPiSigma.CtxConv.ty_eq_unifier.
Print Assumptions Loquat.CartesianPiSigma.NormalSystems.sys_build.
Print Assumptions Loquat.CartesianPiSigma.NormalSystems.tube_sys.
Print Assumptions Loquat.CartesianPiSigma.ComPathTyping.kan_ok_path_body.
Print Assumptions Loquat.CartesianPiSigma.ComPathTyping.has_ty_com_path.
Print Assumptions Loquat.CartesianPiSigma.ComPiSigmaTyping.kan_ok_sigma_snd.
Print Assumptions Loquat.CartesianPiSigma.ComPiSigmaTyping.com_sigma_parts.
Print Assumptions Loquat.CartesianPiSigma.ComPiSigmaTyping.has_ty_com_sigma.
Print Assumptions Loquat.CartesianPiSigma.ComPiSigmaTyping.kan_ok_pi_body.
Print Assumptions Loquat.CartesianPiSigma.ComPiSigmaTyping.has_ty_pi_body.
Print Assumptions Loquat.CartesianPiSigma.ComPiSigmaTyping.has_ty_com_pi.
Print Assumptions Loquat.CartesianPiSigma.ComPiSigmaSteps.kan_ok_ren.
Print Assumptions Loquat.CartesianPiSigma.ComPiSigmaSteps.kan_ok_pi_app.
Print Assumptions Loquat.CartesianPiSigma.ComPiSigmaSteps.com_pi_app.
Print Assumptions Loquat.CartesianPiSigma.ComPiSigmaSteps.com_sigma_fst.
Print Assumptions Loquat.CartesianPiSigma.ComPiSigmaSteps.com_sigma_snd.
Print Assumptions Loquat.CartesianPiSigma.OpenKan.com_bool_nf.
Print Assumptions Loquat.CartesianPiSigma.OpenKan.kan_comp_bool.
Print Assumptions Loquat.CartesianPiSigma.OpenKanPath.com_path_tube_ocomp.
Print Assumptions Loquat.CartesianPiSigma.OpenKanPath.kan_comp_path.
Print Assumptions Loquat.CartesianPiSigma.OpenKanSigma.ocomp_fill.
Print Assumptions Loquat.CartesianPiSigma.OpenKanSigma.com_sigma_ocomp.
Print Assumptions Loquat.CartesianPiSigma.OpenKanSigma.kan_comp_sigma.
Print Assumptions Loquat.CartesianPiSigma.OpenKanPi.ocomp_coe.
Print Assumptions Loquat.CartesianPiSigma.OpenKanPi.com_pi_app_ocomp.
Print Assumptions Loquat.CartesianPiSigma.OpenKanPi.kan_comp_pi.
Print Assumptions Loquat.CartesianPiSigma.OpenKanPi.ocomp_com.
Print Assumptions Loquat.CartesianPiSigma.TypingInversion.ty_eq_dim.
Print Assumptions Loquat.CartesianPiSigma.TypingInversion.tm_eq_dim.
Print Assumptions Loquat.CartesianPiSigma.TypingInversion.if_inv.
Print Assumptions Loquat.CartesianPiSigma.TypingInversion.com_inv.
Print Assumptions Loquat.CartesianPiSigma.TypingInversion.split_inv.
Print Assumptions Loquat.CartesianPiSigma.TypingInversion.wf_ty_binder.
Print Assumptions Loquat.CartesianPiSigma.TypingInversion.has_ty_binder.
Print Assumptions Loquat.CartesianPiSigma.Presupposition.judg_wf_ctx.
Print Assumptions Loquat.CartesianPiSigma.Presupposition.judg_presup.
Print Assumptions Loquat.CartesianPiSigma.Presupposition.has_ty_wf_ty.
Print Assumptions Loquat.CartesianPiSigma.Presupposition.ty_eq_wf_ty.
Print Assumptions Loquat.CartesianPiSigma.Presupposition.tm_eq_has_ty.
Print Assumptions Loquat.CartesianPiSigma.OpenTypeConv.ocompfam_conv.
Print Assumptions Loquat.CartesianPiSigma.OpenTypeConv.ocompty_conv.
Print Assumptions Loquat.CartesianPiSigma.OpenInstances.ocompfam_inst.
Print Assumptions Loquat.CartesianPiSigma.OpenIntro.ocomp_pair.
Print Assumptions Loquat.CartesianPiSigma.OpenIntro.ocomp_plam.
Print Assumptions Loquat.CartesianPiSigma.OpenFundamental.fundamental_open.
Print Assumptions Loquat.CartesianPiSigma.Normalization.osub_id.
Print Assumptions Loquat.CartesianPiSigma.Normalization.has_ty_ocomp.
Print Assumptions Loquat.CartesianPiSigma.Normalization.wf_ty_ocompty.
Print Assumptions Loquat.CartesianPiSigma.Normalization.normalization.
Print Assumptions Loquat.CartesianPiSigma.Normalization.normalization_ty.
Print Assumptions Loquat.CartesianPiSigma.Normalization.normalization_inst.
Print Assumptions Loquat.CartesianPiSigma.NormalTrees.face_nf.
Print Assumptions Loquat.CartesianPiSigma.NormalTrees.face_nf_ty.
Print Assumptions Loquat.CartesianPiSigma.NormalTrees.branches_build.
Print Assumptions Loquat.CartesianPiSigma.NormalTrees.tree_build.
Print Assumptions Loquat.CartesianPiSigma.NormalTrees.normalization_hyp.
Print Assumptions Loquat.CartesianPiSigma.NormalTrees.normalization_hyp_split.
Print Assumptions Loquat.CartesianPiSigma.ClosedComputability.ccompn_fuel.
Print Assumptions Loquat.CartesianPiSigma.ClosedTypes.ccomptyn_fuel.
Print Assumptions Loquat.CartesianPiSigma.ClosedComputability.bool_const_unique.
Print Assumptions Loquat.CartesianPiSigma.ClosedComputability.ccomp_dsubst.
Print Assumptions Loquat.CartesianPiSigma.ClosedTypes.ccompty_dsubst.
Print Assumptions Loquat.CartesianPiSigma.ClosedConversion.ccomp_conv.
Print Assumptions Loquat.CartesianPiSigma.ClosedConversion.ccomp_tm_eq.
Print Assumptions Loquat.CartesianPiSigma.ClosedConversion.ccompty_conv.
Print Assumptions Loquat.CartesianPiSigma.Restriction.tm_eq_of_instances.
Print Assumptions Loquat.CartesianPiSigma.ClosedKan.ckan_comp_bool.
Print Assumptions Loquat.CartesianPiSigma.ClosedKanPath.ckan_comp_path.
Print Assumptions Loquat.CartesianPiSigma.ClosedKanSigma.ckan_comp_sigma.
Print Assumptions Loquat.CartesianPiSigma.ClosedKanPi.ckan_comp_pi.
Print Assumptions Loquat.CartesianPiSigma.ClosedKanPi.ccomp_com.
Print Assumptions Loquat.CartesianPiSigma.ClosedSubst.ccompfam_inst.
Print Assumptions Loquat.CartesianPiSigma.ClosedIntro.ccomp_if.
Print Assumptions Loquat.CartesianPiSigma.ClosedIntro.ccomp_pair.
Print Assumptions Loquat.CartesianPiSigma.ClosedIntro.ccomp_plam.
Print Assumptions Loquat.CartesianPiSigma.ClosedFundamental.fundamental_closed.
Print Assumptions Loquat.CartesianPiSigma.ClosedFundamental.ccomp_closed.
Print Assumptions Loquat.CartesianPiSigma.Canonicity.canonicity.
Print Assumptions Loquat.CartesianPiSigma.Canonicity.canonicity_disj.
Print Assumptions Loquat.CartesianPiSigma.Canonicity.no_path_true_false.
Print Assumptions Loquat.CartesianPiSigma.Fuel.fuel_mono.
Print Assumptions Loquat.CartesianPiSigma.Fuel.norm_fuel_irrel.
Print Assumptions Loquat.CartesianPiSigma.Fuel.normty_fuel_irrel.
Print Assumptions Loquat.CartesianPiSigma.ReadingLaws.eval_ext.
Print Assumptions Loquat.CartesianPiSigma.ReadingLaws.readback_ext.
Print Assumptions Loquat.CartesianPiSigma.ReadingLaws.readback_ty_ext.
Print Assumptions Loquat.CartesianPiSigma.EvalRen.eval_rd_ren.
Print Assumptions Loquat.CartesianPiSigma.EvalRen.readback_vren.
Print Assumptions Loquat.CartesianPiSigma.EvalRen.readback_ty_renv.
Print Assumptions Loquat.CartesianPiSigma.EvalStageExt.eval_vrel.
Print Assumptions Loquat.CartesianPiSigma.EvalStageExt.env_erel.
Print Assumptions Loquat.CartesianPiSigma.EvalStage.eval_nat.
Print Assumptions Loquat.CartesianPiSigma.EvalStage.eval_stage.
Print Assumptions Loquat.CartesianPiSigma.EvalSimilar.eval_sim.
Print Assumptions Loquat.CartesianPiSigma.EvalSimilar.eval_ren_sim.
Print Assumptions Loquat.CartesianPiSigma.EvalSimilar.eval_dsubst_sim.
Print Assumptions Loquat.CartesianPiSigma.EvalSimilar.readback_sim.
Print Assumptions Loquat.CartesianPiSigma.EvalSimilar.readback_ty_ren.
Print Assumptions Loquat.CartesianPiSigma.EvalSimilar.readback_ty_dsubst.
Print Assumptions Loquat.CartesianPiSigma.Computations.cmono_eval.
Print Assumptions Loquat.CartesianPiSigma.Computations.cmono_app.
Print Assumptions Loquat.CartesianPiSigma.Computations.cle_eval.
Print Assumptions Loquat.CartesianPiSigma.Computations.cle_app.
Print Assumptions Loquat.CartesianPiSigma.Computations.readback_cle.
Print Assumptions Loquat.CartesianPiSigma.Computations.readback_ty_cle.
Print Assumptions Loquat.CartesianPiSigma.Computations.readback_comp_unique.
Print Assumptions Loquat.CartesianPiSigma.NbePerLaws.cteq_laws_hold.
Print Assumptions Loquat.CartesianPiSigma.NbePerLaws.cteq_claws.
Print Assumptions Loquat.CartesianPiSigma.NbePerLaws.cteq_sym.
Print Assumptions Loquat.CartesianPiSigma.NbePerLaws.cteq_trans.
Print Assumptions Loquat.CartesianPiSigma.NbeCtx.cper_sym.
Print Assumptions Loquat.CartesianPiSigma.NbeCtx.cper_trans.
Print Assumptions Loquat.CartesianPiSigma.NbeCtx.cper_teq.
Print Assumptions Loquat.CartesianPiSigma.NbeCtx.cenv_per_sym.
Print Assumptions Loquat.CartesianPiSigma.NbeCtx.cenv_per_trans.
Print Assumptions Loquat.CartesianPiSigma.NbePerExt.cper_cteq_ext.
Print Assumptions Loquat.CartesianPiSigma.NbePerExt.cper_ext.
Print Assumptions Loquat.CartesianPiSigma.NbePerExt.cteq_ext.
Print Assumptions Loquat.CartesianPiSigma.NbePerShift.cper_shift.
Print Assumptions Loquat.CartesianPiSigma.NbePerRen.cper_ren.
Print Assumptions Loquat.CartesianPiSigma.NbeCofinal.cper_cteq_cle.
Print Assumptions Loquat.CartesianPiSigma.NbeCofinal.cper_cle.
Print Assumptions Loquat.CartesianPiSigma.NbeCofinal.cteq_cle.
Print Assumptions Loquat.CartesianPiSigma.NbePerShift.cteq_shift.
Print Assumptions Loquat.CartesianPiSigma.NbeGlueBool.crefl_bool.
Print Assumptions Loquat.CartesianPiSigma.NbeGlueBool.cglue_bool.
Print Assumptions Loquat.CartesianPiSigma.NbeGlueBool.crb_bool.
Print Assumptions Loquat.CartesianPiSigma.NbeGlueBool.cdef_bool.
Print Assumptions Loquat.CartesianPiSigma.NbeGlueSigma.crefl_sigma.
Print Assumptions Loquat.CartesianPiSigma.NbeGlueSigma.cglue_sigma.
Print Assumptions Loquat.CartesianPiSigma.NbeGlueSigma.crb_sigma.
Print Assumptions Loquat.CartesianPiSigma.NbeGlueSigma.cdef_sigma.
Print Assumptions Loquat.CartesianPiSigma.NbeGluePi.cvar_rel.
Print Assumptions Loquat.CartesianPiSigma.NbeGluePi.crefl_pi.
Print Assumptions Loquat.CartesianPiSigma.NbeGluePi.cglue_pi.
Print Assumptions Loquat.CartesianPiSigma.NbeGluePi.crb_pi.
Print Assumptions Loquat.CartesianPiSigma.NbeGluePi.cdef_pi.
Print Assumptions Loquat.CartesianPiSigma.NbeNePath.cend.
Print Assumptions Loquat.CartesianPiSigma.NbeGluePath.crefl_path.
Print Assumptions Loquat.CartesianPiSigma.NbeGluePath.cglue_path.
Print Assumptions Loquat.CartesianPiSigma.NbeGluePath.crb_path.
Print Assumptions Loquat.CartesianPiSigma.NbeGluePath.cdef_path.
Print Assumptions Loquat.CartesianPiSigma.NbeReify.creify.
Print Assumptions Loquat.CartesianPiSigma.NbeReify.crbty_rel.
Print Assumptions Loquat.CartesianPiSigma.NbeSemJudg.cenv_per_env.
Print Assumptions Loquat.CartesianPiSigma.NbeSemJudg.csem_complete.
Print Assumptions Loquat.CartesianPiSigma.NbeSemJudg.csem_complete_ty.
Print Assumptions Loquat.CartesianPiSigma.NbeSemForm.csem_ctx_cons.
Print Assumptions Loquat.CartesianPiSigma.NbeSemForm.csem_true.
Print Assumptions Loquat.CartesianPiSigma.NbeSemForm.csem_false.
Print Assumptions Loquat.CartesianPiSigma.NbeSemForm.csem_ty_pi.
Print Assumptions Loquat.CartesianPiSigma.NbeSemForm.csem_ty_sigma.
Print Assumptions Loquat.CartesianPiSigma.NbeSemForm.csem_ty_absurd.
Print Assumptions Loquat.CartesianPiSigma.NbeSemForm.csem_tm_absurd.
Print Assumptions Loquat.CartesianPiSigma.NbeSemForm.csem_ty_split.
Print Assumptions Loquat.CartesianPiSigma.NbeSemForm.csem_tm_split.
Print Assumptions Loquat.CartesianPiSigma.NbeSim.cper_cteq_sim.
Print Assumptions Loquat.CartesianPiSigma.NbeSubst.csub_per_sym.
Print Assumptions Loquat.CartesianPiSigma.NbeSubst.csub_per_trans.
Print Assumptions Loquat.CartesianPiSigma.NbeSemVar.csem_var.
Print Assumptions Loquat.CartesianPiSigma.NbeSemIf.csem_if.
Print Assumptions Loquat.CartesianPiSigma.NbeSemIf.csem_if_true.
Print Assumptions Loquat.CartesianPiSigma.NbeSemIf.csem_if_false.
Print Assumptions Loquat.CartesianPiSigma.NbeBeta.ccof_eval_beta.
Print Assumptions Loquat.CartesianPiSigma.NbeSemPi.csem_lam.
Print Assumptions Loquat.CartesianPiSigma.NbeSemPi.csem_app.
Print Assumptions Loquat.CartesianPiSigma.NbeSemPi.csem_app_beta.
Print Assumptions Loquat.CartesianPiSigma.NbeSemPi.csem_lam_eta.
Print Assumptions Loquat.CartesianPiSigma.NbeSemSigma.csem_pair.
Print Assumptions Loquat.CartesianPiSigma.NbeSemSigma.csem_fst.
Print Assumptions Loquat.CartesianPiSigma.NbeSemSigma.csem_snd.
Print Assumptions Loquat.CartesianPiSigma.NbeSemSigma.csem_fst_beta.
Print Assumptions Loquat.CartesianPiSigma.NbeSemSigma.csem_snd_beta.
Print Assumptions Loquat.CartesianPiSigma.NbeSemSigma.csem_pair_eta.

From Loquat.CartesianPiSigma Require NbeFundamental NbeCompleteness.

Print Assumptions Loquat.CartesianPiSigma.NbeFundamental.cfundamental.
Print Assumptions Loquat.CartesianPiSigma.NbeCompleteness.nbe_complete.
Print Assumptions Loquat.CartesianPiSigma.NbeCompleteness.nbe_norm.
Print Assumptions Loquat.CartesianPiSigma.NbeCompleteness.nbe_complete_ty.
Print Assumptions Loquat.CartesianPiSigma.NbeCompleteness.nbe_norm_ty.

From Loquat.CartesianPiSigma Require ConsistencyNbe.

Print Assumptions Loquat.CartesianPiSigma.ConsistencyNbe.consistency_nbe.

From Loquat.CartesianPiSigma Require Gluing GluingConv GluingRenaming GluingTypes
  GluingReflection.

Print Assumptions Loquat.CartesianPiSigma.Gluing.rglue_le.
Print Assumptions Loquat.CartesianPiSigma.Gluing.glue_dsubst.
Print Assumptions Loquat.CartesianPiSigma.Gluing.rglue_bot.
Print Assumptions Loquat.CartesianPiSigma.GluingConv.rglue_conv.
Print Assumptions Loquat.CartesianPiSigma.GluingConv.rglue_tm_eq.
Print Assumptions Loquat.CartesianPiSigma.GluingRenaming.rglue_ren.
Print Assumptions Loquat.CartesianPiSigma.GluingTypes.rglue_ty_ext.
Print Assumptions Loquat.CartesianPiSigma.GluingTypes.glue_ty_dsubst.
Print Assumptions Loquat.CartesianPiSigma.GluingReflection.glue_reflect_reify.

From Loquat.CartesianPiSigma Require GluingFundamental.

Print Assumptions Loquat.CartesianPiSigma.GluingCom.glued_com_rule_all.
Print Assumptions Loquat.CartesianPiSigma.GluingFundamental.glue_fundamental.
Print Assumptions Loquat.CartesianPiSigma.GluingFundamental.glued_wf_ty_of.
Print Assumptions Loquat.CartesianPiSigma.GluingFundamental.glued_has_ty_of.

From Loquat.CartesianPiSigma Require Decision.

Print Assumptions Loquat.CartesianPiSigma.Decision.glue_env_env.
Print Assumptions Loquat.CartesianPiSigma.Decision.norm_sound.
Print Assumptions Loquat.CartesianPiSigma.Decision.normty_sound.
Print Assumptions Loquat.CartesianPiSigma.Decision.tm_eq_norm.
Print Assumptions Loquat.CartesianPiSigma.Decision.ty_eq_normty.
Print Assumptions Loquat.CartesianPiSigma.Decision.tm_eq_dec.
Print Assumptions Loquat.CartesianPiSigma.Decision.ty_eq_dec.

From Loquat.CartesianPiSigma Require FaceDecision.

Print Assumptions Loquat.CartesianPiSigma.FaceDecision.tm_eq_on_faces.
Print Assumptions Loquat.CartesianPiSigma.FaceDecision.ty_eq_on_faces.
Print Assumptions Loquat.CartesianPiSigma.FaceDecision.tm_eq_hyp_dec.
Print Assumptions Loquat.CartesianPiSigma.FaceDecision.ty_eq_hyp_dec.

From Loquat.CartesianPiSigma Require CheckerDecision.

Print Assumptions Loquat.CartesianPiSigma.CheckerDecision.wf_ctx_dec.
Print Assumptions Loquat.CartesianPiSigma.CheckerDecision.wf_ty_dec.
Print Assumptions Loquat.CartesianPiSigma.CheckerDecision.has_ty_dec.
Print Assumptions Loquat.CartesianPiSigma.CheckerDecision.infer_dec.
Print Assumptions Loquat.CartesianPiSigma.CheckerDecision.typable_dec.

From Loquat.CartesianGlue Require CofStability DimStability Renaming
  Substitution DimConv SubjectReduction EquivTyping Injectivity
  TypingInversion ComPathTyping ComPiSigmaTyping ComGlueTyping OpenKanPi
  OpenGlueRules OpenIntro OpenFiber OpenWeakGlue OpenKanGlue Restriction
  PathInversion GlueTyping Presupposition OpenInstances OpenTypeEq
  OpenTypeEqGlue OpenTerms OpenTermsGlue OpenFundamental Normalization
  NormalTrees ModelPer ModelKripke ModelCom ModelComPi ModelComSigma
  ModelComPath.

Print Assumptions Loquat.CartesianGlue.CofStability.judg_cof_le.
Print Assumptions Loquat.CartesianGlue.CofStability.has_ty_cof_cut.
Print Assumptions Loquat.CartesianGlue.DimStability.judg_dsubst.
Print Assumptions Loquat.CartesianGlue.DimStability.has_ty_dsubst1.
Print Assumptions Loquat.CartesianGlue.Renaming.judg_ren.
Print Assumptions Loquat.CartesianGlue.Renaming.has_ty_weaken.
Print Assumptions Loquat.CartesianGlue.Substitution.judg_subst.
Print Assumptions Loquat.CartesianGlue.Substitution.has_ty_subst1.
Print Assumptions Loquat.CartesianGlue.DimConv.judg_dsubst_conv.
Print Assumptions Loquat.CartesianGlue.SubjectReduction.red_tm_eq.
Print Assumptions Loquat.CartesianGlue.SubjectReduction.reds_tm_eq.
Print Assumptions Loquat.CartesianGlue.SubjectReduction.red_det.
Print Assumptions Loquat.CartesianGlue.EquivTyping.equiv_eq.
Print Assumptions Loquat.CartesianGlue.Injectivity.ty_eq_inv.
Print Assumptions Loquat.CartesianGlue.Injectivity.pi_eq_inv.
Print Assumptions Loquat.CartesianGlue.Injectivity.sigma_eq_inv.
Print Assumptions Loquat.CartesianGlue.Injectivity.path_eq_inv.
Print Assumptions Loquat.CartesianGlue.Injectivity.glue_eq_inv.
Print Assumptions Loquat.CartesianGlue.TypingInversion.ty_eq_dim.
Print Assumptions Loquat.CartesianGlue.TypingInversion.tm_eq_dim.
Print Assumptions Loquat.CartesianGlue.ComPathTyping.has_ty_com_path.
Print Assumptions Loquat.CartesianGlue.ComPiSigmaTyping.has_ty_com_sigma.
Print Assumptions Loquat.CartesianGlue.ComPiSigmaTyping.has_ty_com_pi.
Print Assumptions Loquat.CartesianGlue.ComGlueTyping.has_ty_com_glue.
Print Assumptions Loquat.CartesianGlue.OpenKan.kan_comp_bool.
Print Assumptions Loquat.CartesianGlue.OpenKanPath.kan_comp_path.
Print Assumptions Loquat.CartesianGlue.OpenKanSigma.kan_comp_sigma.
Print Assumptions Loquat.CartesianGlue.OpenKanPi.kan_comp_pi.
Print Assumptions Loquat.CartesianGlue.OpenGlueRules.ocomp_unglue_any.
Print Assumptions Loquat.CartesianGlue.OpenGlueRules.ocomp_glue_intro.
Print Assumptions Loquat.CartesianGlue.OpenKanSigma.kan_comp_sigma_parts.
Print Assumptions Loquat.CartesianGlue.OpenIntro.ocomp_pair.
Print Assumptions Loquat.CartesianGlue.OpenIntro.ocomp_plam.
Print Assumptions Loquat.CartesianGlue.OpenFiber.ocompty_hfiber.
Print Assumptions Loquat.CartesianGlue.OpenFiber.kan_comp_hfiber.
Print Assumptions Loquat.CartesianGlue.OpenFiber.ocomp_contr_extend.
Print Assumptions Loquat.CartesianGlue.OpenFiber.ocomp_glue_to_fiber.
Print Assumptions Loquat.CartesianGlue.OpenWeakGlue.ocomp_wglue.
Print Assumptions Loquat.CartesianGlue.OpenWeakGlue.ocomp_icom_glue.
Print Assumptions Loquat.CartesianGlue.OpenKanGlue.kan_comp_glue.
Print Assumptions Loquat.CartesianGlue.OpenKanGlue.ocomp_com.
Print Assumptions Loquat.CartesianGlue.Restriction.ty_eq_of_instances.
Print Assumptions Loquat.CartesianGlue.Restriction.tm_eq_of_instances.
Print Assumptions Loquat.CartesianGlue.PathInversion.path_eq_inv_any.
Print Assumptions Loquat.CartesianGlue.GlueTyping.glue_inv.
Print Assumptions Loquat.CartesianGlue.Presupposition.judg_presup.
Print Assumptions Loquat.CartesianGlue.Presupposition.has_ty_wf_ty.
Print Assumptions Loquat.CartesianGlue.Presupposition.ty_eq_wf_ty.
Print Assumptions Loquat.CartesianGlue.Presupposition.tm_eq_has_ty.
Print Assumptions Loquat.CartesianGlue.OpenInstances.ocompfam_inst.
Print Assumptions Loquat.CartesianGlue.OpenTypeEq.ofund_ty_binder.
Print Assumptions Loquat.CartesianGlue.OpenTypeEq.ofund_ty_pi_eq.
Print Assumptions Loquat.CartesianGlue.OpenTypeEq.ofund_ty_sigma_eq.
Print Assumptions Loquat.CartesianGlue.OpenTypeEqGlue.ofund_ty_path_eq.
Print Assumptions Loquat.CartesianGlue.OpenTypeEqGlue.ofund_ty_glue_eq.
Print Assumptions Loquat.CartesianGlue.OpenTypeEqGlue.ofund_ty_glue_face.
Print Assumptions Loquat.CartesianGlue.OpenTerms.ofund_tm_eq.
Print Assumptions Loquat.CartesianGlue.OpenTermsGlue.ofund_ty_glue.
Print Assumptions Loquat.CartesianGlue.OpenTermsGlue.ofund_tm_glue.
Print Assumptions Loquat.CartesianGlue.OpenTermsGlue.ofund_tm_unglue.
Print Assumptions Loquat.CartesianGlue.OpenFundamental.fundamental_open.
Print Assumptions Loquat.CartesianGlue.Normalization.osub_id.
Print Assumptions Loquat.CartesianGlue.Normalization.has_ty_ocomp.
Print Assumptions Loquat.CartesianGlue.Normalization.wf_ty_ocompty.
Print Assumptions Loquat.CartesianGlue.Normalization.normalization.
Print Assumptions Loquat.CartesianGlue.Normalization.normalization_ty.
Print Assumptions Loquat.CartesianGlue.Normalization.normalization_inst.
Print Assumptions Loquat.CartesianGlue.NormalTrees.face_nf.
Print Assumptions Loquat.CartesianGlue.NormalTrees.face_nf_ty.
Print Assumptions Loquat.CartesianGlue.NormalTrees.branches_build.
Print Assumptions Loquat.CartesianGlue.NormalTrees.tree_build.
Print Assumptions Loquat.CartesianGlue.NormalTrees.normalization_hyp.
Print Assumptions Loquat.CartesianGlue.NormalTrees.normalization_hyp_split.
Print Assumptions Loquat.CartesianGlue.ModelReduction.whstep_det.
Print Assumptions Loquat.CartesianGlue.ModelExpand.sty_whstep.
Print Assumptions Loquat.CartesianGlue.ModelPerFaces.teq_face_r_any.
Print Assumptions Loquat.CartesianGlue.ModelPer.core_all.
Print Assumptions Loquat.CartesianGlue.ModelKripke.kcore_all.
Print Assumptions Loquat.CartesianGlue.ModelCom.com_ksty.
Print Assumptions Loquat.CartesianGlue.ModelComPi.com_ok_pi.
Print Assumptions Loquat.CartesianGlue.ModelComSigma.com_ok_sigma.
Print Assumptions Loquat.CartesianGlue.ModelComPath.com_ok_path.

From Loquat.CartesianGlue Require NbeFundamental NbeCompleteness.

Print Assumptions Loquat.CartesianGlue.NbeFundamental.cfundamental.
Print Assumptions Loquat.CartesianGlue.NbeCompleteness.nbe_complete.
Print Assumptions Loquat.CartesianGlue.NbeCompleteness.nbe_norm.
Print Assumptions Loquat.CartesianGlue.NbeCompleteness.nbe_complete_ty.
Print Assumptions Loquat.CartesianGlue.NbeCompleteness.nbe_norm_ty.

From Loquat.CartesianGlue Require Consistency.

Print Assumptions Loquat.CartesianGlue.Consistency.consistency.

From Loquat.CartesianGlue Require FaceDecision.

Print Assumptions Loquat.CartesianGlue.FaceDecision.tm_eq_on_faces.
Print Assumptions Loquat.CartesianGlue.FaceDecision.ty_eq_on_faces.
Print Assumptions Loquat.CartesianGlue.FaceDecision.tm_eq_hyp_dec.
Print Assumptions Loquat.CartesianGlue.FaceDecision.ty_eq_hyp_dec.

From Loquat.CartesianGlue Require Inversion.

Print Assumptions Loquat.CartesianGlue.Inversion.has_ty_inv.
Print Assumptions Loquat.CartesianGlue.Inversion.pi_inj.
Print Assumptions Loquat.CartesianGlue.Inversion.sigma_inj.
Print Assumptions Loquat.CartesianGlue.Inversion.lam_inv.
Print Assumptions Loquat.CartesianGlue.Inversion.pair_inv.
Print Assumptions Loquat.CartesianGlue.Inversion.plam_inv.

From Loquat.CartesianGlue Require Representatives.

Print Assumptions Loquat.CartesianGlue.Representatives.erase_dsubst_all.
Print Assumptions Loquat.CartesianGlue.Representatives.erase_ren_all.
Print Assumptions Loquat.CartesianGlue.Representatives.sys_ok_glue.
Print Assumptions Loquat.CartesianGlue.Representatives.sys_ok_tube.
Print Assumptions Loquat.CartesianGlue.Representatives.split_entry_ty.
Print Assumptions Loquat.CartesianGlue.Representatives.split_eq.

From Loquat.CartesianGlue Require Uniqueness.

Print Assumptions Loquat.CartesianGlue.Uniqueness.rep_unique_all.
Print Assumptions Loquat.CartesianGlue.Uniqueness.rep_ne_unique.
Print Assumptions Loquat.CartesianGlue.Uniqueness.rep_nf_unique.
Print Assumptions Loquat.CartesianGlue.Uniqueness.rep_ty_unique.

From Loquat.CartesianGlue Require Gluing.

Print Assumptions Loquat.CartesianGlue.Gluing.rglued_skel.
Print Assumptions Loquat.CartesianGlue.Gluing.rglued_le.
Print Assumptions Loquat.CartesianGlue.Gluing.glued_dsubst.
Print Assumptions Loquat.CartesianGlue.Gluing.rglued_bot.
Print Assumptions Loquat.CartesianGlue.Gluing.glued_bot.

From Loquat.CartesianGlue Require GluingConv.

Print Assumptions Loquat.CartesianGlue.GluingConv.rglued_conv_tm_eq.
Print Assumptions Loquat.CartesianGlue.GluingConv.rglued_conv.
Print Assumptions Loquat.CartesianGlue.GluingConv.glued_conv.
Print Assumptions Loquat.CartesianGlue.GluingConv.rglued_tm_eq.
Print Assumptions Loquat.CartesianGlue.GluingConv.glued_tm_eq.

From Loquat.CartesianGlue Require GluingRenaming.

Print Assumptions Loquat.CartesianGlue.GluingRenaming.rep_ren_all.
Print Assumptions Loquat.CartesianGlue.GluingRenaming.rglued_ren.
Print Assumptions Loquat.CartesianGlue.GluingRenaming.glued_ren.
Print Assumptions Loquat.CartesianGlue.GluingRenaming.rglued_app.

From Loquat.CartesianGlue Require GluingTypes.

Print Assumptions Loquat.CartesianGlue.GluingTypes.rglued_ty_ext.
Print Assumptions Loquat.CartesianGlue.GluingTypes.glued_ty_dsubst.

From Loquat.CartesianGlue Require GluingTypeParts.

Print Assumptions Loquat.CartesianGlue.GluingTypeParts.glued_ty_part.
Print Assumptions Loquat.CartesianGlue.GluingTypeParts.glued_ty_equiv.

From Loquat.CartesianGlue Require TypeDecision.

Print Assumptions Loquat.CartesianGlue.TypeDecision.ty_eq_dec_of.
Print Assumptions Loquat.CartesianGlue.TypeDecision.ty_eq_hyp_dec_of.

From Loquat.CartesianGlue Require Plain.

Print Assumptions Loquat.CartesianGlue.Plain.plain_dsubst_all.
Print Assumptions Loquat.CartesianGlue.Plain.plain_ren_all.
Print Assumptions Loquat.CartesianGlue.Plain.plain_subst_all.

From Loquat.CartesianGlue Require NfOfInv NfOfCtx SysFaces NfOfUnique NfOfRen.

Print Assumptions Loquat.CartesianGlue.NfOf.nf_of_typed_all.
Print Assumptions Loquat.CartesianGlue.NfOfInv.ne_of_inv.
Print Assumptions Loquat.CartesianGlue.NfOfInv.nf_of_inv.
Print Assumptions Loquat.CartesianGlue.NfOfInv.nfty_of_inv.
Print Assumptions Loquat.CartesianGlue.NfOfCtx.nf_of_ctx_all.
Print Assumptions Loquat.CartesianGlue.SysFaces.tm_eq_faces.
Print Assumptions Loquat.CartesianGlue.NfOfUnique.nf_of_unique_all.
Print Assumptions Loquat.CartesianGlue.NfOfRen.nf_of_ren_all.

From Loquat.CartesianGlue Require GluingReflection.

Print Assumptions Loquat.CartesianGlue.GluingReflectionLaws.rglued_ty_bot.
Print Assumptions Loquat.CartesianGlue.GluingReflection.glued_reflect_reify.
Print Assumptions Loquat.CartesianGlue.GluingReflection.glued_reflect_var.

From Loquat.CartesianGlue Require GluingReifyTy.

Print Assumptions Loquat.CartesianGlue.GluingReifyTy.glued_reify_ty.

From Loquat.CartesianGlue Require GluingSemantic.

Print Assumptions Loquat.CartesianGlue.GluingEnv.glued_env_dsubst.
Print Assumptions Loquat.CartesianGlue.GluingEnv.glued_env_ren.
Print Assumptions Loquat.CartesianGlue.GluingEnv.glued_env_cons.
Print Assumptions Loquat.CartesianGlue.GluingSemantic.glued_has_ty_unfold.
Print Assumptions Loquat.CartesianGlue.GluingSemantic.glued_T_var.
Print Assumptions Loquat.CartesianGlue.GluingSemantic.glued_T_true.
Print Assumptions Loquat.CartesianGlue.GluingSemantic.glued_T_false.
Print Assumptions Loquat.CartesianGlue.GluingSemantic.glued_T_conv.

From Loquat.CartesianGlue Require GluingPiSigma.

Print Assumptions Loquat.CartesianGlue.GluingPiSigma.glued_W_pi.
Print Assumptions Loquat.CartesianGlue.GluingPiSigma.glued_W_sigma.
Print Assumptions Loquat.CartesianGlue.GluingPiSigma.glued_T_lam.
Print Assumptions Loquat.CartesianGlue.GluingPiSigma.glued_T_app.
Print Assumptions Loquat.CartesianGlue.GluingPiSigma.glued_T_pair.
Print Assumptions Loquat.CartesianGlue.GluingPiSigma.glued_T_fst.
Print Assumptions Loquat.CartesianGlue.GluingPiSigma.glued_T_snd.

From Loquat.CartesianGlue Require GluingPaths GluingCof.

Print Assumptions Loquat.CartesianGlue.GluingPaths.glued_W_path.
Print Assumptions Loquat.CartesianGlue.GluingPaths.glued_T_plam.
Print Assumptions Loquat.CartesianGlue.GluingPaths.glued_T_papp.
Print Assumptions Loquat.CartesianGlue.GluingCof.glued_T_abort.
Print Assumptions Loquat.CartesianGlue.GluingCof.glued_T_split.

From Loquat.CartesianGlue Require GluingIf.

Print Assumptions Loquat.CartesianGlue.GluingIf.nf_of_bool_ne.
Print Assumptions Loquat.CartesianGlue.GluingIf.nf_of_bool_const.
Print Assumptions Loquat.CartesianGlue.GluingIf.glued_env_motive.
Print Assumptions Loquat.CartesianGlue.GluingIf.glued_T_if.

From Loquat.CartesianGlue Require GluingGlue.

Print Assumptions Loquat.CartesianGlue.GluingGlue.glued_glue_face.
Print Assumptions Loquat.CartesianGlue.GluingGlue.glued_T_glue.
Print Assumptions Loquat.CartesianGlue.GluingGlue.glued_T_unglue.

From Loquat.CartesianGlue Require GluingGlueType.

Print Assumptions Loquat.CartesianGlue.GluingGlueType.glued_W_glue.

From Loquat.CartesianGlue Require GluingSubst.

Print Assumptions Loquat.CartesianGlue.GluingSim.rglued_sim.
Print Assumptions Loquat.CartesianGlue.GluingSim.glued_has_ty_dsubst.
Print Assumptions Loquat.CartesianGlue.GluingSim.glued_has_ty_ren.
Print Assumptions Loquat.CartesianGlue.GluingSubst.glued_subst_kripke.
Print Assumptions Loquat.CartesianGlue.GluingSubst.glued_subst_dlift.

From Loquat.CartesianGlue Require GluingEquiv.

Print Assumptions Loquat.CartesianGlue.GluingEquiv.gw_equiv.

From Loquat.CartesianGlue Require GluingComBool.

Print Assumptions Loquat.CartesianGlue.GluingComBool.rglued_com_bool.
Print Assumptions Loquat.CartesianGlue.GluingComBool.glued_T_com_bool.

From Loquat.CartesianGlue Require GluingValid.

Print Assumptions Loquat.CartesianGlue.GluingValid.gkv_ext.
Print Assumptions Loquat.CartesianGlue.GluingValid.gkv_kripke.
Print Assumptions Loquat.CartesianGlue.GluingValid.gkv_cof_le.
Print Assumptions Loquat.CartesianGlue.GluingValid.gkv_inst.

From Loquat.CartesianGlue Require GluingComPath.

Print Assumptions Loquat.CartesianGlue.GluingComPath.glued_com_rule_bool.
Print Assumptions Loquat.CartesianGlue.GluingComPath.glued_com_rule_path.

From Loquat.CartesianGlue Require GluingComSigma GluingComPi.

Print Assumptions Loquat.CartesianGlue.GluingComSigma.glued_com_rule_sigma_of.
Print Assumptions Loquat.CartesianGlue.GluingComSigma.glued_com_rule_sigma.
Print Assumptions Loquat.CartesianGlue.GluingComPi.glued_com_rule_pi.

From Loquat.CartesianGlue Require GluingFiber GluingComGlue.

Print Assumptions Loquat.CartesianGlue.GluingFiber.glued_contr_extend.
Print Assumptions Loquat.CartesianGlue.GluingFiber.glued_wglue.
Print Assumptions Loquat.CartesianGlue.GluingComGlue.glued_icom_glue.
Print Assumptions Loquat.CartesianGlue.GluingComGlue.glued_com_glue.

From Loquat.CartesianGlue Require GluingComGlueRule.

Print Assumptions Loquat.CartesianGlue.GluingComGlueRule.glued_com_glue_eval.
Print Assumptions Loquat.CartesianGlue.GluingComGlueRule.glued_com_rule_glue_of.

From Loquat.CartesianGlue Require GluingComGlueValid.

Print Assumptions Loquat.CartesianGlue.GluingComGlueValid.glued_com_rule_fiber.
Print Assumptions Loquat.CartesianGlue.GluingComGlueValid.glued_com_rule_glue.

From Loquat.CartesianGlue Require GluingCom.

Print Assumptions Loquat.CartesianGlue.GluingCom.glued_com_rule_all.

From Loquat.CartesianGlue Require GluingFundamental.

Print Assumptions Loquat.CartesianGlue.GluingFundamental.gv_fam.
Print Assumptions Loquat.CartesianGlue.GluingFundamental.glue_fundamental.
Print Assumptions Loquat.CartesianGlue.GluingFundamental.glued_wf_ty_of.
Print Assumptions Loquat.CartesianGlue.GluingFundamental.glued_has_ty_of.

From Loquat.CartesianGlue Require Decision.

Print Assumptions Loquat.CartesianGlue.Decision.glued_env_env.
Print Assumptions Loquat.CartesianGlue.Decision.norm_sound.
Print Assumptions Loquat.CartesianGlue.Decision.normty_sound.
Print Assumptions Loquat.CartesianGlue.Decision.tm_eq_norm.
Print Assumptions Loquat.CartesianGlue.Decision.tm_eq_dec.
Print Assumptions Loquat.CartesianGlue.Decision.ty_eq_dec.
Print Assumptions Loquat.CartesianGlue.Decision.tm_eq_dec_cof.
Print Assumptions Loquat.CartesianGlue.Decision.ty_eq_dec_cof.

From Loquat.CartesianGlue Require CheckerDecision.

Print Assumptions Loquat.CartesianGlue.CheckerDecision.wf_ctx_dec.
Print Assumptions Loquat.CartesianGlue.CheckerDecision.wf_ty_dec.
Print Assumptions Loquat.CartesianGlue.CheckerDecision.has_ty_dec.
Print Assumptions Loquat.CartesianGlue.CheckerDecision.infer_dec.
Print Assumptions Loquat.CartesianGlue.CheckerDecision.typable_dec.

(** * CartesianCircle (C3) *)

From Loquat.CartesianCircle Require CofStability DimStability Renaming
  Substitution DimConv SubjectReduction.

Print Assumptions Loquat.CartesianCircle.CofStability.judg_cof_le.
Print Assumptions Loquat.CartesianCircle.CofStability.has_ty_cof_cut.
Print Assumptions Loquat.CartesianCircle.DimStability.judg_dsubst.
Print Assumptions Loquat.CartesianCircle.DimStability.has_ty_dsubst1.
Print Assumptions Loquat.CartesianCircle.Renaming.judg_ren.
Print Assumptions Loquat.CartesianCircle.Renaming.has_ty_weaken.
Print Assumptions Loquat.CartesianCircle.Substitution.judg_subst.
Print Assumptions Loquat.CartesianCircle.Substitution.has_ty_subst1.
Print Assumptions Loquat.CartesianCircle.DimConv.judg_dsubst_conv.
Print Assumptions Loquat.CartesianCircle.SubjectReduction.red_tm_eq.
Print Assumptions Loquat.CartesianCircle.SubjectReduction.reds_tm_eq.
Print Assumptions Loquat.CartesianCircle.SubjectReduction.red_det.

From Loquat.CartesianCircle Require OpenKan OpenKanGlue OpenS1ind OpenTermsCircle
  OpenFundamental Normalization NormalTrees.

Print Assumptions Loquat.CartesianCircle.OpenKan.kan_comp_s1.
Print Assumptions Loquat.CartesianCircle.OpenKanGlue.ocomp_com.
Print Assumptions Loquat.CartesianCircle.OpenS1ind.s1ind_stage.
Print Assumptions Loquat.CartesianCircle.OpenS1ind.ocomp_s1ind.
Print Assumptions Loquat.CartesianCircle.OpenTermsCircle.ofund_tm_s1ind.
Print Assumptions Loquat.CartesianCircle.OpenFundamental.fundamental_open.
Print Assumptions Loquat.CartesianCircle.Normalization.normalization.
Print Assumptions Loquat.CartesianCircle.Normalization.normalization_ty.
Print Assumptions Loquat.CartesianCircle.Normalization.normalization_inst.
Print Assumptions Loquat.CartesianCircle.NormalTrees.face_nf_ty.
Print Assumptions Loquat.CartesianCircle.NormalTrees.normalization_hyp.
Print Assumptions Loquat.CartesianCircle.NormalTrees.normalization_hyp_split.

From Loquat.CartesianCircle Require Fuel ReadingLaws EvalRen EvalStage EvalSimilar.

Print Assumptions Loquat.CartesianCircle.Fuel.fuel_mono.
Print Assumptions Loquat.CartesianCircle.Fuel.norm_fuel_irrel.
Print Assumptions Loquat.CartesianCircle.Fuel.normty_fuel_irrel.
Print Assumptions Loquat.CartesianCircle.ReadingLaws.eval_ext.
Print Assumptions Loquat.CartesianCircle.ReadingLaws.readback_ext.
Print Assumptions Loquat.CartesianCircle.ReadingLaws.readback_ty_ext.
Print Assumptions Loquat.CartesianCircle.EvalRen.eval_rd_ren.
Print Assumptions Loquat.CartesianCircle.EvalRen.readback_vren.
Print Assumptions Loquat.CartesianCircle.EvalRen.readback_ty_renv.
Print Assumptions Loquat.CartesianCircle.EvalStageExt.eval_vrel.
Print Assumptions Loquat.CartesianCircle.EvalStageExt.env_erel.
Print Assumptions Loquat.CartesianCircle.EvalStage.eval_nat.
Print Assumptions Loquat.CartesianCircle.EvalSimilar.eval_sim.
Print Assumptions Loquat.CartesianCircle.EvalSimilar.readback_sim.

From Loquat.CartesianCircle Require NbePerLaws.

Print Assumptions Loquat.CartesianCircle.NbePerLaws.cteq_laws_hold.

From Loquat.CartesianCircle Require NbeSim NbePerExt.

Print Assumptions Loquat.CartesianCircle.NbeSim.cper_cteq_sim.
Print Assumptions Loquat.CartesianCircle.NbePerExt.cper_cteq_ext.
Print Assumptions Loquat.CartesianCircle.NbePerExt.cper_ext.
Print Assumptions Loquat.CartesianCircle.NbePerExt.cteq_ext.

From Loquat.CartesianCircle Require NbeCofinal NbePerRen.

Print Assumptions Loquat.CartesianCircle.NbeCofinal.cper_cteq_cle.
Print Assumptions Loquat.CartesianCircle.NbeCofinal.cper_cle.
Print Assumptions Loquat.CartesianCircle.NbeCofinal.cteq_cle.
Print Assumptions Loquat.CartesianCircle.NbePerShift.cper_shift.
Print Assumptions Loquat.CartesianCircle.NbePerShift.cteq_shift.
Print Assumptions Loquat.CartesianCircle.NbePerRen.cper_ren.

From Loquat.CartesianCircle Require NbeCtx NbeGlueS1.

Print Assumptions Loquat.CartesianCircle.NbeCtx.cper_sym.
Print Assumptions Loquat.CartesianCircle.NbeCtx.cper_trans.
Print Assumptions Loquat.CartesianCircle.NbeCtx.cper_teq.
Print Assumptions Loquat.CartesianCircle.NbeCtx.cenv_per_sym.
Print Assumptions Loquat.CartesianCircle.NbeCtx.cenv_per_trans.
Print Assumptions Loquat.CartesianCircle.NbeGlueS1.crefl_s1.
Print Assumptions Loquat.CartesianCircle.NbeGlueS1.cglue_s1.
Print Assumptions Loquat.CartesianCircle.NbeGlueS1.crb_s1.
Print Assumptions Loquat.CartesianCircle.NbeGlueS1.cdef_s1.

From Loquat.CartesianCircle Require NbeReify NbeReifyTy.

Print Assumptions Loquat.CartesianCircle.NbeReify.creify.
Print Assumptions Loquat.CartesianCircle.NbeReifyTy.crbty_rel.

From Loquat.CartesianCircle Require NbeFundamental NbeCompleteness.

Print Assumptions Loquat.CartesianCircle.NbeFundamental.cfundamental.
Print Assumptions Loquat.CartesianCircle.NbeCompleteness.nbe_complete.
Print Assumptions Loquat.CartesianCircle.NbeCompleteness.nbe_norm.
Print Assumptions Loquat.CartesianCircle.NbeCompleteness.nbe_complete_ty.
Print Assumptions Loquat.CartesianCircle.NbeCompleteness.nbe_norm_ty.

From Loquat.CartesianCircle Require Consistency.

Print Assumptions Loquat.CartesianCircle.Consistency.consistency.

From Loquat.CartesianCircle Require FaceDecision Inversion TypeDecision.

Print Assumptions Loquat.CartesianCircle.FaceDecision.tm_eq_on_faces.
Print Assumptions Loquat.CartesianCircle.FaceDecision.ty_eq_on_faces.
Print Assumptions Loquat.CartesianCircle.FaceDecision.tm_eq_hyp_dec.
Print Assumptions Loquat.CartesianCircle.FaceDecision.ty_eq_hyp_dec.
Print Assumptions Loquat.CartesianCircle.Inversion.has_ty_inv.
Print Assumptions Loquat.CartesianCircle.Inversion.pi_inj.
Print Assumptions Loquat.CartesianCircle.Inversion.sigma_inj.
Print Assumptions Loquat.CartesianCircle.Inversion.lam_inv.
Print Assumptions Loquat.CartesianCircle.Inversion.pair_inv.
Print Assumptions Loquat.CartesianCircle.Inversion.plam_inv.
Print Assumptions Loquat.CartesianCircle.TypeDecision.ty_eq_dec_of.
Print Assumptions Loquat.CartesianCircle.TypeDecision.ty_eq_hyp_dec_of.

From Loquat.CartesianCircle Require NfOfInv NfOfCtx.

Print Assumptions Loquat.CartesianCircle.NfOf.nf_of_typed_all.
Print Assumptions Loquat.CartesianCircle.NfOfInv.ne_of_inv.
Print Assumptions Loquat.CartesianCircle.NfOfInv.nf_of_inv.
Print Assumptions Loquat.CartesianCircle.NfOfInv.nfty_of_inv.
Print Assumptions Loquat.CartesianCircle.NfOfCtx.nf_of_ctx_all.

From Loquat.CartesianCircle Require SysFaces NfOfUnique.

Print Assumptions Loquat.CartesianCircle.SysFaces.tm_eq_faces.
Print Assumptions Loquat.CartesianCircle.NfOfUnique.nf_of_unique_all.

From Loquat.CartesianCircle Require GluingS1 Gluing GluingConv.

Print Assumptions Loquat.CartesianCircle.GluingS1.gs1_le.
Print Assumptions Loquat.CartesianCircle.Gluing.rglued_skel.
Print Assumptions Loquat.CartesianCircle.Gluing.rglued_le.
Print Assumptions Loquat.CartesianCircle.Gluing.glued_dsubst.
Print Assumptions Loquat.CartesianCircle.Gluing.rglued_bot.
Print Assumptions Loquat.CartesianCircle.Gluing.glued_bot.
Print Assumptions Loquat.CartesianCircle.GluingConv.rglued_conv_tm_eq.
Print Assumptions Loquat.CartesianCircle.GluingConv.rglued_conv.
Print Assumptions Loquat.CartesianCircle.GluingConv.glued_conv.

From Loquat.CartesianCircle Require NfOfRen GluingRenaming GluingTypes GluingTypeParts.

Print Assumptions Loquat.CartesianCircle.NfOfRen.nf_of_ren_all.
Print Assumptions Loquat.CartesianCircle.GluingRenaming.gs1_ren.
Print Assumptions Loquat.CartesianCircle.GluingRenaming.rglued_ren.
Print Assumptions Loquat.CartesianCircle.GluingRenaming.glued_ren.
Print Assumptions Loquat.CartesianCircle.GluingRenaming.rglued_app.
Print Assumptions Loquat.CartesianCircle.GluingTypes.rglued_ty_ext.
Print Assumptions Loquat.CartesianCircle.GluingTypes.glued_ty_dsubst.
Print Assumptions Loquat.CartesianCircle.GluingTypeParts.glued_ty_part.
Print Assumptions Loquat.CartesianCircle.GluingTypeParts.glued_ty_equiv.

From Loquat.CartesianCircle Require GluingReflectionLaws GluingReifyS1 GluingReflection.

Print Assumptions Loquat.CartesianCircle.GluingReflectionLaws.rglued_ty_bot.
Print Assumptions Loquat.CartesianCircle.GluingReflectionLaws.glued_unglue_at.
Print Assumptions Loquat.CartesianCircle.GluingReifyS1.gs1_reify.
Print Assumptions Loquat.CartesianCircle.GluingReflection.glued_reflect_reify.
Print Assumptions Loquat.CartesianCircle.GluingReflection.glued_reflect_var.

From Loquat.CartesianCircle Require GluingEnv GluingSemantic GluingPiSigma GluingPaths GluingCof
  GluingGlue.

Print Assumptions Loquat.CartesianCircle.GluingEnv.glued_env_dsubst.
Print Assumptions Loquat.CartesianCircle.GluingEnv.glued_env_ren.
Print Assumptions Loquat.CartesianCircle.GluingEnv.glued_env_cons.
Print Assumptions Loquat.CartesianCircle.GluingSemantic.glued_has_ty_unfold.
Print Assumptions Loquat.CartesianCircle.GluingSemantic.glued_T_var.
Print Assumptions Loquat.CartesianCircle.GluingSemantic.glued_T_true.
Print Assumptions Loquat.CartesianCircle.GluingSemantic.glued_T_false.
Print Assumptions Loquat.CartesianCircle.GluingSemantic.glued_T_conv.
Print Assumptions Loquat.CartesianCircle.GluingPiSigma.glued_W_pi.
Print Assumptions Loquat.CartesianCircle.GluingPiSigma.glued_W_sigma.
Print Assumptions Loquat.CartesianCircle.GluingPiSigma.glued_T_lam.
Print Assumptions Loquat.CartesianCircle.GluingPiSigma.glued_T_app.
Print Assumptions Loquat.CartesianCircle.GluingPiSigma.glued_T_pair.
Print Assumptions Loquat.CartesianCircle.GluingPiSigma.glued_T_fst.
Print Assumptions Loquat.CartesianCircle.GluingPiSigma.glued_T_snd.
Print Assumptions Loquat.CartesianCircle.GluingPaths.glued_W_path.
Print Assumptions Loquat.CartesianCircle.GluingPaths.glued_T_plam.
Print Assumptions Loquat.CartesianCircle.GluingPaths.glued_T_papp.
Print Assumptions Loquat.CartesianCircle.GluingCof.glued_T_abort.
Print Assumptions Loquat.CartesianCircle.GluingCof.glued_T_split.
Print Assumptions Loquat.CartesianCircle.GluingGlue.glued_glue_face.
Print Assumptions Loquat.CartesianCircle.GluingGlue.glued_T_glue.
Print Assumptions Loquat.CartesianCircle.GluingGlue.glued_T_unglue.

From Loquat.CartesianCircle Require GluingSim GluingComBool GluingS1Rules.

Print Assumptions Loquat.CartesianCircle.GluingSim.rglued_sim.
Print Assumptions Loquat.CartesianCircle.GluingSim.glued_has_ty_dsubst.
Print Assumptions Loquat.CartesianCircle.GluingSim.glued_has_ty_ren.
Print Assumptions Loquat.CartesianCircle.GluingComBool.rglued_com_bool.
Print Assumptions Loquat.CartesianCircle.GluingComBool.glued_T_com_bool.
Print Assumptions Loquat.CartesianCircle.GluingS1Rules.glued_W_s1.
Print Assumptions Loquat.CartesianCircle.GluingS1Rules.glued_T_base.
Print Assumptions Loquat.CartesianCircle.GluingS1Rules.glued_T_loop.
Print Assumptions Loquat.CartesianCircle.GluingS1Rules.gs1_com.
Print Assumptions Loquat.CartesianCircle.GluingS1Rules.glued_T_com_s1.

From Loquat.CartesianCircle Require GluingValid GluingComPath GluingComSigma GluingComPi GluingFiber
  GluingComGlue GluingComGlueRule GluingComGlueValid GluingCom GluingGlueType GluingSubst.

Print Assumptions Loquat.CartesianCircle.GluingValid.gkv_ext.
Print Assumptions Loquat.CartesianCircle.GluingValid.gkv_kripke.
Print Assumptions Loquat.CartesianCircle.GluingValid.gkv_cof_le.
Print Assumptions Loquat.CartesianCircle.GluingValid.gkv_inst.
Print Assumptions Loquat.CartesianCircle.GluingComPath.glued_com_rule_bool.
Print Assumptions Loquat.CartesianCircle.GluingComPath.glued_com_rule_path.
Print Assumptions Loquat.CartesianCircle.GluingComSigma.glued_com_rule_sigma_of.
Print Assumptions Loquat.CartesianCircle.GluingComSigma.glued_com_rule_sigma.
Print Assumptions Loquat.CartesianCircle.GluingComPi.glued_com_rule_pi.
Print Assumptions Loquat.CartesianCircle.GluingFiber.glued_contr_extend.
Print Assumptions Loquat.CartesianCircle.GluingFiber.glued_wglue.
Print Assumptions Loquat.CartesianCircle.GluingComGlue.glued_icom_glue.
Print Assumptions Loquat.CartesianCircle.GluingComGlue.glued_com_glue.
Print Assumptions Loquat.CartesianCircle.GluingComGlueRule.glued_com_glue_eval.
Print Assumptions Loquat.CartesianCircle.GluingComGlueRule.glued_com_rule_glue_of.
Print Assumptions Loquat.CartesianCircle.GluingComGlueValid.glued_com_rule_fiber.
Print Assumptions Loquat.CartesianCircle.GluingComGlueValid.glued_com_rule_glue.
Print Assumptions Loquat.CartesianCircle.GluingCom.glued_com_rule_all.
Print Assumptions Loquat.CartesianCircle.GluingGlueType.glued_W_glue.
Print Assumptions Loquat.CartesianCircle.GluingSubst.glued_subst_kripke.
Print Assumptions Loquat.CartesianCircle.GluingSubst.glued_subst_dlift.

From Loquat.CartesianCircle Require Plain GluingReifyTy GluingIf.

Print Assumptions Loquat.CartesianCircle.Plain.plain_dsubst_all.
Print Assumptions Loquat.CartesianCircle.Plain.plain_ren_all.
Print Assumptions Loquat.CartesianCircle.Plain.plain_subst_all.
Print Assumptions Loquat.CartesianCircle.GluingReifyTy.glued_reify_ty.
Print Assumptions Loquat.CartesianCircle.GluingIf.nf_of_bool_ne.
Print Assumptions Loquat.CartesianCircle.GluingIf.glued_env_motive.
Print Assumptions Loquat.CartesianCircle.GluingIf.glued_T_if.

From Loquat.CartesianCircle Require GluingS1indNf.

Print Assumptions Loquat.CartesianCircle.GluingS1indNf.nf_of_s1_ne.
Print Assumptions Loquat.CartesianCircle.GluingS1indNf.glued_env_motive_s1.
Print Assumptions Loquat.CartesianCircle.GluingS1indNf.glued_plam_fresh.
Print Assumptions Loquat.CartesianCircle.GluingS1indNf.rglued_s1ind_nf.

From Loquat.CartesianCircle Require GluingComAt.

Print Assumptions Loquat.CartesianCircle.GluingComAt.glued_com_s1_at.
Print Assumptions Loquat.CartesianCircle.GluingComAt.glued_com_bool_at.

From Loquat.CartesianCircle Require GluingS1indFill.

Print Assumptions Loquat.CartesianCircle.GluingS1indFill.gs1_hcom_inv.
Print Assumptions Loquat.CartesianCircle.GluingS1indFill.glued_fill_s1.
Print Assumptions Loquat.CartesianCircle.GluingS1indFill.glued_fill_hcom.
Print Assumptions Loquat.CartesianCircle.GluingS1indFill.glued_ty_motive_fill.

From Loquat.CartesianCircle Require GluingS1ind.

Print Assumptions Loquat.CartesianCircle.GluingS1ind.glued_T_s1ind.

From Loquat.CartesianCircle Require GluingEquiv.

Print Assumptions Loquat.CartesianCircle.GluingEquiv.gw_equiv.

From Loquat.CartesianCircle Require GluingFundamental.

Print Assumptions Loquat.CartesianCircle.GluingFundamental.gv_fam.
Print Assumptions Loquat.CartesianCircle.GluingFundamental.glue_fundamental.
Print Assumptions Loquat.CartesianCircle.GluingFundamental.glued_wf_ty_of.
Print Assumptions Loquat.CartesianCircle.GluingFundamental.glued_has_ty_of.

From Loquat.CartesianCircle Require Decision.

Print Assumptions Loquat.CartesianCircle.Decision.glued_env_env.
Print Assumptions Loquat.CartesianCircle.Decision.norm_sound.
Print Assumptions Loquat.CartesianCircle.Decision.normty_sound.
Print Assumptions Loquat.CartesianCircle.Decision.tm_eq_norm.
Print Assumptions Loquat.CartesianCircle.Decision.tm_eq_dec.
Print Assumptions Loquat.CartesianCircle.Decision.ty_eq_dec.
Print Assumptions Loquat.CartesianCircle.Decision.tm_eq_dec_cof.
Print Assumptions Loquat.CartesianCircle.Decision.ty_eq_dec_cof.

From Loquat.CartesianCircle Require CheckerDecision.

Print Assumptions Loquat.CartesianCircle.CheckerDecision.wf_ctx_dec.
Print Assumptions Loquat.CartesianCircle.CheckerDecision.wf_ty_dec.
Print Assumptions Loquat.CartesianCircle.CheckerDecision.has_ty_dec.
Print Assumptions Loquat.CartesianCircle.CheckerDecision.infer_dec.
Print Assumptions Loquat.CartesianCircle.CheckerDecision.typable_dec.

(** * CartesianUniverses (C4) *)

From Loquat.CartesianUniverses Require CofStability DimStability Renaming
  Substitution DimConv SubjectReduction.

Print Assumptions Loquat.CartesianUniverses.CofStability.judg_cof_le.
Print Assumptions Loquat.CartesianUniverses.CofStability.has_ty_cof_cut.
Print Assumptions Loquat.CartesianUniverses.DimStability.judg_dsubst.
Print Assumptions Loquat.CartesianUniverses.DimStability.has_ty_dsubst1.
Print Assumptions Loquat.CartesianUniverses.Renaming.judg_ren.
Print Assumptions Loquat.CartesianUniverses.Renaming.has_ty_weaken.
Print Assumptions Loquat.CartesianUniverses.Substitution.judg_subst.
Print Assumptions Loquat.CartesianUniverses.Substitution.has_ty_subst1.
Print Assumptions Loquat.CartesianUniverses.DimConv.judg_dsubst_conv.
Print Assumptions Loquat.CartesianUniverses.SubjectReduction.red_tm_eq.
Print Assumptions Loquat.CartesianUniverses.SubjectReduction.reds_tm_eq.
Print Assumptions Loquat.CartesianUniverses.SubjectReduction.red_det.

From Loquat.CartesianUniverses Require Fuel LiftFuel LiftReadback ReadingLaws EvalRen EvalStage EvalSimilar.

Print Assumptions Loquat.CartesianUniverses.Fuel.fuel_mono.
Print Assumptions Loquat.CartesianUniverses.Fuel.norm_fuel_irrel.
Print Assumptions Loquat.CartesianUniverses.Fuel.normty_fuel_irrel.
Print Assumptions Loquat.CartesianUniverses.LiftFuel.lift_fuel_mono.
Print Assumptions Loquat.CartesianUniverses.LiftReadback.readback_code_lift.
Print Assumptions Loquat.CartesianUniverses.LiftReadback.readback_u_lift.
Print Assumptions Loquat.CartesianUniverses.ReadingLaws.eval_ext.
Print Assumptions Loquat.CartesianUniverses.ReadingLaws.readback_ext.
Print Assumptions Loquat.CartesianUniverses.ReadingLaws.readback_ty_ext.
Print Assumptions Loquat.CartesianUniverses.EvalRen.eval_rd_ren.
Print Assumptions Loquat.CartesianUniverses.EvalRen.readback_vren.
Print Assumptions Loquat.CartesianUniverses.EvalRen.readback_ty_renv.
Print Assumptions Loquat.CartesianUniverses.EvalStageExt.eval_vrel.
Print Assumptions Loquat.CartesianUniverses.EvalStageExt.env_erel.
Print Assumptions Loquat.CartesianUniverses.EvalStage.eval_nat.
Print Assumptions Loquat.CartesianUniverses.EvalSimilar.eval_sim.
Print Assumptions Loquat.CartesianUniverses.EvalSimilar.readback_sim.

From Loquat.CartesianUniverses Require NbeFundamental NbeCompleteness.

Print Assumptions Loquat.CartesianUniverses.NbeFundamental.cfundamental.
Print Assumptions Loquat.CartesianUniverses.NbeCompleteness.nbe_complete.
Print Assumptions Loquat.CartesianUniverses.NbeCompleteness.nbe_norm.
Print Assumptions Loquat.CartesianUniverses.NbeCompleteness.nbe_complete_ty.
Print Assumptions Loquat.CartesianUniverses.NbeCompleteness.nbe_norm_ty.

From Loquat.CartesianUniverses Require NbeDistinct.

Print Assumptions Loquat.CartesianUniverses.NbeDistinct.ty_eq_former.
Print Assumptions Loquat.CartesianUniverses.NbeDistinct.ty_eq_U_level.
Print Assumptions Loquat.CartesianUniverses.NbeDistinct.ty_eq_bool_pi.
Print Assumptions Loquat.CartesianUniverses.NbeDistinct.ty_eq_bool_U.
Print Assumptions Loquat.CartesianUniverses.NbeDistinct.ty_eq_pi_sigma.
Print Assumptions Loquat.CartesianUniverses.NbeDistinct.ty_eq_path_s1.

From Loquat.CartesianUniverses Require NfOfNbe NfOfCtx NfOfInv NfOfUnique NfOfRen Gluing GluingMove GluingExt GluingFamilyMove GluingLevels GluingRenaming GluingFamilyRen GluingTeq GluingConv GluingS1Per GluingAgreeFamily.

Print Assumptions Loquat.CartesianUniverses.NfOf.nf_of_typed_all.
Print Assumptions Loquat.CartesianUniverses.NfOfNbe.nbety_unique.
Print Assumptions Loquat.CartesianUniverses.NfOfNbe.nbety_ctx.
Print Assumptions Loquat.CartesianUniverses.NfOfNbe.cenv_per_ren.
Print Assumptions Loquat.CartesianUniverses.NfOfNbe.nbety_ren.
Print Assumptions Loquat.CartesianUniverses.NfOfInv.ne_of_inv.
Print Assumptions Loquat.CartesianUniverses.NfOfInv.nf_of_inv.
Print Assumptions Loquat.CartesianUniverses.NfOfInv.nfty_of_inv.
Print Assumptions Loquat.CartesianUniverses.NfOfCtx.nf_of_ctx_all.
Print Assumptions Loquat.CartesianUniverses.NfOfUnique.nf_of_unique_all.
Print Assumptions Loquat.CartesianUniverses.NfOfRen.nf_of_ren_all.
Print Assumptions Loquat.CartesianUniverses.GluingExt.glu_laws.
Print Assumptions Loquat.CartesianUniverses.GluingFamilyMove.glu_move.
Print Assumptions Loquat.CartesianUniverses.GluingLevels.glu_irrel.
Print Assumptions Loquat.CartesianUniverses.GluingLevels.gl_ext.
Print Assumptions Loquat.CartesianUniverses.GluingLevels.gty_ext.
Print Assumptions Loquat.CartesianUniverses.GluingLevels.gl_dsubst.
Print Assumptions Loquat.CartesianUniverses.GluingLevels.gty_dsubst.
Print Assumptions Loquat.CartesianUniverses.GluingLevels.glu_cumu.
Print Assumptions Loquat.CartesianUniverses.GluingLevels.gl_cumu.
Print Assumptions Loquat.CartesianUniverses.GluingLevels.gty_cumu.
Print Assumptions Loquat.CartesianUniverses.GluingRenaming.gs1_ren.
Print Assumptions Loquat.CartesianUniverses.GluingRenaming.gnf_ren.
Print Assumptions Loquat.CartesianUniverses.GluingRenaming.tyof_ren.
Print Assumptions Loquat.CartesianUniverses.GluingFamilyRen.glu_ren.
Print Assumptions Loquat.CartesianUniverses.GluingFamilyRen.glu_ren_lvl.
Print Assumptions Loquat.CartesianUniverses.GluingFamilyRen.gl_ren.
Print Assumptions Loquat.CartesianUniverses.GluingFamilyRen.gty_ren.
Print Assumptions Loquat.CartesianUniverses.GluingTeq.glu_of_teq.
Print Assumptions Loquat.CartesianUniverses.GluingTeq.glu_of_teq_shift.
Print Assumptions Loquat.CartesianUniverses.GluingTeq.glu_of_cper.
Print Assumptions Loquat.CartesianUniverses.GluingConv.glu_conv.
Print Assumptions Loquat.CartesianUniverses.GluingConv.gty_conv.
Print Assumptions Loquat.CartesianUniverses.GluingConv.gl_conv.
Print Assumptions Loquat.CartesianUniverses.GluingS1Per.gs1_per.
Print Assumptions Loquat.CartesianUniverses.GluingAgreeFamily.glu_agree.

From Loquat.CartesianUniverses Require GluingKanAll.

Print Assumptions Loquat.CartesianUniverses.GluingKanAll.gkan_all.
Print Assumptions Loquat.CartesianUniverses.GluingKanAll.gsem_T_com.

From Loquat.CartesianUniverses Require GluingS1indRule.

Print Assumptions Loquat.CartesianUniverses.GluingS1indRule.gsem_T_s1ind.

From Loquat.CartesianUniverses Require GluingFundamental.

Print Assumptions Loquat.CartesianUniverses.GluingFundamental.gsem_fundamental.

From Loquat.CartesianUniverses Require Soundness.

Print Assumptions Loquat.CartesianUniverses.Soundness.genv_vars.
Print Assumptions Loquat.CartesianUniverses.Soundness.nf_of_norm.
Print Assumptions Loquat.CartesianUniverses.Soundness.nfty_of_normty.
Print Assumptions Loquat.CartesianUniverses.Soundness.tm_eq_norm.
Print Assumptions Loquat.CartesianUniverses.Soundness.ty_eq_normty.

From Loquat.CartesianUniverses Require FaceNormalization.

Print Assumptions Loquat.CartesianUniverses.FaceNormalization.nbe_common.
Print Assumptions Loquat.CartesianUniverses.FaceNormalization.nbe_common_ty.
Print Assumptions Loquat.CartesianUniverses.FaceNormalization.face_nf.
Print Assumptions Loquat.CartesianUniverses.FaceNormalization.face_complete.
Print Assumptions Loquat.CartesianUniverses.FaceNormalization.face_nf_ty.
Print Assumptions Loquat.CartesianUniverses.FaceNormalization.face_complete_ty.

From Loquat.CartesianUniverses Require Consistency.

Print Assumptions Loquat.CartesianUniverses.Consistency.consistency.

From Loquat.CartesianUniverses Require Decision FaceDecision.

Print Assumptions Loquat.CartesianUniverses.Decision.tm_eq_dec.
Print Assumptions Loquat.CartesianUniverses.Decision.ty_eq_dec.
Print Assumptions Loquat.CartesianUniverses.FaceDecision.tm_eq_on_faces.
Print Assumptions Loquat.CartesianUniverses.FaceDecision.ty_eq_on_faces.
Print Assumptions Loquat.CartesianUniverses.FaceDecision.tm_eq_dec_cof.
Print Assumptions Loquat.CartesianUniverses.FaceDecision.ty_eq_dec_cof.

From Loquat.CartesianUniverses Require Injectivity.

Print Assumptions Loquat.CartesianUniverses.Injectivity.pi_inj.
Print Assumptions Loquat.CartesianUniverses.Injectivity.sigma_inj.
Print Assumptions Loquat.CartesianUniverses.Injectivity.path_inj.

From Loquat.CartesianUniverses Require InjectivityFaces.

Print Assumptions Loquat.CartesianUniverses.InjectivityFaces.pi_inj_cof.
Print Assumptions Loquat.CartesianUniverses.InjectivityFaces.sigma_inj_cof.
Print Assumptions Loquat.CartesianUniverses.InjectivityFaces.path_inj_cof.

From Loquat.CartesianUniverses Require InjectivityGlue.

Print Assumptions Loquat.CartesianUniverses.InjectivityGlue.glue_inj.
Print Assumptions Loquat.CartesianUniverses.InjectivityGlue.glue_inj_unifier.

From Loquat.CartesianUniverses Require CheckerGlueHead.

Print Assumptions Loquat.CartesianUniverses.CheckerGlueHead.cwhd_glue.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueHead.crel_glue.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueHead.glue_unfold.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueHead.read_glue.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueHead.read_glue_pointed.

From Loquat.CartesianUniverses Require CheckerGlueParts.

Print Assumptions Loquat.CartesianUniverses.CheckerGlueParts.crel_glue_clo.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueParts.crel_glue_base.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueParts.crel_glue_fiber.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueParts.crel_glue_equiv_at.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueParts.crel_glue_equiv_ty.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueParts.crel_glue_equiv_cof.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueParts.glue_equiv_has_at.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueParts.crel_glue_equiv_clo.

From Loquat.CartesianUniverses Require CheckerGlueEquiv.

Print Assumptions Loquat.CartesianUniverses.CheckerGlueEquiv.glue_fun_read_at.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueEquiv.glue_fun_eq.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueEquiv.glue_fun_reads.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueEquiv.read_faces_dec.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueEquiv.read_faces_eq.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueEquiv.read_faces_reads.

From Loquat.CartesianUniverses Require CheckerGlueEquivEq.

Print Assumptions Loquat.CartesianUniverses.CheckerGlueEquivEq.glue_equiv_read_at.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueEquivEq.glue_equiv_eq.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueEquivEq.glue_equiv_reads.

From Loquat.CartesianUniverses Require CheckerGlueCheck.

Print Assumptions Loquat.CartesianUniverses.CheckerGlueCheck.glue_check_inv.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueCheck.check_glue_absurd.

From Loquat.CartesianUniverses Require CheckerUnglue.

Print Assumptions Loquat.CartesianUniverses.CheckerUnglue.unglue_infer_inv.
Print Assumptions Loquat.CartesianUniverses.CheckerUnglue.infer_unglue_nil.
Print Assumptions Loquat.CartesianUniverses.CheckerUnglue.infer_unglue_absurd.

From Loquat.CartesianUniverses Require CheckerGluePointed.

Print Assumptions Loquat.CartesianUniverses.CheckerGluePointed.dctx_later.
Print Assumptions Loquat.CartesianUniverses.CheckerGluePointed.crel_ty_cof_later.
Print Assumptions Loquat.CartesianUniverses.CheckerGluePointed.ctx_of_later.
Print Assumptions Loquat.CartesianUniverses.CheckerGluePointed.glue_parts_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerGluePointed.glue_fun_eq_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerGluePointed.glue_fun_reads_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerGluePointed.glue_equiv_eq_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerGluePointed.glue_equiv_reads_pointed.

From Loquat.CartesianUniverses Require CheckerGlueCheckPointed.

Print Assumptions Loquat.CartesianUniverses.CheckerGlueCheckPointed.glue_check_inv_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueCheckPointed.check_glue_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerGlueCheckPointed.check_glue_nil.

From Loquat.CartesianUniverses Require CheckerUngluePointed.

Print Assumptions Loquat.CartesianUniverses.CheckerUngluePointed.unglue_infer_inv_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerUngluePointed.infer_unglue_pointed.

From Loquat.CartesianUniverses Require CheckerView Checker.

Print Assumptions Loquat.CartesianUniverses.CheckerView.find_in.
Print Assumptions Loquat.CartesianUniverses.CheckerView.find_point.
Print Assumptions Loquat.CartesianUniverses.CheckerView.head_view.
Print Assumptions Loquat.CartesianUniverses.CheckerView.glue_view.
Print Assumptions Loquat.CartesianUniverses.CheckerView.by_head.
Print Assumptions Loquat.CartesianUniverses.CheckerView.by_glue.
Print Assumptions Loquat.CartesianUniverses.Checker.form.
Print Assumptions Loquat.CartesianUniverses.Checker.tc.

From Loquat.CartesianUniverses Require CheckerDecision.

Print Assumptions Loquat.CartesianUniverses.CheckerDecision.ctx_dec.
Print Assumptions Loquat.CartesianUniverses.CheckerDecision.wf_ctx_dec.
Print Assumptions Loquat.CartesianUniverses.CheckerDecision.wf_ty_dec.
Print Assumptions Loquat.CartesianUniverses.CheckerDecision.has_ty_dec.
Print Assumptions Loquat.CartesianUniverses.CheckerDecision.infer_dec.
Print Assumptions Loquat.CartesianUniverses.CheckerDecision.typable_dec.

From Loquat.CartesianUniverses Require HeadInversion.

Print Assumptions Loquat.CartesianUniverses.HeadInversion.nbety_root.
Print Assumptions Loquat.CartesianUniverses.HeadInversion.nbety_pi_inv.
Print Assumptions Loquat.CartesianUniverses.HeadInversion.nbety_sigma_inv.
Print Assumptions Loquat.CartesianUniverses.HeadInversion.nbety_path_inv.
Print Assumptions Loquat.CartesianUniverses.HeadInversion.nbety_pi_head.
Print Assumptions Loquat.CartesianUniverses.HeadInversion.nbety_sigma_head.
Print Assumptions Loquat.CartesianUniverses.HeadInversion.nbety_path_head.

From Loquat.CartesianUniverses Require CheckerCtx.

Print Assumptions Loquat.CartesianUniverses.CheckerCtx.senv_per.
Print Assumptions Loquat.CartesianUniverses.CheckerCtx.crel_wf.
Print Assumptions Loquat.CartesianUniverses.CheckerCtx.crel_has.
Print Assumptions Loquat.CartesianUniverses.CheckerCtx.crel_ty_wf.
Print Assumptions Loquat.CartesianUniverses.CheckerCtx.crel_ctx_clo.

From Loquat.CartesianUniverses Require CheckerHead.

Print Assumptions Loquat.CartesianUniverses.CheckerHead.cwhd_teq.
Print Assumptions Loquat.CartesianUniverses.CheckerHead.cwhd_lhead.
Print Assumptions Loquat.CartesianUniverses.CheckerHead.cwhd_former.
Print Assumptions Loquat.CartesianUniverses.CheckerHead.cwhd_pi.
Print Assumptions Loquat.CartesianUniverses.CheckerHead.cwhd_sigma.
Print Assumptions Loquat.CartesianUniverses.CheckerHead.cwhd_path.

From Loquat.CartesianUniverses Require CheckerParts.

Print Assumptions Loquat.CartesianUniverses.CheckerParts.cwhd_ren.
Print Assumptions Loquat.CartesianUniverses.CheckerParts.crel_ty_conv.
Print Assumptions Loquat.CartesianUniverses.CheckerParts.crel_cwhd.
Print Assumptions Loquat.CartesianUniverses.CheckerParts.crel_former.
Print Assumptions Loquat.CartesianUniverses.CheckerParts.crel_pi.
Print Assumptions Loquat.CartesianUniverses.CheckerParts.crel_sigma.
Print Assumptions Loquat.CartesianUniverses.CheckerParts.crel_pi_at.
Print Assumptions Loquat.CartesianUniverses.CheckerParts.crel_sigma_at.

From Loquat.CartesianUniverses Require CheckerConv.

Print Assumptions Loquat.CartesianUniverses.CheckerConv.crel_read.
Print Assumptions Loquat.CartesianUniverses.CheckerConv.crel_ty_eq.
Print Assumptions Loquat.CartesianUniverses.CheckerConv.crel_ty_eq_read.
Print Assumptions Loquat.CartesianUniverses.CheckerConv.clo_eq_dec.
Print Assumptions Loquat.CartesianUniverses.CheckerConv.clo_read_dec.

From Loquat.CartesianUniverses Require CheckerConvFaces.

Print Assumptions Loquat.CartesianUniverses.CheckerConvFaces.crel_ty_eq_cof.
Print Assumptions Loquat.CartesianUniverses.CheckerConvFaces.clo_eq_dec_cof.
Print Assumptions Loquat.CartesianUniverses.CheckerConvFaces.clo_read_face_dec.

From Loquat.CartesianUniverses Require CheckerCtxCof CheckerCases.

Print Assumptions Loquat.CartesianUniverses.CheckerCtxCof.crel_lookup.
Print Assumptions Loquat.CartesianUniverses.CheckerCtxCof.crel_lookup_cof.
Print Assumptions Loquat.CartesianUniverses.CheckerCtxCof.crel_ctx_cof_nil.
Print Assumptions Loquat.CartesianUniverses.CheckerCases.infer_var.
Print Assumptions Loquat.CartesianUniverses.CheckerCases.check_inferred.
Print Assumptions Loquat.CartesianUniverses.CheckerCases.nil_or_absurd.

From Loquat.CartesianUniverses Require TermInversion.

Print Assumptions Loquat.CartesianUniverses.TermInversion.has_ty_inv.
Print Assumptions Loquat.CartesianUniverses.TermInversion.lam_inv_cof.
Print Assumptions Loquat.CartesianUniverses.TermInversion.pair_inv_cof.
Print Assumptions Loquat.CartesianUniverses.TermInversion.plam_inv_cof.

From Loquat.CartesianUniverses Require CheckerSyn CheckerBool.

Print Assumptions Loquat.CartesianUniverses.CheckerSyn.crel_ty_syn.
Print Assumptions Loquat.CartesianUniverses.CheckerSyn.ctx_of_cons.
Print Assumptions Loquat.CartesianUniverses.CheckerBool.chk_of_inf.
Print Assumptions Loquat.CartesianUniverses.CheckerBool.form_pi.
Print Assumptions Loquat.CartesianUniverses.CheckerBool.form_sigma.
Print Assumptions Loquat.CartesianUniverses.CheckerBool.infer_bool.
Print Assumptions Loquat.CartesianUniverses.CheckerBool.infer_if.

From Loquat.CartesianUniverses Require CheckerFamily.

Print Assumptions Loquat.CartesianUniverses.CheckerFamily.crel_former_fst.
Print Assumptions Loquat.CartesianUniverses.CheckerFamily.crel_pi_fst.
Print Assumptions Loquat.CartesianUniverses.CheckerFamily.crel_sigma_fst.

From Loquat.CartesianUniverses Require CheckerReadHead.

Print Assumptions Loquat.CartesianUniverses.CheckerReadHead.read_head.
Print Assumptions Loquat.CartesianUniverses.CheckerReadHead.read_head_at.
Print Assumptions Loquat.CartesianUniverses.CheckerReadHead.read_head_pointed.

From Loquat.CartesianUniverses Require CheckerFormer.

Print Assumptions Loquat.CartesianUniverses.CheckerFormer.read_former.
Print Assumptions Loquat.CartesianUniverses.CheckerFormer.read_pi.
Print Assumptions Loquat.CartesianUniverses.CheckerFormer.read_sigma.
Print Assumptions Loquat.CartesianUniverses.CheckerFormer.read_former_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerFormer.read_pi_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerFormer.read_sigma_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerFormer.former_parts.
Print Assumptions Loquat.CartesianUniverses.CheckerFormer.former_parts_pointed.

From Loquat.CartesianUniverses Require CheckerLam.

Print Assumptions Loquat.CartesianUniverses.CheckerLam.lam_parts.
Print Assumptions Loquat.CartesianUniverses.CheckerLam.check_lam_nil.
Print Assumptions Loquat.CartesianUniverses.CheckerLam.check_lam_absurd.
Print Assumptions Loquat.CartesianUniverses.CheckerLam.check_lam.
Print Assumptions Loquat.CartesianUniverses.CheckerLam.lam_parts_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerLam.check_lam_pointed.

From Loquat.CartesianUniverses Require CheckerPair.

Print Assumptions Loquat.CartesianUniverses.CheckerPair.pair_parts.
Print Assumptions Loquat.CartesianUniverses.CheckerPair.check_pair_nil.
Print Assumptions Loquat.CartesianUniverses.CheckerPair.check_pair_absurd.
Print Assumptions Loquat.CartesianUniverses.CheckerPair.check_pair.
Print Assumptions Loquat.CartesianUniverses.CheckerPair.pair_parts_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerPair.check_pair_pointed.

From Loquat.CartesianUniverses Require CheckerElim.

Print Assumptions Loquat.CartesianUniverses.CheckerElim.app_parts.
Print Assumptions Loquat.CartesianUniverses.CheckerElim.ex_ty_of_inferred.
Print Assumptions Loquat.CartesianUniverses.CheckerElim.read_inferred.
Print Assumptions Loquat.CartesianUniverses.CheckerElim.infer_app_absurd.
Print Assumptions Loquat.CartesianUniverses.CheckerElim.infer_proj_absurd.

From Loquat.CartesianUniverses Require CheckerElimPointed.

Print Assumptions Loquat.CartesianUniverses.CheckerElimPointed.app_parts_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerElimPointed.read_inferred_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerElimPointed.infer_app_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerElimPointed.infer_fst_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerElimPointed.infer_snd_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerElimPointed.infer_app_nil.
Print Assumptions Loquat.CartesianUniverses.CheckerElimPointed.infer_app.
Print Assumptions Loquat.CartesianUniverses.CheckerElimPointed.infer_fst_nil.
Print Assumptions Loquat.CartesianUniverses.CheckerElimPointed.infer_snd_nil.
Print Assumptions Loquat.CartesianUniverses.CheckerElimPointed.infer_fst.
Print Assumptions Loquat.CartesianUniverses.CheckerElimPointed.infer_snd.

From Loquat.CartesianUniverses Require CheckerPointed.

Print Assumptions Loquat.CartesianUniverses.CheckerPointed.crel_ty_at.
Print Assumptions Loquat.CartesianUniverses.CheckerPointed.crel_ty_cof_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerPointed.crel_ctx_cof_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerPointed.ctx_of_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerPointed.ty_of_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerPointed.crel_ty_cof_unifier.

From Loquat.CartesianUniverses Require CheckerTmConv.

Print Assumptions Loquat.CartesianUniverses.CheckerTmConv.crel_tm_read.
Print Assumptions Loquat.CartesianUniverses.CheckerTmConv.tm_read_dec.
Print Assumptions Loquat.CartesianUniverses.CheckerTmConv.crel_tm_eq_read.
Print Assumptions Loquat.CartesianUniverses.CheckerTmConv.crel_tm_eq_cof.
Print Assumptions Loquat.CartesianUniverses.CheckerTmConv.tm_read_face_dec.
Print Assumptions Loquat.CartesianUniverses.CheckerTmConv.ty_of_eq.
Print Assumptions Loquat.CartesianUniverses.CheckerTmConv.tm_eq_closed.

From Loquat.CartesianUniverses Require CheckerShift CheckerS1.

Print Assumptions Loquat.CartesianUniverses.CheckerShift.crel_ctx_cof_sat.
Print Assumptions Loquat.CartesianUniverses.CheckerShift.crel_ctx_comp.
Print Assumptions Loquat.CartesianUniverses.CheckerShift.ctx_of_dshift.
Print Assumptions Loquat.CartesianUniverses.CheckerShift.crel_ty_cof_unifier_dshift.
Print Assumptions Loquat.CartesianUniverses.CheckerShift.crel_ty_cof_sat.
Print Assumptions Loquat.CartesianUniverses.CheckerShift.ctx_of_le.
Print Assumptions Loquat.CartesianUniverses.CheckerShift.ty_of_le.
Print Assumptions Loquat.CartesianUniverses.CheckerS1.form_s1.
Print Assumptions Loquat.CartesianUniverses.CheckerS1.infer_point.
Print Assumptions Loquat.CartesianUniverses.CheckerS1.wf_motive_loop.
Print Assumptions Loquat.CartesianUniverses.CheckerS1.has_ty_loop_end.
Print Assumptions Loquat.CartesianUniverses.CheckerS1.infer_s1ind.

From Loquat.CartesianUniverses Require CheckerSplit.

Print Assumptions Loquat.CartesianUniverses.CheckerSplit.check_abort.
Print Assumptions Loquat.CartesianUniverses.CheckerSplit.ex_ctx_ty_cons.
Print Assumptions Loquat.CartesianUniverses.CheckerSplit.check_split.

From Loquat.CartesianUniverses Require CheckerPathHead CheckerPath.

Print Assumptions Loquat.CartesianUniverses.CheckerPathHead.crel_path_at.
Print Assumptions Loquat.CartesianUniverses.CheckerPathHead.crel_path.
Print Assumptions Loquat.CartesianUniverses.CheckerPathHead.crel_path_dim.
Print Assumptions Loquat.CartesianUniverses.CheckerPathHead.crel_path_line.
Print Assumptions Loquat.CartesianUniverses.CheckerPathHead.read_path.
Print Assumptions Loquat.CartesianUniverses.CheckerPathHead.read_path_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerPathHead.papp_parts.
Print Assumptions Loquat.CartesianUniverses.CheckerPath.form_path.
Print Assumptions Loquat.CartesianUniverses.CheckerPath.infer_papp_nil.
Print Assumptions Loquat.CartesianUniverses.CheckerPath.infer_papp_absurd.
Print Assumptions Loquat.CartesianUniverses.CheckerPath.infer_papp.
Print Assumptions Loquat.CartesianUniverses.CheckerPath.papp_parts_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerPath.infer_papp_pointed.

From Loquat.CartesianUniverses Require CheckerPlam.

Print Assumptions Loquat.CartesianUniverses.CheckerPlam.path_end_read.
Print Assumptions Loquat.CartesianUniverses.CheckerPlam.end_read_cper.
Print Assumptions Loquat.CartesianUniverses.CheckerPlam.end_reads_cper.
Print Assumptions Loquat.CartesianUniverses.CheckerPlam.end_read_dec.
Print Assumptions Loquat.CartesianUniverses.CheckerPlam.plam_parts.
Print Assumptions Loquat.CartesianUniverses.CheckerPlam.check_plam_absurd.

From Loquat.CartesianUniverses Require CheckerPlamPointed.

Print Assumptions Loquat.CartesianUniverses.CheckerPlamPointed.plam_parts_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerPlamPointed.check_plam_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerPlamPointed.check_plam_nil.
Print Assumptions Loquat.CartesianUniverses.CheckerPlamPointed.check_plam.

From Loquat.CartesianUniverses Require CheckerCom.

Print Assumptions Loquat.CartesianUniverses.CheckerCom.infer_com.

From Loquat.CartesianUniverses Require CheckerUnivHead CheckerUniv.

Print Assumptions Loquat.CartesianUniverses.CheckerUnivHead.cwhd_univ.
Print Assumptions Loquat.CartesianUniverses.CheckerUnivHead.crel_univ_at.
Print Assumptions Loquat.CartesianUniverses.CheckerUnivHead.read_univ.
Print Assumptions Loquat.CartesianUniverses.CheckerUnivHead.read_univ_at.
Print Assumptions Loquat.CartesianUniverses.CheckerUnivHead.read_univ_unifier.
Print Assumptions Loquat.CartesianUniverses.CheckerUnivHead.read_univ_pointed_at.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.univ_level_cof.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.univ_succ_cof.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.form_el_by.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.infer_clift_by.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.read_univ_absurd.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.univ_succ_absurd.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.form_univ.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.form_el_nil.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.form_el_absurd.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.form_el_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.form_el.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.infer_clift_nil.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.infer_clift_absurd.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.infer_clift_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerUniv.infer_clift.

From Loquat.CartesianUniverses Require CheckerCodes.

Print Assumptions Loquat.CartesianUniverses.CheckerCodes.infer_cU.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.infer_cbool.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.infer_cs1.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.inferred_univ.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.infer_cfam_by.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.infer_cglue_by.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.cpi_inv_univ.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.csigma_inv_univ.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.read_univ_nil_absurd.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.infer_cpi.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.infer_csigma.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.infer_cglue.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.infer_cpi_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.infer_csigma_pointed.
Print Assumptions Loquat.CartesianUniverses.CheckerCodes.infer_cglue_pointed.

From Loquat.CartesianUniverses Require CheckerCodePath.

Print Assumptions Loquat.CartesianUniverses.CheckerCodePath.infer_cpath_by.
Print Assumptions Loquat.CartesianUniverses.CheckerCodePath.shift_nil_absurd.
Print Assumptions Loquat.CartesianUniverses.CheckerCodePath.infer_cpath.
Print Assumptions Loquat.CartesianUniverses.CheckerCodePath.infer_cpath_pointed.

From Loquat.CartesianUniverses Require CheckerGlue.

Print Assumptions Loquat.CartesianUniverses.CheckerGlue.form_glue.

(** * CartesianUniverses_SNe (C4-SNe) *)

From Loquat.CartesianUniverses_SNe Require Stability Presupposition SubjectReduction
  Fundamental Completeness CompFundamental Soundness Normal Injectivity Canonicity
  Decision CheckerSound CheckerComplete CheckerDecision.

Print Assumptions Loquat.CartesianUniverses_SNe.Stability.judg_dsubst.
Print Assumptions Loquat.CartesianUniverses_SNe.Stability.judg_ren.
Print Assumptions Loquat.CartesianUniverses_SNe.Presupposition.presup.
Print Assumptions Loquat.CartesianUniverses_SNe.SubjectReduction.red_tm_eq.
Print Assumptions Loquat.CartesianUniverses_SNe.SubjectReduction.reds_tm_eq.
Print Assumptions Loquat.CartesianUniverses_SNe.SubjectReduction.red_det.
Print Assumptions Loquat.CartesianUniverses_SNe.Fundamental.fundamental_model.
Print Assumptions Loquat.CartesianUniverses_SNe.Completeness.completeness.
Print Assumptions Loquat.CartesianUniverses_SNe.Completeness.completeness_ty.
Print Assumptions Loquat.CartesianUniverses_SNe.Completeness.ty_eq_bool_path.
Print Assumptions Loquat.CartesianUniverses_SNe.Completeness.ty_eq_bool_U.
Print Assumptions Loquat.CartesianUniverses_SNe.Completeness.ty_eq_path_U.
Print Assumptions Loquat.CartesianUniverses_SNe.Completeness.tm_eq_cbool_cpath.
Print Assumptions Loquat.CartesianUniverses_SNe.CompFundamental.fundamental.
Print Assumptions Loquat.CartesianUniverses_SNe.Soundness.norm_sound.
Print Assumptions Loquat.CartesianUniverses_SNe.Soundness.normty_sound.
Print Assumptions Loquat.CartesianUniverses_SNe.Soundness.tm_eq_norm.
Print Assumptions Loquat.CartesianUniverses_SNe.Soundness.ty_eq_normty.
Print Assumptions Loquat.CartesianUniverses_SNe.Normal.norm_nf.
Print Assumptions Loquat.CartesianUniverses_SNe.Normal.normty_nf.
Print Assumptions Loquat.CartesianUniverses_SNe.Normal.normalization.
Print Assumptions Loquat.CartesianUniverses_SNe.Normal.normalization_ty.
Print Assumptions Loquat.CartesianUniverses_SNe.Injectivity.path_inj.
Print Assumptions Loquat.CartesianUniverses_SNe.Injectivity.El_inj.
Print Assumptions Loquat.CartesianUniverses_SNe.Canonicity.consistency.
Print Assumptions Loquat.CartesianUniverses_SNe.Canonicity.canonicity.
Print Assumptions Loquat.CartesianUniverses_SNe.Canonicity.no_path_true_false.
Print Assumptions Loquat.CartesianUniverses_SNe.Decision.tm_eq_dec.
Print Assumptions Loquat.CartesianUniverses_SNe.Decision.ty_eq_dec.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerSound.checker_sound_k.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerComplete.has_ty_inv.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerComplete.checker_complete_k.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerDecision.check_ctx_spec.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerDecision.check_ty_spec.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerDecision.check_spec.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerSound.infer_sound.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerDecision.infer_complete.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerDecision.wf_ctx_dec.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerDecision.wf_ty_dec.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerDecision.has_ty_dec.
Print Assumptions Loquat.CartesianUniverses_SNe.CheckerDecision.typable_dec.

(** * CartesianGlue_Plain (C2-Plain) *)

From Loquat.CartesianGlue_Plain Require Stability.

Print Assumptions Loquat.CartesianGlue_Plain.Stability.judg_cof_le.
Print Assumptions Loquat.CartesianGlue_Plain.Stability.judg_dsubst.
Print Assumptions Loquat.CartesianGlue_Plain.Stability.judg_ren.

From Loquat.CartesianGlue_Plain Require Substitution Functionality.

Print Assumptions Loquat.CartesianGlue_Plain.Substitution.judg_subst.
Print Assumptions Loquat.CartesianGlue_Plain.Functionality.judg_subst_eq.

From Loquat.CartesianGlue_Plain Require Presupposition.

Print Assumptions Loquat.CartesianGlue_Plain.Presupposition.judg_presup.
Print Assumptions Loquat.CartesianGlue_Plain.Presupposition.has_ty_wf_ty.
Print Assumptions Loquat.CartesianGlue_Plain.Presupposition.ty_eq_wf_ty.
Print Assumptions Loquat.CartesianGlue_Plain.Presupposition.tm_eq_has_ty.

From Loquat.CartesianGlue_Plain Require SubjectReduction.

Print Assumptions Loquat.CartesianGlue_Plain.SubjectReduction.red_tm_eq.
Print Assumptions Loquat.CartesianGlue_Plain.SubjectReduction.reds_tm_eq.
Print Assumptions Loquat.CartesianGlue_Plain.SubjectReduction.red_det.

From Loquat.CartesianGlue_Plain Require Consistency.

Print Assumptions Loquat.CartesianGlue_Plain.Consistency.consistency.
Print Assumptions Loquat.CartesianGlue_Plain.Consistency.canonicity.

From Loquat.CartesianGlue_Plain Require NfOf NfOfRen.

Print Assumptions Loquat.CartesianGlue_Plain.NfOf.nf_of_typed_all.
Print Assumptions Loquat.CartesianGlue_Plain.NfOfRen.nf_of_ren_all.

From Loquat.CartesianGlue_Plain Require Injectivity GluingConv GluingRenaming GluingTypes
  GluingReflection GluingReifyTy.

Print Assumptions Loquat.CartesianGlue_Plain.Injectivity.ty_eq_inv.
Print Assumptions Loquat.CartesianGlue_Plain.GluingConv.rglued_conv_tm_eq.
Print Assumptions Loquat.CartesianGlue_Plain.GluingRenaming.rglued_ren.
Print Assumptions Loquat.CartesianGlue_Plain.GluingTypes.glued_ty_ren.
Print Assumptions Loquat.CartesianGlue_Plain.GluingReflection.glued_reflect_reify.
Print Assumptions Loquat.CartesianGlue_Plain.GluingReifyTy.glued_reify_ty.

From Loquat.CartesianGlue_Plain Require GluingEnv GluingSemantic GluingIf GluingGlue
  GluingFundamental.

Print Assumptions Loquat.CartesianGlue_Plain.GluingEnv.glued_env_tm_eq.
Print Assumptions Loquat.CartesianGlue_Plain.GluingSemantic.glued_T_split.
Print Assumptions Loquat.CartesianGlue_Plain.GluingIf.glued_T_if.
Print Assumptions Loquat.CartesianGlue_Plain.GluingGlue.glued_W_glue.
Print Assumptions Loquat.CartesianGlue_Plain.GluingGlue.glued_T_unglue.
Print Assumptions Loquat.CartesianGlue_Plain.GluingFundamental.glue_fundamental.

From Loquat.CartesianGlue_Plain Require Soundness.

Print Assumptions Loquat.CartesianGlue_Plain.Soundness.glued_env_var.
Print Assumptions Loquat.CartesianGlue_Plain.Soundness.nbe_sound.
Print Assumptions Loquat.CartesianGlue_Plain.Soundness.nbe_sound_ty.
Print Assumptions Loquat.CartesianGlue_Plain.Soundness.nbe_common.
Print Assumptions Loquat.CartesianGlue_Plain.Soundness.nbe_common_ty.

From Loquat.CartesianGlue_Plain Require FaceNormalization.

Print Assumptions Loquat.CartesianGlue_Plain.FaceNormalization.face_nf.
Print Assumptions Loquat.CartesianGlue_Plain.FaceNormalization.face_complete.
Print Assumptions Loquat.CartesianGlue_Plain.FaceNormalization.face_nf_ty.
Print Assumptions Loquat.CartesianGlue_Plain.FaceNormalization.face_complete_ty.

From Loquat.CartesianInterval Require FaceSystems.
From Loquat.CartesianGlue_Plain Require DimConv CtxConv SysFaces.

Print Assumptions Loquat.CartesianInterval.FaceSystems.face_mgu_unifier.
Print Assumptions Loquat.CartesianGlue_Plain.DimConv.judg_dsubst_conv.
Print Assumptions Loquat.CartesianGlue_Plain.CtxConv.tm_eq_unifier.
Print Assumptions Loquat.CartesianGlue_Plain.SysFaces.tm_eq_faces.
Print Assumptions Loquat.CartesianGlue_Plain.SysFaces.ty_eq_faces.

From Loquat.CartesianGlue_Plain Require NfOfInv NfOfCtx.

Print Assumptions Loquat.CartesianGlue_Plain.NfOfInv.ne_of_inv.
Print Assumptions Loquat.CartesianGlue_Plain.NfOfInv.nf_of_inv.
Print Assumptions Loquat.CartesianGlue_Plain.NfOfInv.nfty_of_inv.
Print Assumptions Loquat.CartesianGlue_Plain.NfOfCtx.nf_of_ctx_all.

From Loquat.CartesianGlue_Plain Require NfOfUnique.

Print Assumptions Loquat.CartesianGlue_Plain.NfOfUnique.nf_of_unique_all.
Print Assumptions Loquat.CartesianGlue_Plain.NfOfUnique.ne_of_unique.
Print Assumptions Loquat.CartesianGlue_Plain.NfOfUnique.nf_of_unique.
Print Assumptions Loquat.CartesianGlue_Plain.NfOfUnique.nfty_of_unique.

From Loquat.CartesianGlue_Plain Require Decision.

Print Assumptions Loquat.CartesianGlue_Plain.Decision.tm_eq_norm.
Print Assumptions Loquat.CartesianGlue_Plain.Decision.ty_eq_norm.
Print Assumptions Loquat.CartesianGlue_Plain.Decision.tm_eq_dec.
Print Assumptions Loquat.CartesianGlue_Plain.Decision.ty_eq_dec.

From Loquat.CartesianGlue_Plain Require FaceDecision.

Print Assumptions Loquat.CartesianGlue_Plain.FaceDecision.tm_eq_on_faces.
Print Assumptions Loquat.CartesianGlue_Plain.FaceDecision.ty_eq_on_faces.
Print Assumptions Loquat.CartesianGlue_Plain.FaceDecision.tm_eq_dec_cof.
Print Assumptions Loquat.CartesianGlue_Plain.FaceDecision.ty_eq_dec_cof.

From Loquat.CartesianGlue_Plain Require CheckerDecision.

Print Assumptions Loquat.CartesianGlue_Plain.CheckerDecision.wf_ctx_dec.
Print Assumptions Loquat.CartesianGlue_Plain.CheckerDecision.wf_ty_dec.
Print Assumptions Loquat.CartesianGlue_Plain.CheckerDecision.has_ty_dec.
Print Assumptions Loquat.CartesianGlue_Plain.CheckerDecision.infer_dec.
Print Assumptions Loquat.CartesianGlue_Plain.CheckerDecision.typable_dec.

From Loquat.CartesianGlue_Plain Require NbeReifyTy NbeCompleteness.

Print Assumptions Loquat.CartesianGlue_Plain.NbeReifyTy.crbty_rel.
Print Assumptions Loquat.CartesianGlue_Plain.NbeCompleteness.nbe_complete.
Print Assumptions Loquat.CartesianGlue_Plain.NbeCompleteness.nbe_norm.
Print Assumptions Loquat.CartesianGlue_Plain.NbeCompleteness.nbe_complete_ty.
Print Assumptions Loquat.CartesianGlue_Plain.NbeCompleteness.nbe_norm_ty.

(** * Certificates of the Dec cells *)

From Loquat.Certificates Require DecCubical DecGlue DecGluePlain DecCircle DecUniversesSNe DecUniverses.

Print Assumptions Loquat.Certificates.DecCubical.c1a_dec.
Print Assumptions Loquat.Certificates.DecCubical.c1a_conj_dec.
Print Assumptions Loquat.Certificates.DecCubical.c1b_deciders.
Print Assumptions Loquat.Certificates.DecCubical.c1b_sne_deciders.
Print Assumptions Loquat.Certificates.DecCubical.c1c_deciders.
Print Assumptions Loquat.Certificates.DecGlue.c2_deciders.
Print Assumptions Loquat.Certificates.DecGluePlain.c2_plain_deciders.
Print Assumptions Loquat.Certificates.DecCircle.c3_deciders.
Print Assumptions Loquat.Certificates.DecUniversesSNe.c4_sne_deciders.
Print Assumptions Loquat.Certificates.DecUniverses.c4_deciders.

(** * Certificates of the Cons cells *)

From Loquat.Certificates Require ConsCubical.

Print Assumptions Loquat.Certificates.ConsCubical.C1b.non_degenerate.
Print Assumptions Loquat.Certificates.ConsCubical.C1b.canonical.
Print Assumptions Loquat.Certificates.ConsCubical.C1bSNe.non_degenerate.
Print Assumptions Loquat.Certificates.ConsCubical.C1bSNe.canonical.
Print Assumptions Loquat.Certificates.ConsCubical.C1c.non_degenerate.
Print Assumptions Loquat.Certificates.ConsCubical.C1c.canonical.
Print Assumptions Loquat.Certificates.ConsCubical.C2.non_degenerate.
Print Assumptions Loquat.Certificates.ConsCubical.C2Plain.non_degenerate.
Print Assumptions Loquat.Certificates.ConsCubical.C2Plain.canonical.
Print Assumptions Loquat.Certificates.ConsCubical.C3.non_degenerate.
Print Assumptions Loquat.Certificates.ConsCubical.C4.non_degenerate.
Print Assumptions Loquat.Certificates.ConsCubical.C4SNe.non_degenerate.
Print Assumptions Loquat.Certificates.ConsCubical.C4SNe.canonical.
Print Assumptions Loquat.Certificates.ConsCubical.C5.non_degenerate.
Print Assumptions Loquat.Certificates.ConsCubical.C5.consistent.

(** * CartesianTarget (C5) *)

From Loquat.CartesianTarget Require Computations NbePerLevels NbePerIrrel NbePerExt NbePerSym
  NbePerTransitivity NbePerLaws NbeFundamental.
From Loquat.CartesianTarget Require CofStability DimStability Renaming
  Substitution DimConv SubjectReduction Determinism Fuel FuelLaws EvalRen
  EvalStageExt EvalStage EvalSimilar EvalSubstOrder EvalSubstSup LiftFuel
  LiftReadback.

Print Assumptions Loquat.CartesianTarget.Fuel.fuel_mono.
Print Assumptions Loquat.CartesianTarget.FuelLaws.norm_fuel_irrel.
Print Assumptions Loquat.CartesianTarget.EvalRen.eval_rd_ren.
Print Assumptions Loquat.CartesianTarget.EvalRen.readback_vren.
Print Assumptions Loquat.CartesianTarget.EvalRen.readback_ty_renv.
Print Assumptions Loquat.CartesianTarget.EvalStageExt.eval_vrel.
Print Assumptions Loquat.CartesianTarget.EvalStageExt.env_erel.
Print Assumptions Loquat.CartesianTarget.EvalStage.eval_nat.
Print Assumptions Loquat.CartesianTarget.EvalStage.eval_stage.
Print Assumptions Loquat.CartesianTarget.EvalSimilar.eval_sim.
Print Assumptions Loquat.CartesianTarget.EvalSimilar.eval_ren_sim.
Print Assumptions Loquat.CartesianTarget.EvalSimilar.eval_dsubst_sim.
Print Assumptions Loquat.CartesianTarget.EvalSimilar.readback_sim.
Print Assumptions Loquat.CartesianTarget.EvalSubstOrder.eval_sub.
Print Assumptions Loquat.CartesianTarget.EvalSubstOrder.eval_subst_sub.
Print Assumptions Loquat.CartesianTarget.EvalSubstSup.eval_sup.
Print Assumptions Loquat.CartesianTarget.EvalSubstSup.eval_subst_sup.
Print Assumptions Loquat.CartesianTarget.LiftFuel.lift_fuel_mono.
Print Assumptions Loquat.CartesianTarget.LiftReadback.readback_code_lift.
Print Assumptions Loquat.CartesianTarget.LiftReadback.readback_u_lift.
Print Assumptions Loquat.CartesianTarget.Computations.cle_eval.
Print Assumptions Loquat.CartesianTarget.Computations.readback_cle.
Print Assumptions Loquat.CartesianTarget.Computations.readback_comp_unique.
Print Assumptions Loquat.CartesianTarget.NbePerLevels.teq_cumu.
Print Assumptions Loquat.CartesianTarget.NbePerIrrel.teq_irrel.
Print Assumptions Loquat.CartesianTarget.NbePerIrrel.teq_irrel_lvl.
Print Assumptions Loquat.CartesianTarget.NbePerExt.teq_ext.
Print Assumptions Loquat.CartesianTarget.NbePerSym.teq_sym.
Print Assumptions Loquat.CartesianTarget.NbePerTransitivity.teq_trans.
Print Assumptions Loquat.CartesianTarget.NbePerLaws.uels_laws.
Print Assumptions Loquat.CartesianTarget.NbeFundamental.cfundamental.
Print Assumptions Loquat.CartesianTarget.CofStability.judg_cof_le.
Print Assumptions Loquat.CartesianTarget.CofStability.has_ty_cof_cut.
Print Assumptions Loquat.CartesianTarget.DimStability.judg_dsubst.
Print Assumptions Loquat.CartesianTarget.DimStability.has_ty_dsubst1.
Print Assumptions Loquat.CartesianTarget.Renaming.judg_ren.
Print Assumptions Loquat.CartesianTarget.Renaming.has_ty_weaken.
Print Assumptions Loquat.CartesianTarget.Substitution.judg_subst.
Print Assumptions Loquat.CartesianTarget.Substitution.has_ty_subst1.
Print Assumptions Loquat.CartesianTarget.DimConv.judg_dsubst_conv.
Print Assumptions Loquat.CartesianTarget.SubjectReduction.red_tm_eq.
Print Assumptions Loquat.CartesianTarget.SubjectReduction.reds_tm_eq.
Print Assumptions Loquat.CartesianTarget.Determinism.red_det.

From Loquat.CartesianTarget Require NbeCompleteness NbeDistinct.

Print Assumptions Loquat.CartesianTarget.NbeCompleteness.nbe_complete.
Print Assumptions Loquat.CartesianTarget.NbeCompleteness.nbe_norm.
Print Assumptions Loquat.CartesianTarget.NbeCompleteness.nbe_complete_ty.
Print Assumptions Loquat.CartesianTarget.NbeCompleteness.nbe_norm_ty.
Print Assumptions Loquat.CartesianTarget.NbeDistinct.ty_eq_former.
Print Assumptions Loquat.CartesianTarget.NbeDistinct.ty_eq_U_level.
Print Assumptions Loquat.CartesianTarget.NbeDistinct.ty_eq_id_path.
Print Assumptions Loquat.CartesianTarget.NbeDistinct.ty_eq_empty_unit.
Print Assumptions Loquat.CartesianTarget.NbeDistinct.ty_eq_nat_sum.

From Loquat.CartesianTarget Require NfOfInv NfOfNbe.

Print Assumptions Loquat.CartesianTarget.NfOf.nf_of_typed_all.
Print Assumptions Loquat.CartesianTarget.NfOfNbe.nbety_unique.
Print Assumptions Loquat.CartesianTarget.NfOfNbe.nbety_ctx.
Print Assumptions Loquat.CartesianTarget.NfOfNbe.cenv_per_ren.
Print Assumptions Loquat.CartesianTarget.NfOfNbe.nbety_ren.
Print Assumptions Loquat.CartesianTarget.NfOfInvNe.ne_of_inv.
Print Assumptions Loquat.CartesianTarget.NfOfInv.nf_of_inv.
Print Assumptions Loquat.CartesianTarget.NfOfInv.nfty_of_inv.

From Loquat.CartesianTarget Require NfOfCtx NfOfRen.

Print Assumptions Loquat.CartesianTarget.NfOfCtx.nf_of_ctx_all.
Print Assumptions Loquat.CartesianTarget.NfOfRen.nf_of_ren_all.

From Loquat.CartesianTarget Require NfOfClauses NfOfUnique.

Print Assumptions Loquat.CartesianTarget.NfOfClauses.tm_eq_clauses.
Print Assumptions Loquat.CartesianTarget.NfOfClauses.ty_eq_clauses.
Print Assumptions Loquat.CartesianTarget.NfOfClauses.com_stuck_eq.
Print Assumptions Loquat.CartesianTarget.NfOfUnique.nf_of_unique_all.

From Loquat.CartesianTarget Require GluingKanAll.

Print Assumptions Loquat.CartesianTarget.GluingKanAll.gkan_all.
Print Assumptions Loquat.CartesianTarget.GluingKanAll.gsem_T_com.

From Loquat.CartesianTarget Require GluingS1indRule.

Print Assumptions Loquat.CartesianTarget.GluingS1indRule.gsem_T_s1ind.

From Loquat.CartesianTarget Require GluingBaseRules GluingEmptyrec.

Print Assumptions Loquat.CartesianTarget.GluingBaseRules.gsem_T_succ.
Print Assumptions Loquat.CartesianTarget.GluingBaseRules.gsem_T_cnat.
Print Assumptions Loquat.CartesianTarget.GluingBaseRules.gsem_T_cempty.
Print Assumptions Loquat.CartesianTarget.GluingBaseRules.gsem_T_cunit.
Print Assumptions Loquat.CartesianTarget.GluingEmptyrec.gsem_T_emptyrec.

From Loquat.CartesianTarget Require GluingSumRules.

Print Assumptions Loquat.CartesianTarget.GluingSumRules.gsem_W_sum.
Print Assumptions Loquat.CartesianTarget.GluingSumRules.gsem_T_inl.
Print Assumptions Loquat.CartesianTarget.GluingSumRules.gsem_T_inr.
Print Assumptions Loquat.CartesianTarget.GluingSumRules.gsem_T_csum.

From Loquat.CartesianTarget Require GluingSumrecRule GluingIdRules GluingIdPairRule GluingIdJRule.

Print Assumptions Loquat.CartesianTarget.GluingSumrecRule.gsem_T_sumrec.
Print Assumptions Loquat.CartesianTarget.GluingIdRules.gsem_W_id.
Print Assumptions Loquat.CartesianTarget.GluingIdRules.gsem_T_cid.
Print Assumptions Loquat.CartesianTarget.GluingIdPairRule.gsem_T_idpair.
Print Assumptions Loquat.CartesianTarget.GluingIdJRule.gsem_T_idJ.

From Loquat.CartesianTarget Require GluingFundamental.

Print Assumptions Loquat.CartesianTarget.GluingFundamental.gsem_fundamental.

From Loquat.CartesianTarget Require Soundness.

Print Assumptions Loquat.CartesianTarget.Soundness.genv_vars.
Print Assumptions Loquat.CartesianTarget.Soundness.nf_of_norm.
Print Assumptions Loquat.CartesianTarget.Soundness.nfty_of_normty.
Print Assumptions Loquat.CartesianTarget.Soundness.tm_eq_norm.
Print Assumptions Loquat.CartesianTarget.Soundness.ty_eq_normty.

From Loquat.CartesianTarget Require FaceNormalization.

Print Assumptions Loquat.CartesianTarget.FaceNormalization.nbe_common.
Print Assumptions Loquat.CartesianTarget.FaceNormalization.nbe_common_ty.
Print Assumptions Loquat.CartesianTarget.FaceNormalization.face_nf.
Print Assumptions Loquat.CartesianTarget.FaceNormalization.face_complete.
Print Assumptions Loquat.CartesianTarget.FaceNormalization.face_nf_ty.
Print Assumptions Loquat.CartesianTarget.FaceNormalization.face_complete_ty.

From Loquat.CartesianTarget Require UaTyping.

Print Assumptions Loquat.CartesianTarget.UaTyping.ua_line_typed.
Print Assumptions Loquat.CartesianTarget.UaTyping.ua_end.
Print Assumptions Loquat.CartesianTarget.UaTyping.ua_typed.

From Loquat.CartesianTarget Require UaWeakGlue.

Print Assumptions Loquat.CartesianTarget.UaWeakGlue.has_ty_wglue_path.
Print Assumptions Loquat.CartesianTarget.UaWeakGlue.wglue_path_face.
Print Assumptions Loquat.CartesianTarget.UaWeakGlue.has_ty_wglue_path_line.
Print Assumptions Loquat.CartesianTarget.UaWeakGlue.wglue_path_line_face.

From Loquat.CartesianTarget Require UaUnglue.

Print Assumptions Loquat.CartesianTarget.UaUnglue.has_ty_unglue_fun.
Print Assumptions Loquat.CartesianTarget.UaUnglue.unglue_fun_app.
Print Assumptions Loquat.CartesianTarget.UaUnglue.has_ty_unglue_centre.

From Loquat.CartesianTarget Require UaFiberExtend UaUnglueEquiv.

Print Assumptions Loquat.CartesianTarget.UaFiberExtend.fib_extend_typed.
Print Assumptions Loquat.CartesianTarget.UaUnglueEquiv.unglue_contr_typed.
Print Assumptions Loquat.CartesianTarget.UaUnglueEquiv.unglue_is_equiv_typed.
Print Assumptions Loquat.CartesianTarget.UaUnglueEquiv.unglue_equiv_typed.
Print Assumptions Loquat.CartesianTarget.UaFiberExtend.fib_glue_typed.

From Loquat.CartesianTarget Require UaUnglueFace UaContrExt.

Print Assumptions Loquat.CartesianTarget.UaUnglueFace.unglue_fun_face.
Print Assumptions Loquat.CartesianTarget.UaUnglueFace.unglue_fiber_face.
Print Assumptions Loquat.CartesianTarget.UaUnglueFace.wglue_pair_face.
Print Assumptions Loquat.CartesianTarget.UaUnglueFace.unglue_centre_face.
Print Assumptions Loquat.CartesianTarget.UaContrExt.unglue_contr_ext_typed.
Print Assumptions Loquat.CartesianTarget.UaContrExt.unglue_contr_ext_face.

From Loquat.CartesianTarget Require UaUnglueEquivExt.

Print Assumptions Loquat.CartesianTarget.UaUnglueEquivExt.unglue_is_equiv_ext_typed.
Print Assumptions Loquat.CartesianTarget.UaUnglueEquivExt.unglue_is_equiv_ext_face.
Print Assumptions Loquat.CartesianTarget.UaUnglueEquivExt.unglue_equiv_ext_typed.
Print Assumptions Loquat.CartesianTarget.UaUnglueEquivExt.unglue_equiv_ext_face.

From Loquat.CartesianTarget Require UaEquivSig UaEquivSigContr.

Print Assumptions Loquat.CartesianTarget.UaEquivSig.glue_ext_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivSig.glue_ext_face.
Print Assumptions Loquat.CartesianTarget.UaEquivSigContr.glue_contr_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivSigContr.glue_sig_contr_typed.

From Loquat.CartesianTarget Require UaContrProp.

Print Assumptions Loquat.CartesianTarget.UaContrProp.contr_line_typed.
Print Assumptions Loquat.CartesianTarget.UaContrProp.contr_ext_typed.
Print Assumptions Loquat.CartesianTarget.UaContrProp.pi_contr_ext_typed.
Print Assumptions Loquat.CartesianTarget.UaContrProp.is_equiv_ext_typed.

From Loquat.CartesianTarget Require UaFunLine.

Print Assumptions Loquat.CartesianTarget.UaFunLine.ua_glue_typed.
Print Assumptions Loquat.CartesianTarget.UaFunLine.ua_fun_typed.
Print Assumptions Loquat.CartesianTarget.UaFunLine.ua_fun_end0.
Print Assumptions Loquat.CartesianTarget.UaFunLine.ua_fun_end1.

From Loquat.CartesianTarget Require UaEquivLine.

Print Assumptions Loquat.CartesianTarget.UaEquivLine.ua_is_equiv_coe_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivLine.ua_is_equiv_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivLine.ua_is_equiv_end0.
Print Assumptions Loquat.CartesianTarget.UaEquivLine.ua_is_equiv_end1.
Print Assumptions Loquat.CartesianTarget.UaEquivLine.ua_equiv_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivLine.ua_equiv_end0.
Print Assumptions Loquat.CartesianTarget.UaEquivLine.ua_equiv_end1.

From Loquat.CartesianTarget Require UaEquivSigLeft.

Print Assumptions Loquat.CartesianTarget.UaEquivSigLeft.equiv_contr_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivSigLeft.equiv_sig_contr_typed.

From Loquat.CartesianTarget Require UaPathId.

Print Assumptions Loquat.CartesianTarget.UaPathId.path_to_id_typed.
Print Assumptions Loquat.CartesianTarget.UaPathId.id_to_path_typed.
Print Assumptions Loquat.CartesianTarget.UaPathId.contr_to_id_typed.

From Loquat.CartesianTarget Require UaIdRound.

Print Assumptions Loquat.CartesianTarget.UaIdRound.id_round_typed.

From Loquat.CartesianTarget Require UaPathRound.

Print Assumptions Loquat.CartesianTarget.UaPathRound.path_round_typed.

From Loquat.CartesianTarget Require UaRetract UaEquivId.

Print Assumptions Loquat.CartesianTarget.UaRetract.contr_retract_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivId.contr_from_id_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivId.fib_contr_to_id_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivId.fib_contr_of_id_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivId.is_equiv_to_id_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivId.is_equiv_of_id_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivId.fib_contr_paths_typed.

From Loquat.CartesianTarget Require UaIdExt.

Print Assumptions Loquat.CartesianTarget.UaIdExt.id_ext_typed.
Print Assumptions Loquat.CartesianTarget.UaIdExt.contr_id_ext_typed.
Print Assumptions Loquat.CartesianTarget.UaIdExt.pi_contr_id_ext_typed.
Print Assumptions Loquat.CartesianTarget.UaIdExt.is_equiv_id_ext_typed.

From Loquat.CartesianTarget Require UaEquivIdContr.

Print Assumptions Loquat.CartesianTarget.UaEquivIdContr.equiv_id_line_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivIdContr.equiv_id_sig_contr_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivIdContr.ua_id_typed.

From Loquat.CartesianTarget Require UaIdSym.

Print Assumptions Loquat.CartesianTarget.UaIdSym.id_sym_typed.
Print Assumptions Loquat.CartesianTarget.UaIdSym.id_sym_trefl.

From Loquat.CartesianTarget Require UaIdSymSym UaPathRid.

Print Assumptions Loquat.CartesianTarget.UaIdSymSym.id_sym_sym_typed.
Print Assumptions Loquat.CartesianTarget.UaIdSymSym.id_sym_path_typed.
Print Assumptions Loquat.CartesianTarget.UaPathRid.rid_round_typed.
Print Assumptions Loquat.CartesianTarget.UaPathRid.rpath_round_typed.
Print Assumptions Loquat.CartesianTarget.UaPathRid.contr_to_rid_typed.
Print Assumptions Loquat.CartesianTarget.UaPathRid.contr_from_rid_typed.

From Loquat.CartesianTarget Require UaEquivRid.

Print Assumptions Loquat.CartesianTarget.UaEquivRid.fib_contr_rpaths_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivRid.fib_contr_to_rid_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivRid.fib_contr_of_rid_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivRid.is_equiv_to_rid_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivRid.is_equiv_of_rid_typed.

From Loquat.CartesianTarget Require UaRidExt.

Print Assumptions Loquat.CartesianTarget.UaRidExt.rcontr_id_ext_typed.
Print Assumptions Loquat.CartesianTarget.UaRidExt.pi_rcontr_id_ext_typed.
Print Assumptions Loquat.CartesianTarget.UaRidExt.is_equiv_paths_rid_typed.
Print Assumptions Loquat.CartesianTarget.UaRidExt.is_equiv_rid_ext_typed.

From Loquat.CartesianTarget Require UaEquivRidContr.

Print Assumptions Loquat.CartesianTarget.UaEquivRidContr.equiv_rid_line_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivRidContr.equiv_rid_sig_contr_typed.
Print Assumptions Loquat.CartesianTarget.UaEquivRidContr.ua_rid_typed.

From Loquat.CartesianTarget Require Consistency ConsistencyEmpty.

Print Assumptions Loquat.CartesianTarget.Consistency.consistency.
Print Assumptions Loquat.CartesianTarget.ConsistencyEmpty.consistency_empty.

(** * Certificates of the Norm cells of section 7 *)

From Loquat.Certificates Require NormCubical.

Print Assumptions Loquat.Certificates.NormCubical.C1b.normalizing.
Print Assumptions Loquat.Certificates.NormCubical.C1bSNe.normalizing.
Print Assumptions Loquat.Certificates.NormCubical.C1c.normalizing.
Print Assumptions Loquat.Certificates.NormCubical.C2.normalizing.
Print Assumptions Loquat.Certificates.NormCubical.C2Plain.normalizing.
Print Assumptions Loquat.Certificates.NormCubical.C3.normalizing.
Print Assumptions Loquat.Certificates.NormCubical.C4.normalizing.
Print Assumptions Loquat.Certificates.NormCubical.C4SNe.normalizing.
Print Assumptions Loquat.Certificates.NormCubical.C5.normalizing.
