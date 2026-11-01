# Source ledger: CartesianInterval

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianInterval

C1a, the Cartesian interval and its cofibrations, the first sub-row of
C1 in map section 7. Written here, following Angiuli, Brunerie,
Coquand, Harper, Hou (Favonia) and Licata, "Syntax and models of
Cartesian cubical type theory" (MSCS 31, 2021, published version). No
code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianInterval/Syntax.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436) and §2.4 (p. 438); σ-calculus of Abadi et al.; `csubst_dscons_cshift` moved from C1b's `VcomLaws.v`, `dsubst_shift_dim` and `csubst_shift2` from C1c's `ModelReducts.v`; `dsubst_dscons_shift` from C1c's `NbeKanPathLaws.v`, `dup_shift_comp` from C1c's `Induction.v` |
| `CartesianInterval/Entailment.v` | written | Angiuli et al., MSCS 2021, §2.4 (pp. 438–439); transport rule of Riehl and Shulman 2017; fresh-variable rule written here |
| `CartesianInterval/Stability.v` | written | Angiuli et al., MSCS 2021, admissible rules of §2.3 (p. 436) and §2.4 (p. 439); `entails_cshift_bot`, `entails_bot_cons` and `cof_le_tl2` moved from C1b's `Inversion.v` and `CheckerComplete.v`; `cof_le_cut`, `entails_or_r`, `entails_or_l`, `cof_le_mid` and `entails_unshift` moved from C1b's `TypeSplit.v`, `SplitCheck.v` and `CheckerComplete.v`, `cof_le_swap` and `cof_le_swap_shift` from C1c's `Presupposition.v` |
| `CartesianInterval/Semantics.v` | written | Angiuli et al., MSCS 2021, §2.4 (pp. 437–439), formulas as sieves on the cube category; `sat_cshift` moved from C1c's `NbeKanPathLaws.v`, `sat_csubst_dcomp` from C3's `NbeKanS1Read.v` |
| `CartesianInterval/Valuations.v` | written | Angiuli et al., MSCS 2021, §2.4 (pp. 437–439), the cube model at substitutions of constants; moved from C1b and C1c; `sat_dec`, `sat_cbot` and `sat_ctop` moved from C1c's `ModelReducts.v` and `ModelReduction.v` |
| `CartesianInterval/Normal.v` | written | Angiuli et al., MSCS 2021, §2.4; elimination of ∀ written here |
| `CartesianInterval/NormalEquiv.v` | written | Angiuli et al., MSCS 2021, §2.4; elimination of ∀ written here |
| `CartesianInterval/Unify.v` | written | Written here: unification of dimension terms |
| `CartesianInterval/Decision.v` | written | Angiuli et al., MSCS 2021, §2.4 (p. 439) and §1.3 (p. 433); the procedure written here |
| `CartesianInterval/EqnSort.v` | written | Sorting for `Faces.v`, written here |
| `CartesianInterval/Faces.v` | written | Huber, arXiv 1607.04156v2, p. 23 (irreducible cofibrations, before Remark 4.18); `forallb_in_ext` moved from C1b's `VcomLaws.v` and C1c's `FuelOrder.v`; `face_mgu_factor` and `faces_hit` moved from C1b's `VcomNatural.v` |
| `CartesianInterval/FacesCanon.v` | written | canonicity written here, moved from `Faces.v`; `faces_iff` moved from C1b's `NbeComEq.v`; `sat_dvar_csubst`, `decide_stage_sat` and `faces_agree` from C2's, C2-Plain's and C3's `NbeGlueGlue.v`; `ccanon` from C2's, C2-Plain's, C3's and C4's `Domain.v`, `ccanon_agree` from their `NbeGlueGlue.v` and C4's `NbeRbGlue.v`, `decide_agree` and `ccanon_entails` from C2's and C3's `GluingReflectionLaws.v` |
| `CartesianInterval/Instances.v` | written | Huber, arXiv 1607.04156v2, §4, before Theorem 4.3 (pp. 16–17); moved from C1b's `Fundamental.v`, and `sat_nil` from C1b's and C1c's `Normalization.v`, for C1b and C1c |
| `CartesianInterval/InstanceLaws.v` | written | Huber, arXiv 1607.04156v2, §4, before Theorem 4.3 (pp. 16–17), as `Instances.v`; moved from C1b's `NbeRules.v`, `NbeCom.v`, `NbeModel.v`, `NbeSemCom.v`, `NbeSemPaths.v`, `NbeComEq.v` and `VcomTyping.v` and C1c's `NbeSemForm.v`, `NbeSemPath.v`, `NbeSplit.v` and `NbeSemSplit.v`, each law once; `sat_refine` and `sat_entails_nil` from C1b's `NbeNatural.v` and `GluingComBool.v`; `sat_line_stage` and `sat_tube_stage` from C1c's `NbeKanPathLaws.v` |
| `CartesianInterval/StageDecisions.v` | written | Huber, arXiv 1607.04156v2, §4, before Theorem 4.3 (pp. 16–17), as `Instances.v`; moved from `InstanceLaws.v`, which held `decide_entails_iff` from the `NbeSemGlueTy.v` of C2, C2-Plain, C3 and C4, `decide_assoc` and `decide_dcomp` from C2's and C3's `NbePerShiftGlue.v`, C2-Plain's `NbePerShift.v` and C4's `NbeShiftCodes.v`, `decide_sim` from the `NbeSimClo.v` of C2, C3 and C4, `dec_shift` and `decide_comp_on` from the `NbePerGlue.v` and `NbeNeUnglue.v` of C2, C2-Plain and C3, and `decide_call_at`, `decide_call_generic`, `decide_call_point`, `decide_call_entails`, `decide_dsubst`, `line_split`, `entails_nil_sat` and `sat_later_iff` from C2's and C3's `NbeKan.v`, `NbeKanGlueOn.v`, `NbeKanLineGlue.v`, `GluingTypeParts.v`, `NbeKanLineEq.v`, `NbeLineInstance.v` and `NbeKanIcomPrem.v`, `sat_shift_stage`, `sat_later` and `entails_shift_stage` from C2's and C3's `NbeLineStage.v`, and `sat_call_point` and `sat_call_at` from the `NbeKanIcomAlign.v` of C2, C3 and C4 |
| `CartesianInterval/StageCases.v` | written | after C1b's `VcomNatural.v`; a face's unifier as in `Faces.v` (Huber, arXiv 1607.04156v2, p. 23, before Remark 4.18); moved from `NbeComRead.v` of C1c, C2, C3 and C4, which stated `stage_cases`, `face_stage` and `face_stage_sat` alike |
| `CartesianInterval/Unifiers.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.5 (pp. 440–441); Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); moved from C1b's `DimConv.v`, `CtxConv.v`, `KanTyping.v` and `NormalSystems.v`, and `face_solve` and `face_unifier` from C1b's and C1c's `NormalTrees.v`, for C1b and C1c; `face_unifier_shift` from C1b's `GluingComBool.v` and C1c's `ComFaces.v` |
| `CartesianInterval/Stages.v` | written | C1b-SNe's domain; moved from C1b's `Domain.v` and `StageLaws.v`, with C1c's laws of stages, for C1b, C1b-SNe and C1c; `dcomp_subst_seq` moved from C1b's `EvalSubst.v`, `seq_dsubst1` and `seq_line` from C1c's `NbeSemPathLam.v` and `NbeNePath.v`; `seq_dcomp_dscons2` and `seq_line_stage` from C1c's `NbeKanPathLaws.v`; `dup_dscons_seq`, `dup_dcomp_seq` and `dcomp_dup_dup_seq` from C1b's `NbeEnv.v`, `EvalSubst.v` and `NbeComNatural.v`, `dcomp_dup_r_seq`, `seq_dcomp_dup_dshift`, `dcomp_id_dscons_seq` and `seq_dscons_dcomp_dsubst` from C1c's `NbeComStage.v`, `NbeKanFill.v`, `NbeKanPiLaws.v` and `NbeKanPath.v`; `map_csubst_ext` and `map_csubst_comp` from C1c's `GluingValid.v`; `map_csubst_id` written for C1b and C1c, whose proofs restated it inline; `seq_trans`, `dsubst_dcomp2` and `seq_dcomp_id` from C3's `NbeKanS1Read.v`; `seq_dvar_cons` and `csubst_line_dvar` from C2's and C3's `NbeLineInstance.v`, `seq_later_cons` and `seq_shift_cons` from their `NbeKanIcomPrem.v`, `seq_later_line` from their `NbeKanAlignTube.v` |
| `CartesianInterval/SyntaxDec.v` | written | `dim_dec` and `cof_dec` moved from C1b's `SyntaxDec.v`, for C1b, C1b-SNe and C1c |
