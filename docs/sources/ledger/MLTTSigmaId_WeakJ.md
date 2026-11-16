# Source ledger: MLTTSigmaId_WeakJ

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## MLTTSigmaId_WeakJ

D2-W, the variant of D2 with weak J. Its Spec is D2's, restated in
`MLTTSigmaId_WeakJ/`, so it is adapted from LogRel-Coq at `9ca549d553bd41a6c00efb0655d23fa9a8dabd48`,
MIT, notice in `licenses/LogRel-Coq.txt`, as D2's files adapt it.
Weak J is written here: J's computation rule and reductions are
removed, so J is neutral, and the term `tIdElimComp` proves the
computation rule propositionally. D1's files that do not mention terms
are imported from `LibLogRel`, as for D2.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTSigmaId_WeakJ/AutoSubst/Ast.v` | adapted | `MLTTSigmaId/AutoSubst/Ast.v` [1] |
| `MLTTSigmaId_WeakJ/AutoSubst/AstSubst.v` | adapted | `MLTTSigmaId/AutoSubst/AstSubst.v`, from the same file; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/AutoSubst/AstExt.v` | adapted | `MLTTSigmaId/AutoSubst/AstExt.v`, from the same file; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/AutoSubst/AstComp.v` | adapted | `MLTTSigmaId/AutoSubst/AstComp.v`, from the same file; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/AutoSubst/AstCompSubst.v` | adapted | `MLTTSigmaId/AutoSubst/AstCompSubst.v`, from the same file; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/AutoSubst/AstLaws.v` | adapted | `MLTTSigmaId/AutoSubst/AstLaws.v`, from the same file; the cases of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/AutoSubst/AstNotations.v` | adapted | `MLTTSigmaId/AutoSubst/AstNotations.v`, from the same file |
| `MLTTSigmaId_WeakJ/AutoSubst/Extra.v` | adapted | `MLTTSigmaId/AutoSubst/Extra.v`, from LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d` [2] |
| `MLTTSigmaId_WeakJ/Syntax/Context.v` | ported | LogRel-Coq `theories/Syntax/Context.v` at `9ca549d` |
| `MLTTSigmaId_WeakJ/Notations.v` | adapted | `MLTTSigmaId/Notations.v`, from LogRel-Coq `theories/Notations.v` at `9ca549d` [3] |
| `MLTTSigmaId_WeakJ/Syntax/NormalForms.v` | adapted | `MLTTSigmaId/Syntax/NormalForms.v` and `MLTTSigmaId/Syntax/NormalFormsCanonical.v`, from LogRel-Coq `theories/Syntax/NormalForms.v` at `9ca549d` [4] |
| `MLTTSigmaId_WeakJ/Syntax/NormalFormsRen.v` | adapted | `MLTTSigmaId/Syntax/NormalFormsRen.v`, from the same file; `isPair_ren`, which nothing used, deleted on 2026-11-04 |
| `MLTTSigmaId_WeakJ/Syntax/Weakening.v` | adapted | `MLTTSigmaId/Syntax/Weakening.v`, from LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d`; `wk_up_ren`, which nothing used, deleted on 2026-11-04 |
| `MLTTSigmaId_WeakJ/Syntax/WeakeningSimpl.v` | adapted | `MLTTSigmaId/Syntax/WeakeningSimpl.v`, from the same file; `isPair_ren_wl`, which nothing used, deleted on 2026-11-04 |
| `MLTTSigmaId_WeakJ/Syntax/WeakeningLemmas.v` | adapted | `MLTTSigmaId/Syntax/WeakeningLemmas.v`, from the same file; `wk_idElimComp` written here; since 2026-11-04 `wk_prod`, `wk_lam`, `wk_sig`, `wk_pair`, `wk_fst`, `wk_snd`, `wk_Id`, `wk_refl` and `wk_idElim` are `LibLogRel/Syntax/PiLaws.v`'s and `Syntax/SigIdLaws.v`'s, named here, and the unused `wk_arr` and `wk_comp` are deleted |
| `MLTTSigmaId_WeakJ/Syntax/UntypedReduction.v` | adapted | `MLTTSigmaId/Syntax/UntypedReduction.v`, from LogRel-Coq `theories/Syntax/UntypedReduction.v` at `9ca549d` [5] |
| `MLTTSigmaId_WeakJ/Syntax/UntypedReductionLemmas.v` | adapted | `MLTTSigmaId/Syntax/UntypedReductionLemmas.v`, from the same file; `redalg_idElim` removed; `eta_expand_beta`, `eta_expand_beta_inv`, `eta_expand_fst_inv` and `eta_expand_snd_inv`, which nothing used, deleted on 2026-11-04 |
| `MLTTSigmaId_WeakJ/Syntax/All.v` | adapted | `MLTTSigmaId/Syntax/All.v`, from LogRel-Coq `theories/Syntax/All.v` at `9ca549d` |
| `MLTTSigmaId_WeakJ/DeclarativeTyping.v` | adapted | `MLTTSigmaId/DeclarativeTyping.v`, from LogRel-Coq `theories/DeclarativeTyping.v` at `9ca549d` [6] |
| `MLTTSigmaId_WeakJ/DeclarativeInstances.v` | adapted | `MLTTSigmaId/DeclarativeInstances.v`, from the same file [7] |
| `MLTTSigmaId_WeakJ/DeclarativeInduction.v` | adapted | `MLTTSigmaId/DeclarativeInduction.v`, from the same file; the generation data of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Examples.v` | written | `MLTTSigmaId/Examples.v`, with the examples of identity types replaced by those of weak J |
| `MLTTSigmaId_WeakJ/GenericTyping.v` | adapted | `MLTTSigmaId/GenericTyping.v`, from LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [8] |
| `MLTTSigmaId_WeakJ/GenericTypingProperties.v` | adapted | `MLTTSigmaId/GenericTypingProperties.v`, from the same file [9] |
| `MLTTSigmaId_WeakJ/GenericTypingBundle.v` | adapted | `MLTTSigmaId/GenericTypingBundle.v`, from the same file [10] |
| `MLTTSigmaId_WeakJ/GenericTypingRenToWk.v` | adapted | `MLTTSigmaId/GenericTypingRenToWk.v`, from the same file; since 2026-10-19 the tactics are in `LibLogRel/RenToWk.v` |
| `MLTTSigmaId_WeakJ/GenericDeterminism.v` | adapted | `MLTTSigmaId/GenericDeterminism.v`, from the same file [13] |
| `MLTTSigmaId_WeakJ/GenericAll.v` | adapted | `MLTTSigmaId/GenericAll.v`, from LogRel-Coq `theories/GenericTyping.v` at `9ca549d` |
| `MLTTSigmaId_WeakJ/TypingProperties/WeakeningCases.v` | adapted | `MLTTSigmaId/TypingProperties/WeakeningCases.v` [14] |
| `MLTTSigmaId_WeakJ/TypingProperties/WeakeningCasesIdComp.v` | written | The cases of `typing_wk` for `tIdElimComp` [15] |
| `MLTTSigmaId_WeakJ/TypingProperties/DeclarativeProperties.v` | adapted | `MLTTSigmaId/TypingProperties/DeclarativeProperties.v`, from the same LogRel-Coq file [16] |
| `MLTTSigmaId_WeakJ/TypingProperties/DeclarativeBoundaries.v` | adapted | `MLTTSigmaId/TypingProperties/DeclarativeBoundaries.v`, from the same file |
| `MLTTSigmaId_WeakJ/TypingProperties/WeakDeclarativeInstance.v` | adapted | `MLTTSigmaId/TypingProperties/WeakDeclarativeInstance.v`, from the same file [17] |
| `MLTTSigmaId_WeakJ/TypingProperties/Examples.v` | written | `MLTTSigmaId/TypingProperties/Examples.v`, with weakening of `tIdElimComp` and of its congruence |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Prelude.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Prelude.v` [18] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Universe.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Universe.v`, unchanged but for its imports [19] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Ne.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Ne.v`, unchanged but for its imports [20] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Poly.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Poly.v`, unchanged but for its imports [21] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Pi.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Pi.v`, unchanged but for its imports [22] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Sig.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Sig.v`, unchanged but for its imports [23] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Nat.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Nat.v`, unchanged but for its imports [24] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Empty.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Empty.v`, unchanged but for its imports [25] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Id.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Id.v`, unchanged but for its imports [26] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Def.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Def.v`, unchanged but for its imports [27] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Helper.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/Helper.v`, unchanged but for its imports [28] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Definition/HelperSigId.v` | adapted | `MLTTSigmaId/LogicalRelation/Definition/HelperSigId.v`, unchanged but for its imports [29] |
| `MLTTSigmaId_WeakJ/LogicalRelation.v` | adapted | `MLTTSigmaId/LogicalRelation.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Examples.v` | written | `MLTTSigmaId/LogicalRelation/Examples.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Induction.v` | adapted | `MLTTSigmaId/LogicalRelation/Induction.v`, unchanged but for its imports [30] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Inversion.v` | adapted | `MLTTSigmaId/LogicalRelation/Inversion.v`, unchanged but for its imports [31] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Escape.v` | adapted | `MLTTSigmaId/LogicalRelation/Escape.v`, unchanged but for its imports [32] |
| `MLTTSigmaId_WeakJ/LogicalRelation/IrrelevanceSigId.v` | adapted | `MLTTSigmaId/LogicalRelation/IrrelevanceSigId.v`, unchanged but for its imports [33] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Irrelevance.v` | adapted | `MLTTSigmaId/LogicalRelation/Irrelevance.v`, unchanged but for its imports [34] |
| `MLTTSigmaId_WeakJ/LogicalRelation/SymmetryLemmas.v` | adapted | `MLTTSigmaId/LogicalRelation/SymmetryLemmas.v`, unchanged but for its imports [35] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Symmetry.v` | adapted | `MLTTSigmaId/LogicalRelation/Symmetry.v`, unchanged but for its imports [36] |
| `MLTTSigmaId_WeakJ/LogicalRelation/TransitivityLemmas.v` | adapted | `MLTTSigmaId/LogicalRelation/TransitivityLemmas.v`, unchanged but for its imports [37] |
| `MLTTSigmaId_WeakJ/LogicalRelation/TransitivityLemmasSigId.v` | adapted | `MLTTSigmaId/LogicalRelation/TransitivityLemmasSigId.v`, unchanged but for its imports [38] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Transitivity.v` | adapted | `MLTTSigmaId/LogicalRelation/Transitivity.v`, unchanged but for its imports [39] |
| `MLTTSigmaId_WeakJ/LogicalRelation/TransitivityConsequences.v` | adapted | `MLTTSigmaId/LogicalRelation/TransitivityConsequences.v`, unchanged but for its imports [40] |
| `MLTTSigmaId_WeakJ/LogicalRelation/WeakeningLemmas.v` | adapted | `MLTTSigmaId/LogicalRelation/WeakeningLemmas.v`, unchanged but for its imports; since 2026-11-04 the lemmas are in `LibLogRel/LogRelWeakeningLemmas.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Weakening.v` | adapted | `MLTTSigmaId/LogicalRelation/Weakening.v`, unchanged but for its imports; since 2026-11-04 the lemmas are in `LibLogRel/LogRelWeakening.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/LogicalRelation/NeutralLemmas.v` | adapted | `MLTTSigmaId/LogicalRelation/NeutralLemmas.v`, unchanged but for its imports; since 2026-11-04 the lemmas are in `LibLogRel/LogRelNeutralLemmas.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Neutral.v` | adapted | `MLTTSigmaId/LogicalRelation/Neutral.v`, unchanged but for its imports; since 2026-11-04 the lemmas are in `LibLogRel/LogRelNeutral.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/LogicalRelation/InstKripke.v` | ported | `MLTTSigmaId/LogicalRelation/InstKripke.v`, unchanged but for its imports; since 2026-11-04 the lemmas, with `instKripke` of `Definition/Helper.v`, are in `LibLogRel/LogRelInstKripke.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/LogicalRelation/ReductionLemmas.v` | adapted | `MLTTSigmaId/LogicalRelation/ReductionLemmas.v`, unchanged but for its imports [41] |
| `MLTTSigmaId_WeakJ/LogicalRelation/Reduction.v` | adapted | `MLTTSigmaId/LogicalRelation/Reduction.v`, unchanged but for its imports [42] |
| `MLTTSigmaId_WeakJ/LogicalRelation/NormalRed.v` | adapted | `MLTTSigmaId/LogicalRelation/NormalRed.v`, unchanged but for its imports; since 2026-11-04 the definitions are in `LibLogRel/LogRelNormalRed.v`, which this file re-exports, restating `normRedΣ` and `normRedId` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Properties.v` | adapted | `MLTTSigmaId/LogicalRelation/Properties.v`, unchanged but for its imports |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Application.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Application.v`, unchanged but for its imports; since 2026-11-04 the lemmas are in `LibLogRel/LogRelIntroApplication.v`, which this file re-exports, restating `appcongTerm` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Nat.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Nat.v`, unchanged but for its imports; since 2026-11-04 the lemmas are in `LibLogRel/LogRelIntroNat.v`, which this file re-exports, restating `natElimRedEq` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Empty.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Empty.v`, unchanged but for its imports; since 2026-11-04 the lemmas are in `LibLogRel/LogRelIntroEmpty.v`, which this file re-exports, restating `emptyElimRedEq` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Sigma.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Sigma.v`, unchanged but for its imports; since 2026-11-04 the lemmas are in `LibLogRel/LogRelIntroSigma.v`, which this file re-exports, restating `sndRed` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/SigmaPair.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/SigmaPair.v`, unchanged but for its imports; since 2026-11-04 the lemmas are in `LibLogRel/LogRelIntroSigmaPair.v`, which this file re-exports, restating `sigEtaRed` and `pairCongRed` |
| `MLTTSigmaId_WeakJ/LogicalRelation/Introductions/Id.v` | adapted | `MLTTSigmaId/LogicalRelation/Introductions/Id.v`, with J and `tIdElimComp` reducible by reflection, as neutrals; since 2026-11-04 the lemmas up to `reflCongRed` are in `LibLogRel/LogRelIntroId.v`, which this file re-exports, restating `reflCongRed`, and the unused `reflCongRed'` is deleted |
| `MLTTSigmaId_WeakJ/Validity/Validity.v` | adapted | `MLTTSigmaId/Validity/Validity.v`, unchanged but for its imports; since 2026-11-04 its definitions are in `LibLogRel/ValidityDef.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/Validity/Induction.v` | adapted | `MLTTSigmaId/Validity/Induction.v`, unchanged but for its imports; since 2026-11-04 its definitions are in `LibLogRel/ValidityInduction.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/Validity/Irrelevance.v` | adapted | `MLTTSigmaId/Validity/Irrelevance.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityIrrelevance.v`, which this file re-exports, restating `transValid` |
| `MLTTSigmaId_WeakJ/Validity/IrrelevancePER.v` | adapted | `MLTTSigmaId/Validity/IrrelevancePER.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityIrrelevancePER.v`, which this file re-exports, restating `transValidTm` and declaring the library's five instances, `perValid` transparent so that `iperValidTy`'s type matches the library's |
| `MLTTSigmaId_WeakJ/Validity/Properties.v` | adapted | `MLTTSigmaId/Validity/Properties.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityProperties.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/Validity/Escape.v` | adapted | `MLTTSigmaId/Validity/Escape.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityEscape.v`, which this file re-exports, restating `wkValidTm`, `escapeValidTm` and `substSTm` |
| `MLTTSigmaId_WeakJ/Validity/ValidityTactics.v` | adapted | `MLTTSigmaId/Validity/ValidityTactics.v`, unchanged but for its imports; since 2026-11-04 its tactic and definitions are in `LibLogRel/ValidityTactics.v`, which this file re-exports, declaring the library's three instances of packed validity |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Universe.v` | adapted | `MLTTSigmaId/Validity/Introductions/Universe.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityIntroUniverse.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Var.v` | adapted | `MLTTSigmaId/Validity/Introductions/Var.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityIntroVar.v`, which this file re-exports, restating `varnValid` |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Poly.v` | adapted | `MLTTSigmaId/Validity/Introductions/Poly.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityIntroPoly.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Pi.v` | adapted | `MLTTSigmaId/Validity/Introductions/Pi.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityIntroPi.v`, which this file re-exports, restating `PiValidU` |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Application.v` | adapted | `MLTTSigmaId/Validity/Introductions/Application.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityIntroApplication.v`, which this file re-exports, restating `appValid` |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Lambda.v` | adapted | `MLTTSigmaId/Validity/Introductions/Lambda.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityIntroLambda.v`, which this file re-exports, restating `lamValid` and `betaValid` |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Eta.v` | adapted | `MLTTSigmaId/Validity/Introductions/Eta.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityIntroEta.v`, which this file re-exports, restating `etaValid` |
| `MLTTSigmaId_WeakJ/Validity/Introductions/SimpleArr.v` | adapted | `MLTTSigmaId/Validity/Introductions/SimpleArr.v`, unchanged but for its imports; since 2026-11-04 its lemmas are in `LibLogRel/ValidityIntroSimpleArr.v`, which this file re-exports |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Nat.v` | adapted | `MLTTSigmaId/Validity/Introductions/Nat.v`, unchanged but for its imports; since 2026-11-04 `natValidU` relates its term by `irrLREq` to the reducible universe of `UValid`, LibLogRel's; since 2026-11-13 its lemmas are in `LibLogRel/ValidityIntroNat.v`, which this file re-exports, restating `natElimValid` and `natElimSuccValid` |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Empty.v` | adapted | `MLTTSigmaId/Validity/Introductions/Empty.v`, unchanged but for its imports; since 2026-11-04 `emptyValidU` relates its term by `irrLREq` to the reducible universe of `UValid`, LibLogRel's; since 2026-11-04 its lemmas are in `LibLogRel/ValidityIntroEmpty.v`, which this file re-exports, restating `emptyElimValid` |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Sigma.v` | adapted | `MLTTSigmaId/Validity/Introductions/Sigma.v`, unchanged but for its imports; `substSΣ` and `sigTmEq`, which nothing used, deleted on 2026-11-04; since 2026-11-13 its lemmas are in `LibLogRel/ValidityIntroSigma.v`, which this file re-exports, restating `SigValidU`, `fstValid` and `sndValid` |
| `MLTTSigmaId_WeakJ/Validity/Introductions/SigmaPair.v` | adapted | `MLTTSigmaId/Validity/Introductions/SigmaPair.v`, unchanged but for its imports; since 2026-11-13 its lemmas are in `LibLogRel/ValidityIntroSigmaPair.v`, which this file re-exports, restating `pairCongValid` and `sigEtaValid` |
| `MLTTSigmaId_WeakJ/Validity/Introductions/Id.v` | adapted | `MLTTSigmaId/Validity/Introductions/Id.v`, unchanged but for its imports; since 2026-11-13 its validity lemmas are in `LibLogRel/ValidityIntroId.v`, which this file re-exports, restating `IdValidU` and `reflValid`; `subst_upup_scons2`, `up_twice_subst` and `idElimMotive_Idsubst_eq` deleted on 2026-11-15, as D2's |
| `MLTTSigmaId_WeakJ/Validity/Introductions/IdElim.v` | adapted | `MLTTSigmaId/Validity/Introductions/IdElim.v`, with the validity of `tIdElimComp` in place of J's computation rule; `subst_subst_twice`, which nothing used, deleted on 2026-11-04; `IdElimValid`'s proof moved to `LibLogRel/ValidityIntroIdElim.v` on 2026-11-15, as D2's; since 2026-11-15 `IdElimCompValid` rewrites with that file's `up_twice_subst` and `idElimMotive_Idsubst_eq` and `LibLogRel/Syntax/SubstLemmas.v`'s `subst_upup_scons2` |
| `MLTTSigmaId_WeakJ/Fundamental/CasesId.v` | written | The cases of `tIdElimComp`, in place of D2's `FundTmEqIdElimRefl` in `MLTTSigmaId/Fundamental/CasesId.v` [43] |
| `MLTTSigmaId_WeakJ/Fundamental/Fundamental.v` | adapted | `MLTTSigmaId/Fundamental/Fundamental.v`, with the cases of `tIdElimComp` in place of J's computation rule; the proofs of `Fundamental_subst` and `Fundamental_subst_conv` moved to `LibLogRel/FundamentalSubst.v` on 2026-11-15 |
| `MLTTSigmaId_WeakJ/TypingProperties/NormalisationDefinition.v` | adapted | `MLTTSigmaId/TypingProperties/NormalisationDefinition.v` [44] |
| `MLTTSigmaId_WeakJ/TypingProperties/DeepNormDefinition.v` | adapted | `MLTTSigmaId/TypingProperties/DeepNormDefinition.v`, from the same LogRel-Coq file [45] |
| `MLTTSigmaId_WeakJ/TypingProperties/DeepNormProperties.v` | adapted | `MLTTSigmaId/TypingProperties/DeepNormProperties.v`, from the same LogRel-Coq file [46] |
| `MLTTSigmaId_WeakJ/TypingProperties/PropertiesDefinition.v` | adapted | `MLTTSigmaId/TypingProperties/PropertiesDefinition.v` [47] |
| `MLTTSigmaId_WeakJ/TypingProperties/Substitution.v` | adapted | `MLTTSigmaId/TypingProperties/Substitution.v` [48] |
| `MLTTSigmaId_WeakJ/TypingProperties/SubstConsequences.v` | ported | `MLTTSigmaId/TypingProperties/SubstConsequences.v` [49] |
| `MLTTSigmaId_WeakJ/TypingProperties/Stability.v` | ported | `MLTTSigmaId/TypingProperties/Stability.v`, from the same file; unchanged but for its imports; `_stability` and `_convCtxSym` instances of `LibLogRel/SubstStability.v`'s since 2026-11-16 |
| `MLTTSigmaId_WeakJ/TypingProperties/Boundary.v` | adapted | `MLTTSigmaId/TypingProperties/Boundary.v`, from the same file [50] |
| `MLTTSigmaId_WeakJ/TypingProperties/ConvCtx.v` | adapted | `MLTTSigmaId/TypingProperties/ConvCtx.v`, from the same file; unchanged but for its imports; `conv_well_subst`, which nothing used, deleted on 2026-11-04 |
| `MLTTSigmaId_WeakJ/TypingProperties/TypeConstructors.v` | adapted | `MLTTSigmaId/TypingProperties/TypeConstructors.v` [51] |
| `MLTTSigmaId_WeakJ/TypingProperties/TypeInjectivity.v` | adapted | `MLTTSigmaId/TypingProperties/TypeInjectivity.v` [52] |
| `MLTTSigmaId_WeakJ/TypingProperties/SubjectReduction.v` | adapted | `MLTTSigmaId/TypingProperties/SubjectReduction.v`, from the same file; the cases of J removed; `subject_reduction_raw` and `subject_reduction_raw_ty`, which nothing used, deleted on 2026-11-04 |
| `MLTTSigmaId_WeakJ/TypingProperties/NormalisationInstance.v` | adapted | `MLTTSigmaId/TypingProperties/NormalisationInstance.v` [53] |
| `MLTTSigmaId_WeakJ/TypingProperties/Normalisation.v` | adapted | `MLTTSigmaId/TypingProperties/Normalisation.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/TypingProperties/NeutralConv.v` | adapted | `MLTTSigmaId/TypingProperties/NeutralConv.v` [54] |
| `MLTTSigmaId_WeakJ/TypingProperties/NeutralConvPER.v` | adapted | `MLTTSigmaId/TypingProperties/NeutralConvPER.v`, from the same file [55] |
| `MLTTSigmaId_WeakJ/TypingProperties/DeclarativeInstance.v` | adapted | `MLTTSigmaId/TypingProperties/DeclarativeInstance.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/TypingProperties/WhClassification.v` | adapted | `MLTTSigmaId/TypingProperties/WhClassification.v` [56] |
| `MLTTSigmaId_WeakJ/AlgorithmicJudgments.v` | adapted | `MLTTSigmaId/AlgorithmicJudgments.v`, from LogRel-Coq `theories/AlgorithmicJudgments.v` at `9ca549d` [57] |
| `MLTTSigmaId_WeakJ/AlgorithmicInstances.v` | adapted | `MLTTSigmaId/AlgorithmicInstances.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/AlgorithmicExamples.v` | written | `MLTTSigmaId/AlgorithmicExamples.v`, with examples of J on `refl` and of `tIdElimComp` |
| `MLTTSigmaId_WeakJ/Algorithmic/Bundled.v` | adapted | `MLTTSigmaId/Algorithmic/Bundled.v`, from LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d` [58] |
| `MLTTSigmaId_WeakJ/Algorithmic/BundledInstances.v` | adapted | `MLTTSigmaId/Algorithmic/BundledInstances.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvInvariants.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariants.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvInvariantsElim.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariantsElim.v`, from the same file; unchanged but for its imports; `neuConvRed_prem0`, which nothing used, deleted on 2026-11-04 |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvInvariantsTerm.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariantsTerm.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvInvariantsSigId.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariantsSigId.v`, from the same file [59] |
| `MLTTSigmaId_WeakJ/Algorithmic/BundledConv.v` | adapted | `MLTTSigmaId/Algorithmic/BundledConv.v`, from the same file; the cases of J and `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvSoundness.v` | adapted | `MLTTSigmaId/Algorithmic/ConvSoundness.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/BundledTyping.v` | adapted | `MLTTSigmaId/Algorithmic/BundledTyping.v`, from the same file; the case of `tIdElimComp` written here |
| `MLTTSigmaId_WeakJ/Algorithmic/TypingSoundness.v` | adapted | `MLTTSigmaId/Algorithmic/TypingSoundness.v`, from the same file; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/Soundness.v` | written | `MLTTSigmaId/Algorithmic/Soundness.v`; unchanged but for its imports |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvWeakening.v` | adapted | `MLTTSigmaId/Algorithmic/ConvWeakening.v` [60] |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvProperties.v` | adapted | `MLTTSigmaId/Algorithmic/ConvProperties.v` [61] |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvConv.v` | adapted | `MLTTSigmaId/Algorithmic/ConvConv.v`, from the same file, its section `AlgoConvConv` up to `bundled_conv_conv` [62] |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvConvAlgo.v` | adapted | `MLTTSigmaId/Algorithmic/ConvConvAlgo.v`, from the same section, its corollary `algo_conv_conv` [63] |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvSymmetry.v` | adapted | `MLTTSigmaId/Algorithmic/ConvSymmetry.v` [64] |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvTransitivity.v` | adapted | `MLTTSigmaId/Algorithmic/ConvTransitivity.v`, from the same file, its section `Transitivity` [65] |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvInstances.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInstances.v` [66] |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvNeuInstance.v` | adapted | `MLTTSigmaId/Algorithmic/ConvNeuInstance.v`, from the same module from `ConvNeuAlgProperties` [67] |
| `MLTTSigmaId_WeakJ/Algorithmic/IntermediateConv.v` | adapted | `MLTTSigmaId/Algorithmic/IntermediateConv.v` [68] |
| `MLTTSigmaId_WeakJ/Algorithmic/IntermediateInstance.v` | adapted | `MLTTSigmaId/Algorithmic/IntermediateInstance.v`, from the same module from `RedTermIntProperties` [69] |
| `MLTTSigmaId_WeakJ/Algorithmic/ConvCompleteness.v` | adapted | `MLTTSigmaId/Algorithmic/ConvCompleteness.v` [70] |
| `MLTTSigmaId_WeakJ/Algorithmic/TypingWeakening.v` | adapted | `MLTTSigmaId/Algorithmic/TypingWeakening.v` [71] |
| `MLTTSigmaId_WeakJ/Algorithmic/TypingShapes.v` | adapted | `MLTTSigmaId/Algorithmic/TypingShapes.v`, from the same file, its sections `SmallLarge` and `InferShape` [72] |
| `MLTTSigmaId_WeakJ/Algorithmic/AlgorithmicTyping.v` | adapted | `MLTTSigmaId/Algorithmic/AlgorithmicTyping.v` [73] |
| `MLTTSigmaId_WeakJ/Algorithmic/AlgorithmicInstance.v` | adapted | `MLTTSigmaId/Algorithmic/AlgorithmicInstance.v`, from the same module from `RedTermAlgProperties` [74] |
| `MLTTSigmaId_WeakJ/Algorithmic/TypingCompleteness.v` | written | `MLTTSigmaId/Algorithmic/TypingCompleteness.v`, following LogRel-Coq `theories/Decidability.v` at `9ca549d` [75] |
| `MLTTSigmaId_WeakJ/Algorithmic/DeepNormalisation.v` | adapted | `MLTTSigmaId/Algorithmic/DeepNormalisation.v` [76] |
| `MLTTSigmaId_WeakJ/Checker/DecisionBasics.v` | written | `MLTTSigmaId/Checker/DecisionBasics.v`, following LogRel-Coq `theories/Checkers/Termination.v` at `9ca549d` [77] |
| `MLTTSigmaId_WeakJ/Checker/ConvDecision.v` | written | `MLTTSigmaId/Checker/ConvDecision.v` [78] |
| `MLTTSigmaId_WeakJ/Checker/ConvDecisionClosed.v` | written | `MLTTSigmaId/Checker/ConvDecisionClosed.v`, following LogRel-Coq `theories/Decidability.v` at `9ca549d` [79] |
| `MLTTSigmaId_WeakJ/Checker/TypingDecision.v` | written | `MLTTSigmaId/Checker/TypingDecision.v` [80] |
| `MLTTSigmaId_WeakJ/Checker/Decidability.v` | written | `MLTTSigmaId/Checker/Decidability.v`, following LogRel-Coq `theories/Decidability.v` at `9ca549d` [81] |

Notes, continuing the Follows cell of the row marked with their number:

1. `MLTTSigmaId_WeakJ/AutoSubst/Ast.v`: from LogRel-Coq `theories/AutoSubst/Ast.v` at `9ca549d` (generated by Autosubst 2); `tIdElimComp` written here in the same form
2. `MLTTSigmaId_WeakJ/AutoSubst/Extra.v`: the parts that mention no terms are in `LibLogRel/AutoSubst/SubstNotations.v`, and the substitution equations that mention no term constructor but the variables in `LibLogRel/Syntax/SubstLemmas.v`, since 2026-10-19 Since 2026-11-04 `subst_arr`, `subst_prod` and `subst_sig` are `LibLogRel/Syntax/PiLaws.v`'s and `Syntax/SigIdLaws.v`'s, named here, with the instance `SigIdLaws_term`, and the unused `arr_ren1` is deleted. Since 2026-11-04 the instance `ElimSuccHypLaws_term` instantiates `LibLogRel/Syntax/ElimSuccLaws.v`'s class; `LogicalRelation/Introductions/Nat.v`'s `liftSubst_singleSubst_eq`, `liftSubst_scons_eq` at `ids`, is deleted, and `Validity/Introductions/Nat.v` rewrites with the latter. Since 2026-11-04 the instance `ElimLaws_term` instantiates `LibLogRel/Syntax/ElimLaws.v`'s class.; the notations `comp` and `idterm`, which nothing used, deleted on 2026-11-04
3. `MLTTSigmaId_WeakJ/Notations.v`: the classes and their notations are in `LibLogRel/JudgmentNotations.v` since 2026-10-19, named here for the terms by abbreviations, as is `class`
4. `MLTTSigmaId_WeakJ/Syntax/NormalForms.v`: J and `tIdElimComp` neutral whatever their arguments, written here; `isNat_zero`, `isNat_succ`, `isNat_ne`, `isId_refl`, `isId_ne` and `isNat_uniq`, which nothing used, deleted on 2026-11-04. On 2026-11-15 it took in the canonical forms of `Syntax/NormalFormsCanonical.v`, removed that day: once their stacks (`dest_entry`, `ty_entry`, `nat_entry`, `zip1`, `stack`, `zip`), which nothing used and from which D2-W had removed J, were deleted, that file was D2's but for the terms; `not_can_whne` and `not_whne_can`, which nothing used, had been deleted on 2026-11-04
5. `MLTTSigmaId_WeakJ/Syntax/UntypedReduction.v`: J's reductions removed; `red_whne` and `cored`, which nothing used, deleted on 2026-11-04; its tactic `inv_whne`, which shadowed `Syntax/NormalForms.v`'s, deleted on 2026-11-05, `whnf_nored` proved from `whne_nored` as in D3
6. `MLTTSigmaId_WeakJ/DeclarativeTyping.v`: J's computation rule removed, the rules of `tIdElimComp` written here
7. `MLTTSigmaId_WeakJ/DeclarativeInstances.v`: the neutral conversion of J, comparing its last argument by conversion, and of `tIdElimComp` written here
8. `MLTTSigmaId_WeakJ/GenericTyping.v`: since 2026-10-19 the bundled judgments, the reductions to weak-head normal form, reduction at a class, well-typed substitutions, context conversion and typing and conversion at a class are in `LibLogRel/GenericJudgments.v`; since 2026-10-19 the well-typed functions and pairs in weak-head normal form are in `LibLogRel/WellTypedForms.v`, and this file gives the term formers they take as instances of `LibLogRel/TermFormers.v`
9. `MLTTSigmaId_WeakJ/GenericTypingProperties.v`: the typing field of `tIdElimComp` written here; since 2026-10-19 `WfContextProperties` is in `LibLogRel/GenericProperties.v`, and the fields of `WfTypeProperties`, `TypingProperties`, `ConvTypeProperties` and `ConvTermProperties` that mention no term constructor but the universe are the classes `WfTypeBaseProperties` and `TypingBaseProperties` in `LibLogRel/TypingBaseProperties.v`, `ConvTypeBaseProperties` in `LibLogRel/ConvTypeBaseProperties.v` and `ConvTermBaseProperties` in `LibLogRel/ConvTermBaseProperties.v`, named here for the terms; since 2026-10-19 `WfTypeProperties` and `ConvTypeProperties` are in `LibLogRel/SigIdTypeProperties.v` and `ConvTermProperties` in `LibLogRel/SigIdConvTermProperties.v`, and this file names them for its terms; since 2026-10-19 `TypingProperties` is D2's, in `LibLogRel/SigIdTypingProperties.v`, named here for the terms, and the typing field of `tIdElimComp` is the class `TypingIdElimCompProperties`
10. `MLTTSigmaId_WeakJ/GenericTypingBundle.v`: J's reductions removed, the neutral conversion of J and `tIdElimComp`, and the bundle's field for the typing of `tIdElimComp`, written here; since 2026-10-19 `RedTypeProperties` is in `LibLogRel/RedTypeProperties.v`, and the fields of `ConvNeuProperties` and `RedTermProperties` that mention no term constructor are the classes `ConvNeuBaseProperties` and `RedTermBaseProperties` in `LibLogRel/ConvNeuBaseProperties.v` and `LibLogRel/RedTermBaseProperties.v`, all named here for the terms; since 2026-10-19 the fields of `ConvNeuProperties` but J's are in `LibLogRel/SigIdConvNeuProperties.v`, named here for the terms, and the neutral conversion of J is the class `ConvNeuIdElimProperties`; since 2026-10-19 `RedTermProperties` is in `LibLogRel/SigIdRedTermProperties.v`, named here for the terms. Since 2026-10-22 its field `redty_term` is the class `RedTypeTermProperties` of the same file, a field of the bundle.
13. `MLTTSigmaId_WeakJ/GenericDeterminism.v`: since 2026-10-19 the lemmas `redtm_whnf` to `whredtm_whnf` but `redtmwf_det` are in `LibLogRel/GenericDeterminism.v`, and the instance `WhRedLaws_term` is written here; `isWfFun_isFun`, which nothing used, deleted on 2026-11-04
14. `MLTTSigmaId_WeakJ/TypingProperties/WeakeningCases.v`: from LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d`; the case of J's computation rule removed
15. `MLTTSigmaId_WeakJ/TypingProperties/WeakeningCasesIdComp.v`: in the form of the cases of J in `MLTTSigmaId/TypingProperties/WeakeningCases.v`
16. `MLTTSigmaId_WeakJ/TypingProperties/DeclarativeProperties.v`: the cases of `tIdElimComp` written here
17. `MLTTSigmaId_WeakJ/TypingProperties/WeakDeclarativeInstance.v`: J's reductions removed, the neutral conversion of J and `tIdElimComp`, and the instance `TypingIdElimCompDeclProperties`, written here
18. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Prelude.v`: unchanged but for its imports, without the hint database `logrel`, `LRPack`, `LRPackAdequate`, `LRAdequate`, `WhRedTyRel`, `WhRedTm` and `WhRedTmRel`, which are in `LibLogRel/LogRelPrelude.v` since 2026-10-19; the classes are named here by abbreviations; it re-exports `LibLogRel/LogRelWhRedTy.v` and `LibLogRel/LogRelWhRedTm.v` and gives this system's instance of `WhTypeLaws`; `RedRel`, which nothing used, deleted on 2026-11-04
19. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Universe.v`: since 2026-10-19 the levels, the records `URedTy`, `URedTm` and `URedTmEq`, and `URedTy.wfCtx` are in `LibLogRel/LogRelUniverse.v`, and the records are named here by abbreviations; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`, and of terms in `LibLogRel/LogRelWhRedTm.v`; `level_unique'`, which nothing used, deleted on 2026-11-04
20. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Ne.v`: since 2026-10-19 the records `neRedTy`, `neRedTmEq` and `NeNf.RedTmEq` and the lemma `NeNf.conv_` are in `LibLogRel/LogRelNe.v`, and `neRedTy` is named here by an abbreviation; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`, and of terms in `LibLogRel/LogRelWhRedTm.v`
21. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Poly.v`: since 2026-10-19 its packs are in `LibLogRel/LogRelPoly.v`, which this file re-exports
22. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Pi.v`: since 2026-10-19 its definitions are in `LibLogRel/LogRelPi.v`, which this file re-exports, and they are named here by abbreviations; since 2026-10-19 the access to weak-head normal forms of its terms is in `LibLogRel/LogRelWhRedTmHelper.v`
23. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Sig.v`: since 2026-10-19 its definitions are in `LibLogRel/LogRelSig.v`, which this file re-exports, and they are named here by abbreviations; since 2026-10-19 the access to weak-head normal forms of its terms is in `LibLogRel/LogRelWhRedTmHelper.v`
24. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Nat.v`: since 2026-10-19 its record `NatRedTy`, the inductive `NatRedTmEq` and `NatPropEq` and their schemes are in `LibLogRel/LogRelNat.v`, which this file re-exports, and they are named here by abbreviations; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`; since 2026-10-19 the access to weak-head normal forms of its terms, with `NatRedTmEqWhRed`, is in `LibLogRel/LogRelWhRedTmHelper.v`
25. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Empty.v`: since 2026-10-19 its records are in `LibLogRel/LogRelEmpty.v`, which this file re-exports, and they are named here by abbreviations; the access to weak-head normal forms of its reducibility of types is in `LibLogRel/LogRelWhRedTy.v`, and of terms in `LibLogRel/LogRelWhRedTm.v`
26. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Id.v`: since 2026-10-19 its records and `IdPropEq` are in `LibLogRel/LogRelId.v`, which this file re-exports, and they are named here by abbreviations; since 2026-10-19 the access to weak-head normal forms of its terms is in `LibLogRel/LogRelWhRedTmHelper.v`
27. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Def.v`: since 2026-10-19 its definitions are in `LibLogRel/LogRelDef.v`, which this file re-exports; the term formers they take are the instances given in the system's `GenericTyping.v`; since 2026-10-19 the folding lemmas are in `LibLogRel/LogRelFold.v`, also re-exported, and `redTyRecFwd`, a headline theorem, is restated here
28. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/Helper.v`: since 2026-10-19 the records `PolyRed` and `ParamRedTy`, `PiRedTy`, `SigRedTy`, `LRPi'` and `LRSig'` are in `LibLogRel/LogRelHelper.v`, which this file re-exports; since 2026-10-19 the instance `URedTmEqWhRedRel` is in `LibLogRel/LogRelWhRedTm.v`; since 2026-10-19 the access to weak-head normal forms of `PiRedTy` and its instance of `WhRedTyRel` are in `LibLogRel/LogRelWhRedTyHelper.v`, which this file re-exports; since 2026-10-19 `PiRedTmWhRed` and `PiRedTmWhRedRel` are in `LibLogRel/LogRelWhRedTmHelper.v`, which this file re-exports and whose class `WhTermLaws` it instantiates; since 2026-10-19 it instantiates the class `TermFormerLaws` of `LibLogRel/TermFormerLaws.v`, which transitivity and, since 2026-11-04, the normalized witnesses use; since 2026-11-04 `instKripke` is in `LibLogRel/LogRelInstKripke.v`, which `LogicalRelation/InstKripke.v` re-exports
29. `MLTTSigmaId_WeakJ/LogicalRelation/Definition/HelperSigId.v`: since 2026-10-19 the record `IdRedTy`, with `IdRedTmEq`, `IdPropEq` and `LRId'`, is in `LibLogRel/LogRelHelperId.v`, which this file re-exports; since 2026-10-19 the access to weak-head normal forms of `SigRedTy` and `IdRedTy` and their instances of `WhRedTyRel` are in `LibLogRel/LogRelWhRedTyHelper.v`; since 2026-10-19 `SigRedTmWhRed`, `SigRedTmWhRedRel` and `IdRedTmWhRedRel` are in `LibLogRel/LogRelWhRedTmHelper.v`
30. `MLTTSigmaId_WeakJ/LogicalRelation/Induction.v`: since 2026-10-19 the principles are in `LibLogRel/LogRelInduction.v`, which this file re-exports
31. `MLTTSigmaId_WeakJ/LogicalRelation/Inversion.v`: since 2026-10-19 `whredTyLR`, `whredTmLR` and `whredL_conv` are in `LibLogRel/LogRelEscape.v`, and the inversion by the head of a weak-head normal type in `LibLogRel/LogRelInversion.v`, which this file re-exports with an instance of `TypeHeadLaws`; since 2026-11-04 the inversions at a type former are in `LibLogRel/LogRelInversion.v` too
32. `MLTTSigmaId_WeakJ/LogicalRelation/Escape.v`: since 2026-10-19 its lemmas and the tactic `escape` are in `LibLogRel/LogRelEscape.v`, which this file re-exports, and `escapeTm`, a headline theorem, is restated here
33. `MLTTSigmaId_WeakJ/LogicalRelation/IrrelevanceSigId.v`: since 2026-10-19 the lemmas are in `LibLogRel/LogRelIrrelevanceSigId.v`, which this file re-exports, and `irrΣ` and `irrId`, headline theorems, are restated here
34. `MLTTSigmaId_WeakJ/LogicalRelation/Irrelevance.v`: since 2026-10-19 the lemmas are in `LibLogRel/LogRelIrrelevance.v`, which this file re-exports, and `irrLR` and `cumLR`, headline theorems, are restated here
35. `MLTTSigmaId_WeakJ/LogicalRelation/SymmetryLemmas.v`: since 2026-10-19 the lemmas are in `LibLogRel/LogRelSymmetry.v` (since 2026-10-20 `LogRelSymmetryLemmas.v` and `LogRelSymmetrySigId.v`), which this file re-exports, and `symLRΣ` and `symLRId`, headline theorems, are restated here
36. `MLTTSigmaId_WeakJ/LogicalRelation/Symmetry.v`: since 2026-10-19 the lemmas are in `LibLogRel/LogRelSymmetry.v`, which this file re-exports since 2026-10-20, and `symLR`, a headline theorem, is restated here
37. `MLTTSigmaId_WeakJ/LogicalRelation/TransitivityLemmas.v`: since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivityLemmas.v`, which this file re-exports
38. `MLTTSigmaId_WeakJ/LogicalRelation/TransitivityLemmasSigId.v`: since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivityLemmasSigId.v`, which this file re-exports, and `transLRΣ` and `transLRId`, headline theorems, are restated here
39. `MLTTSigmaId_WeakJ/LogicalRelation/Transitivity.v`: since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivity.v`, which this file re-exports, and `transLR`, a headline theorem, is restated here
40. `MLTTSigmaId_WeakJ/LogicalRelation/TransitivityConsequences.v`: since 2026-10-19 the lemmas are in `LibLogRel/LogRelTransitivityConsequences.v`, which this file re-exports, with the instance `TypeHeadLaws_term` they need; the instances and `perLRTm`, a headline theorem, are restated here
41. `MLTTSigmaId_WeakJ/LogicalRelation/ReductionLemmas.v`: since 2026-10-19 the lemmas are in `LibLogRel/LogRelReductionLemmas.v`, as in D2
42. `MLTTSigmaId_WeakJ/LogicalRelation/Reduction.v`: since 2026-10-19 the lemmas are in `LibLogRel/LogRelReduction.v`, as in D2
43. `MLTTSigmaId_WeakJ/Fundamental/CasesId.v`: with the cases of `tIdElimComp` (`FundTmIdElimComp`, `FundTmEqIdElimComp`) in place of `FundTmEqIdElimRefl`; the cases that do not involve J moved to `LibLogRel/FundamentalCasesId.v` on 2026-11-14, and J's and its congruence's to `LibLogRel/FundamentalCasesIdElim.v` on 2026-11-15, leaving only the cases written here
44. `MLTTSigmaId_WeakJ/TypingProperties/NormalisationDefinition.v`: from LogRel-Coq `theories/TypingProperties/NormalisationDefinition.v` at `9ca549d`; unchanged but for its imports; the record `normalising` is in `LibLogRel/NormalisationDefinition.v` since 2026-10-19 and named here by an abbreviation
45. `MLTTSigmaId_WeakJ/TypingProperties/DeepNormDefinition.v`: the cases of J and `tIdElimComp` as deep neutrals written here
46. `MLTTSigmaId_WeakJ/TypingProperties/DeepNormProperties.v`: the cases of J and `tIdElimComp` written here
47. `MLTTSigmaId_WeakJ/TypingProperties/PropertiesDefinition.v`: from LogRel-Coq `theories/TypingProperties/PropertiesDefinition.v` at `9ca549d`, with the class `DeepNormalisation`; the case of `tIdElimComp` in `ne_view` written here; `TypeReductionComplete`, `ConvNeutralConv`, `Normalisation`, `DeepNormalisation`, `ConvImplies` and `TypingImplies` are in `LibLogRel/PropertiesDefinition.v` since 2026-10-19 and named here by abbreviations
48. `MLTTSigmaId_WeakJ/TypingProperties/Substitution.v`: from LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`; the instance `TypingSubstLogRel`, unchanged but for its imports; the proofs of the four cases of `_typing_subst` moved to `LibLogRel/FundamentalSubstTyping.v` on 2026-11-15
49. `MLTTSigmaId_WeakJ/TypingProperties/SubstConsequences.v`: from LogRel-Coq `theories/TypingProperties/SubstConsequences.v` at `9ca549d`; unchanged but for its imports; `subst_wk`, `well_subst_up`, `id_subst` and `subst_refl` instances of `LibLogRel/SubstBasics.v`'s since 2026-11-16, `subst_wk`, which nothing read, deleted on 2026-11-16; `ctx_refl`, `conv_well_subst1`, `_stability1` and `_conv_well_subst` instances of `LibLogRel/SubstStability.v`'s since 2026-11-16
50. `MLTTSigmaId_WeakJ/TypingProperties/Boundary.v`: the case of J's computation rule removed, the cases of `tIdElimComp` written here; `conv_ctx_refl_l`, which nothing used, deleted on 2026-11-04
51. `MLTTSigmaId_WeakJ/TypingProperties/TypeConstructors.v`: from LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`; unchanged but for its imports
52. `MLTTSigmaId_WeakJ/TypingProperties/TypeInjectivity.v`: from LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d`; unchanged but for its imports; `conv_univ_r`, `red_compl_prod_l` and `red_compl_sig_l`, which nothing used, deleted on 2026-11-04
53. `MLTTSigmaId_WeakJ/TypingProperties/NormalisationInstance.v`: from LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`; J's reduction removed, the neutral conversion of J and `tIdElimComp`, and the instance `TypingIdElimCompNfProperties`, written here
54. `MLTTSigmaId_WeakJ/TypingProperties/NeutralConv.v`: from LogRel-Coq `theories/TypingProperties/NeutralConvProperties.v` at `9ca549d`; J's last argument compared by conversion, the cases of `tIdElimComp` written here; `conv_neu_refl`, which nothing used, deleted on 2026-11-04
55. `MLTTSigmaId_WeakJ/TypingProperties/NeutralConvPER.v`: J's last argument compared by conversion, `idElimComp_ty_conv` and the cases of `tIdElimComp` written here
56. `MLTTSigmaId_WeakJ/TypingProperties/WhClassification.v`: from LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d`, its section `WhClassification`; the lemma `idElimConv` is left out; `fun_isFun`, `sig_isPair`, `nat_isNat`, `empty_isEmpty`, `id_isId`, `neutral_isNeutral` and `isType_ty`, which nothing used, deleted on 2026-11-04
57. `MLTTSigmaId_WeakJ/AlgorithmicJudgments.v`: J's neutral conversion compares its parameters and last argument by conversion, the rules of `tIdElimComp` written here
58. `MLTTSigmaId_WeakJ/Algorithmic/Bundled.v`: unchanged but for its imports
59. `MLTTSigmaId_WeakJ/Algorithmic/ConvInvariantsSigId.v`: the invariants of J, which compare its parameters and last argument by conversion, and of `tIdElimComp` written here
60. `MLTTSigmaId_WeakJ/Algorithmic/ConvWeakening.v`: from LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d`, its section `ConvWk`; the cases of J and `tIdElimComp` written here
61. `MLTTSigmaId_WeakJ/Algorithmic/ConvProperties.v`: from the same file, its sections `AlgoConvWh`, `AlgoConvDet` and `TermTypeConv` and the two expansion lemmas; the cases of J and `tIdElimComp` in `AlgoConvDet` written here
62. `MLTTSigmaId_WeakJ/Algorithmic/ConvConv.v`: the cases of J, which compare its parameters and last argument by conversion, and of `tIdElimComp` written here
63. `MLTTSigmaId_WeakJ/Algorithmic/ConvConvAlgo.v`: unchanged but for its imports
64. `MLTTSigmaId_WeakJ/Algorithmic/ConvSymmetry.v`: from LogRel-Coq `theories/Algorithmic/TypedConvPER.v` at `9ca549d`, its section `Symmetry`; the cases of J, which compare its parameters and last argument by conversion, and of `tIdElimComp` written here
65. `MLTTSigmaId_WeakJ/Algorithmic/ConvTransitivity.v`: the cases of J and `tIdElimComp` written here, and the inversions of neutral conversion widened to `tIdElimComp`
66. `MLTTSigmaId_WeakJ/Algorithmic/ConvInstances.v`: from LogRel-Coq `theories/Algorithmic/TypedConvInstances.v` at `9ca549d`, its module `AlgorithmicConvProperties` up to `ConvTermAlgProperties`; unchanged but for its imports
67. `MLTTSigmaId_WeakJ/Algorithmic/ConvNeuInstance.v`: the cases of J, which compare its parameters and last argument by conversion, and of `tIdElimComp` written here
68. `MLTTSigmaId_WeakJ/Algorithmic/IntermediateConv.v`: from the same file, its module `IntermediateTypingProperties` up to `ConvNeuIntProperties`; the cases of J and `tIdElimComp` in neutral conversion, and the instance `TypingIdElimCompIntProperties`, written here
69. `MLTTSigmaId_WeakJ/Algorithmic/IntermediateInstance.v`: the cases of J's reduction left out
70. `MLTTSigmaId_WeakJ/Algorithmic/ConvCompleteness.v`: from LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, its section `Completeness`; unchanged but for its imports
71. `MLTTSigmaId_WeakJ/Algorithmic/TypingWeakening.v`: from LogRel-Coq `theories/Algorithmic/AlgorithmicTypingProperties.v` at `9ca549d`, its sections `TypingWk` and `AlgoTypingDet`; the cases of `tIdElimComp` written here
72. `MLTTSigmaId_WeakJ/Algorithmic/TypingShapes.v`: unchanged but for its imports
73. `MLTTSigmaId_WeakJ/Algorithmic/AlgorithmicTyping.v`: from the same file, its module `AlgorithmicTypingProperties` up to `TypingAlgProperties`; the instance `TypingIdElimCompAlgProperties`, for `tIdElimComp`, written here
74. `MLTTSigmaId_WeakJ/Algorithmic/AlgorithmicInstance.v`: the cases of J's reduction left out
75. `MLTTSigmaId_WeakJ/Algorithmic/TypingCompleteness.v`: unchanged but for its imports
76. `MLTTSigmaId_WeakJ/Algorithmic/DeepNormalisation.v`: from LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d`; unchanged but for its imports
77. `MLTTSigmaId_WeakJ/Checker/DecisionBasics.v`: unchanged but for its imports
78. `MLTTSigmaId_WeakJ/Checker/ConvDecision.v`: following LogRel-Coq `theories/Checkers/Functions.v` and `theories/Checkers/Termination.v` at `9ca549d`; the case of J, comparing all six arguments, and that of `tIdElimComp` written here
79. `MLTTSigmaId_WeakJ/Checker/ConvDecisionClosed.v`: unchanged but for its imports
80. `MLTTSigmaId_WeakJ/Checker/TypingDecision.v`: following LogRel-Coq `theories/Checkers/Functions.v` and `theories/Checkers/Termination.v` at `9ca549d`; the case of `tIdElimComp` written here
81. `MLTTSigmaId_WeakJ/Checker/Decidability.v`: unchanged but for its imports
