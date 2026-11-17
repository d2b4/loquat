# Source ledger: MLTTTarget

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## MLTTTarget

D5, the target: D4 with unit, booleans and binary sums. Its Spec is
D3's, restated in `MLTTTarget/` with the new formers, so it is adapted
from LogRel-Coq at `9ca549d553bd41a6c00efb0655d23fa9a8dabd48`, MIT,
notice in `licenses/LogRel-Coq.txt`, as D3's files adapt it; unit,
booleans, sums and their codes are written here. D4's context of
axioms is restated over D5's terms, written here following the HoTT
book (Univalent Foundations Program, 2013), as for D4. D1's files that do not
mention terms are imported from `LibLogRel`, as for D3.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTTarget/AutoSubst/Ast.v` | adapted | `MLTTUniverses/AutoSubst/Ast.v` [1] |
| `MLTTTarget/AutoSubst/AstSubst.v` | adapted | `MLTTUniverses/AutoSubst/AstSubst.v`, from the same file; the cases of the new constructors written here |
| `MLTTTarget/AutoSubst/AstExt.v` | adapted | `MLTTUniverses/AutoSubst/AstExt.v`, from the same file; the cases of the new constructors written here |
| `MLTTTarget/AutoSubst/AstComp.v` | adapted | `MLTTUniverses/AutoSubst/AstComp.v`, from the same file; the cases of the new constructors written here |
| `MLTTTarget/AutoSubst/AstCompSubst.v` | adapted | `MLTTUniverses/AutoSubst/AstCompSubst.v`, from the same file; the cases of the new constructors written here |
| `MLTTTarget/AutoSubst/AstLaws.v` | adapted | `MLTTUniverses/AutoSubst/AstLaws.v`, from the same file; the cases of the new constructors written here |
| `MLTTTarget/AutoSubst/AstNotations.v` | adapted | `MLTTUniverses/AutoSubst/AstNotations.v`, from the same file |
| `MLTTTarget/AutoSubst/Extra.v` | adapted | `MLTTUniverses/AutoSubst/Extra.v`, from LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d` [2] |
| `MLTTTarget/Syntax/Context.v` | ported | LogRel-Coq `theories/Syntax/Context.v` at `9ca549d` |
| `MLTTTarget/Notations.v` | adapted | `MLTTUniverses/Notations.v`, from LogRel-Coq `theories/Notations.v` at `9ca549d` [3] |
| `MLTTTarget/Syntax/NormalForms.v` | adapted | `MLTTUniverses/Syntax/NormalForms.v`, from LogRel-Coq `theories/Syntax/NormalForms.v` at `9ca549d`; `isNat_zero`, `isNat_succ`, `isNat_ne`, `isId_refl`, `isId_ne`, `isNat_uniq`, `isBool_uniq` and `isSum_uniq`, which nothing used, deleted on 2026-11-05 [4] |
| `MLTTTarget/Syntax/NormalFormsCanonical.v` | adapted | `MLTTUniverses/Syntax/NormalFormsCanonical.v`, from the same file; `can_whne_exclusive`, `whnf_can_whne`, `not_can_whne` and `not_whne_can`, which nothing used, deleted on 2026-11-05; the stacks (`dest_entry`, `ty_entry`, `nat_entry`, `zip1`, `stack`, `zip`), which nothing used, deleted on 2026-11-15 [5] |
| `MLTTTarget/Syntax/NormalFormsRen.v` | adapted | `MLTTUniverses/Syntax/NormalFormsRen.v`, from the same file; `isBool_ren` and `isSum_ren` written here; `isPair_ren`, which nothing used, deleted on 2026-11-04 |
| `MLTTTarget/Syntax/Weakening.v` | adapted | `MLTTUniverses/Syntax/Weakening.v`, from LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d`; `wk_up_ren`, which nothing used, deleted on 2026-11-04 |
| `MLTTTarget/Syntax/WeakeningSimpl.v` | adapted | `MLTTUniverses/Syntax/WeakeningSimpl.v`, from the same file; `isPair_ren_wl`, which nothing used, deleted on 2026-11-04 |
| `MLTTTarget/Syntax/WeakeningLemmas.v` | adapted | `MLTTUniverses/Syntax/WeakeningLemmas.v`, from the same file; `wk_boolElim` and `wk_sumElim` written here; since 2026-11-04 `wk_prod`, `wk_lam`, `wk_sig`, `wk_pair`, `wk_fst`, `wk_snd`, `wk_Id`, `wk_refl` and `wk_idElim` are `LibLogRel/Syntax/PiLaws.v`'s and `Syntax/SigIdLaws.v`'s, named here, and the unused `wk_arr` and `wk_comp` are deleted |
| `MLTTTarget/Syntax/UntypedReduction.v` | adapted | `MLTTUniverses/Syntax/UntypedReduction.v`, from LogRel-Coq `theories/Syntax/UntypedReduction.v` at `9ca549d`; `red_whne`, which nothing used, deleted on 2026-11-05 [6] |
| `MLTTTarget/Syntax/UntypedReductionLemmas.v` | adapted | `MLTTUniverses/Syntax/UntypedReductionLemmas.v`, from the same file; `redalg_boolElim` and `redalg_sumElim` written here; `eta_expand_beta`, `eta_expand_beta_inv`, `eta_expand_fst_inv` and `eta_expand_snd_inv`, which nothing used, deleted on 2026-11-05 |
| `MLTTTarget/Syntax/All.v` | adapted | `MLTTUniverses/Syntax/All.v`, from LogRel-Coq `theories/Syntax/All.v` at `9ca549d` |
| `MLTTTarget/DeclarativeTyping.v` | adapted | `MLTTUniverses/DeclarativeTyping.v`, from LogRel-Coq `theories/DeclarativeTyping.v` at `9ca549d` [7] |
| `MLTTTarget/DeclarativeInstances.v` | adapted | `MLTTUniverses/DeclarativeInstances.v`, from the same file; its record of typed reduction is LibLogRel's `RedClosureClass` since 2026-11-16 [8] |
| `MLTTTarget/DeclarativeInduction.v` | adapted | `MLTTUniverses/DeclarativeInduction.v`, from the same file [9] |
| `MLTTTarget/Examples.v` | written | `MLTTUniverses/Examples.v`, unchanged but for its imports [10] |
| `MLTTTarget/ExamplesUniverses.v` | written | `MLTTUniverses/ExamplesUniverses.v`, unchanged but for its imports |
| `MLTTTarget/ExamplesUnitBoolSum.v` | written | The rules of unit, booleans, sums and their codes in `MLTTTarget/DeclarativeTyping.v` |
| `MLTTTarget/GenericTyping.v` | adapted | `MLTTUniverses/GenericTyping.v`, from LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [11] |
| `MLTTTarget/GenericTypingProperties.v` | adapted | `MLTTUniverses/GenericTypingProperties.v`, from the same file [12] |
| `MLTTTarget/GenericTypingBundle.v` | adapted | `MLTTUniverses/GenericTypingBundle.v`, from the same file [13] |
| `MLTTTarget/GenericTypingRenToWk.v` | adapted | `MLTTUniverses/GenericTypingRenToWk.v`, from the same file; since 2026-10-19 the tactics are in `LibLogRel/RenToWk.v` |
| `MLTTTarget/GenericConsequences.v` | adapted | `MLTTUniverses/GenericConsequences.v`, from the same file [14] |
| `MLTTTarget/GenericDeterminism.v` | adapted | `MLTTUniverses/GenericDeterminism.v`, from the same file; `isWfFun_isFun`, which nothing used, deleted on 2026-11-05 [21] |
| `MLTTTarget/GenericAll.v` | adapted | `MLTTUniverses/GenericAll.v`, from LogRel-Coq `theories/GenericTyping.v` at `9ca549d` |
| `MLTTTarget/TypingProperties/WeakeningCases.v` | adapted | `MLTTUniverses/TypingProperties/WeakeningCases.v` [15] |
| `MLTTTarget/TypingProperties/WeakeningCasesUniv.v` | written | `MLTTUniverses/TypingProperties/WeakeningCasesUniv.v`, unchanged but for its imports |
| `MLTTTarget/TypingProperties/WeakeningCasesSum.v` | written | The cases of `typing_wk` for booleans and sums [16] |
| `MLTTTarget/TypingProperties/DeclarativeProperties.v` | adapted | `MLTTUniverses/TypingProperties/DeclarativeProperties.v`, from the same LogRel-Coq file [17] |
| `MLTTTarget/TypingProperties/DeclarativeBoundaries.v` | adapted | `MLTTUniverses/TypingProperties/DeclarativeBoundaries.v`, from the same file; the consequences of typed reduction that name no former moved to `LibLogRel/RedClosureProps.v` on 2026-11-16, its weakening staying |
| `MLTTTarget/TypingProperties/WeakDeclarativeInstance.v` | adapted | `MLTTUniverses/TypingProperties/WeakDeclarativeInstance.v`, from the same file; with D3's file, the instance of `LibLogRel/SubstProperties.v`'s `SubstBaseProperties` after the module, merged here on 2026-11-16 from `TypingProperties/SubstitutionBasics.v`, deleted then, whose lemmas were instances of `LibLogRel/SubstBasics.v`'s since 2026-11-16 and whose callers use the library's [18] |
| `MLTTTarget/TypingProperties/SubstitutionPremises.v` | written | The lemmas and tactics before the induction of `MLTTUniverses/TypingProperties/Substitution.v` [20] |
| `MLTTTarget/TypingProperties/Substitution.v` | written | `MLTTUniverses/TypingProperties/Substitution.v`, with the cases of unit, booleans, sums and their codes |
| `MLTTTarget/TypingProperties/Examples.v` | written | `MLTTUniverses/TypingProperties/Examples.v`, with weakening of the eliminator of sums and of η for unit, and substitution into the eliminator of sums |
| `MLTTTarget/Axioms.v` | written | `MLTTUnivalence/Axioms.v`, restated over D5's terms: HoTT book sections 3.5 and 4.4 and Theorem 5.8.4 (resizing as the paragraph after Axiom 3.5.5 states it, the onto half of the axiom; univalence as (v) of Theorem 5.8.4, equivalent to Axiom 2.10.3 by it; Tarski universes); since 2026-11-04 abbreviations of `LibLogRel/UnivalenceAxioms.v`'s definitions, the lemmas proved by it; since 2026-11-04 the instance of `LibLogRel/Syntax/FormerLaws.v` is in `AutoSubst/Extra.v` |
| `MLTTTarget/AxiomsTyping.v` | written | `MLTTUnivalence/AxiomsTyping.v`, at every instance of D5's generic typing interface; since 2026-11-02 `ty_wk1` and `ty_var1` are `LibLogRel/SigIdGenericDerived.v`'s; since 2026-11-04 the proofs are `LibLogRel/UnivalenceAxiomsTyping.v`'s |
| `MLTTTarget/AxiomsWeakening.v` | written | `MLTTUnivalence/Weakening.v` [19] |
| `MLTTTarget/ExamplesAxioms.v` | written | `MLTTUnivalence/Examples.v`, with univalence at the code of a sum |
| `MLTTTarget/Funext.v` | written | `LibLogRel/FunextAxiom.v` and `LibLogRel/FunextAxiomTyping.v` at D5's terms and generic typing interface (HoTT book, section 4.9, Definition 4.9.1) |
| `MLTTTarget/ExamplesFunext.v` | written | Examples of `Funext.v`, with the axiom applied to the constant family of the code of unit over the code of ℕ |
| `MLTTTarget/LogicalRelation/Definition/Unit.v` | written | The unit type's case, in the form of `LibLogRel/LogRelEmptyProp.v`, each side reducible on its own since unit has η |
| `MLTTTarget/LogicalRelation/Definition/Bool.v` | written | The booleans' case, in the form of `LibLogRel/LogRelNatProp.v` with no recursive case |
| `MLTTTarget/LogicalRelation/Definition/Sum.v` | written | The sums' case, in the form of `LibLogRel/LogRelIdProp.v`, with the summands' relations as parameters |
| `MLTTTarget/LogicalRelation/Definition/Def.v` | written | `MLTTUniverses/LogicalRelation/Definition/Def.v`, with the cases of unit, booleans and sums; with it, the names of the cases' data from `LibLogRel`, in a file of their own each until 2026-11-17 |
| `MLTTTarget/LogicalRelation/Examples.v` | written | Two of the examples of `MLTTUniverses/LogicalRelation/Examples.v`, and a sum of the booleans and unit with a left injection into it |
| `MLTTTarget/LogicalRelation/Escape.v` | written | `MLTTUniverses/LogicalRelation/Escape.v`, with the cases of unit, booleans and sums; since 2026-11-14 the shared cases are `LibLogRel/LogRelEscapeCasesProp.v`'s |
| `MLTTTarget/LogicalRelation/Cumulativity.v` | written | `MLTTUniverses/LogicalRelation/Cumulativity.v`, with the cases of unit, booleans and sums |
| `MLTTTarget/LogicalRelation/Irrelevance.v` | written | `MLTTUniverses/LogicalRelation/Irrelevance.v`, with the cases of unit, booleans and sums; since 2026-11-14 the term relations' parts but that of sums are `LibLogRel/LogRelIrrelevancePartsProp.v`'s |
| `MLTTTarget/LogicalRelation/SymmetryCasesUnitBoolSum.v` | written | In the form of `LibLogRel/LogRelSymmetryCasesProp.v`: unit as the empty type, booleans as the natural numbers, sums as identity types |
| `MLTTTarget/LogicalRelation/Symmetry.v` | written | `MLTTUniverses/LogicalRelation/Symmetry.v`, with the cases of unit, booleans and sums |
| `MLTTTarget/LogicalRelation/TransitivityCases.v` | written | `MLTTUniverses/LogicalRelation/TransitivityCases.v`, with the cases of unit, booleans and sums in `LR_rel_equiv` |
| `MLTTTarget/LogicalRelation/TransitivityCasesUnitBoolSum.v` | written | In the form of `LibLogRel/LogRelTransitivityCasesProp.v`: unit as the empty type, booleans as the natural numbers, sums as identity types |
| `MLTTTarget/LogicalRelation/Transitivity.v` | written | `MLTTUniverses/LogicalRelation/Transitivity.v`, with the cases of unit, booleans and sums |
| `MLTTTarget/LogicalRelation/WeakeningCasesUnitBoolSum.v` | written | In the form of `LibLogRel/LogRelWeakeningCasesProp.v`: unit as the empty type, booleans as the natural numbers, sums as identity types |
| `MLTTTarget/LogicalRelation/Weakening.v` | written | `MLTTUniverses/LogicalRelation/Weakening.v`, with the cases of unit, booleans and sums; with it, the renaming laws of this system's formers that `LibLogRel/LogRelWeakeningCasesProp.v` takes, in `WeakeningCases.v` until 2026-11-17 |
| `MLTTTarget/LogicalRelation/Conversion.v` | written | `MLTTUniverses/LogicalRelation/Conversion.v`, unchanged but for its imports |
| `MLTTTarget/LogicalRelation/Reduction.v` | written | `MLTTUniverses/LogicalRelation/Reduction.v`, with the cases of unit, booleans and sums; the shared cases are `LibLogRel/LogRelReductionCasesProp.v`'s; since 2026-11-16 the instance `RedRelLaws_LR` of `LibLogRel/LogRelPropLaws.v`, as in D3 |
| `MLTTTarget/LogicalRelation/NeutralCases.v` | written | `MLTTUniverses/LogicalRelation/NeutralCases.v`, unchanged but for its imports |
| `MLTTTarget/LogicalRelation/NeutralCasesUnitBoolSum.v` | written | In the form of `MLTTTarget/LogicalRelation/NeutralCases.v`: unit as the empty type, booleans as the natural numbers, sums as identity types |
| `MLTTTarget/LogicalRelation/Neutral.v` | written | `MLTTUniverses/LogicalRelation/Neutral.v`, with the cases of unit, booleans and sums; since 2026-11-17 the instance `RedRelWkVar_LR` of `LibLogRel/LogRelPropLaws.v`, as in D3 |
| `MLTTTarget/LogicalRelation/Inversion.v` | written | `MLTTUniverses/LogicalRelation/Inversion.v`, with the cases of unit, booleans and sums and their inversions, the case split and clashes as tactics |
| `MLTTTarget/LogicalRelation/Introductions/Pi.v` | written | `MLTTUniverses/LogicalRelation/Introductions/Pi.v`, unchanged but for its imports; its proofs of what `LibLogRel/LogRelIntroPiProp.v` proves are that library's instances since 2026-11-15, and its other proofs those of `LogRelIntroParamProp.v` and `LogRelIntroParamElimProp.v` since 2026-11-16 |
| `MLTTTarget/LogicalRelation/Introductions/Lambda.v` | written | `MLTTUniverses/LogicalRelation/Introductions/Lambda.v`, unchanged but for its imports; its proofs of what `LibLogRel/LogRelIntroPiProp.v` and `LibLogRel/LogRelIntroLambdaProp.v` prove are those libraries' instances since 2026-11-15, and it reads `LibLogRel/LogRelIntroParamPartsProp.v` since 2026-11-16, as D3's does |
| `MLTTTarget/LogicalRelation/Introductions/Eta.v` | written | `MLTTUniverses/LogicalRelation/Introductions/Eta.v`, unchanged but for its imports; its proofs of what `LibLogRel/LogRelIntroEtaProp.v` proves are that library's instances since 2026-11-15, and `RedTmEq_funext` an instance of `LibLogRel/LogRelIntroFunextProp.v`'s since 2026-11-16 |
| `MLTTTarget/LogicalRelation/Introductions/Universe.v` | written | `MLTTUniverses/LogicalRelation/Introductions/Universe.v`, unchanged but for its imports; the proofs of `RedTmEq_U_conv_lifts` and `RedTmEq_U_intro_red` are `LibLogRel/LogRelIntroUniverseProp.v`'s |
| `MLTTTarget/LogicalRelation/Introductions/Nat.v` | written | `MLTTUniverses/LogicalRelation/Introductions/Nat.v`, unchanged but for its imports; the recursor's proof is `LibLogRel/LogRelIntroNatProp.v`'s, the code's `LibLogRel/LogRelIntroConstCodeProp.v`'s |
| `MLTTTarget/LogicalRelation/Introductions/Empty.v` | written | `MLTTUniverses/LogicalRelation/Introductions/Empty.v`, unchanged but for its imports; the eliminator's proof is `LibLogRel/LogRelIntroEmptyProp.v`'s, the code's `LibLogRel/LogRelIntroConstCodeProp.v`'s |
| `MLTTTarget/LogicalRelation/Introductions/Sigma.v` | written | `MLTTUniverses/LogicalRelation/Introductions/Sigma.v`, unchanged but for its imports; its theorems instances of `LibLogRel/LogRelIntroParamProp.v` and `LogRelIntroParamElimProp.v` since 2026-11-16 |
| `MLTTTarget/LogicalRelation/Introductions/SigmaPair.v` | written | `MLTTUniverses/LogicalRelation/Introductions/SigmaPair.v`, unchanged but for its imports; its proofs of what `LibLogRel/LogRelIntroSigmaPairProp.v` proves are that library's instances since 2026-11-15, and it reads `LibLogRel/LogRelIntroParamPartsProp.v` since 2026-11-16, as D3's does |
| `MLTTTarget/LogicalRelation/Introductions/SigmaEta.v` | written | `MLTTUniverses/LogicalRelation/Introductions/SigmaEta.v`, unchanged but for its imports; its proofs of what `LibLogRel/LogRelIntroSigmaEtaProp.v` proves are that library's instances since 2026-11-15, and `RedTmEq_sig_ext` an instance of `LibLogRel/LogRelIntroSigExtProp.v`'s since 2026-11-16 |
| `MLTTTarget/LogicalRelation/Introductions/Id.v` | written | `MLTTUniverses/LogicalRelation/Introductions/Id.v`, unchanged but for its imports; its proofs of what `LibLogRel/LogRelIntroIdProp.v` proves are that library's instances since 2026-11-15 |
| `MLTTTarget/LogicalRelation/Introductions/IdElim.v` | written | `MLTTUniverses/LogicalRelation/Introductions/IdElim.v`, unchanged but for its imports; the eliminator's proof is `LibLogRel/LogRelIntroIdElimProp.v`'s |
| `MLTTTarget/LogicalRelation/Introductions/Codes.v` | written | `MLTTUniverses/LogicalRelation/Introductions/Codes.v`, unchanged but for its imports; the universe code's proof is `LibLogRel/LogRelIntroConstCodeProp.v`'s, and those of the codes of Π and Σ are `LibLogRel/LogRelIntroCodeParamProp.v`'s |
| `MLTTTarget/LogicalRelation/Introductions/Lift.v` | written | `MLTTUniverses/LogicalRelation/Introductions/Lift.v`, unchanged but for its imports; the lift's proof is `LibLogRel/LogRelIntroLiftProp.v`'s |
| `MLTTTarget/LogicalRelation/Introductions/Unit.v` | written | In the form of `MLTTTarget/LogicalRelation/Introductions/Empty.v` and `Nat.v`, with η for unit; the code's proof is `LibLogRel/LogRelIntroConstCodeProp.v`'s |
| `MLTTTarget/LogicalRelation/Introductions/Bool.v` | written | In the form of `MLTTTarget/LogicalRelation/Introductions/Nat.v` and `Empty.v`; the code's proof is `LibLogRel/LogRelIntroConstCodeProp.v`'s |
| `MLTTTarget/LogicalRelation/Introductions/Sum.v` | written | In the form of `MLTTTarget/LogicalRelation/Introductions/Id.v` |
| `MLTTTarget/LogicalRelation/Introductions/SumElim.v` | written | In the form of `MLTTTarget/LogicalRelation/Introductions/IdElim.v`; split from `Sum.v` |
| `MLTTTarget/Validity/Validity.v` | written | `MLTTUniverses/Validity/Validity.v`, unchanged but for its imports; its definitions abbreviations of `LibLogRel/ValidityProp.v`'s |
| `MLTTTarget/Validity/Properties.v` | written | `MLTTUniverses/Validity/Properties.v`, unchanged but for its imports and for `VCtx_wf`, which D5's files for unit, booleans and sums read and D3 deleted on 2026-11-16; its lemmas instances of `LibLogRel/ValidityProp.v`'s |
| `MLTTTarget/Validity/Escape.v` | written | `MLTTUniverses/Validity/Escape.v`, unchanged but for its imports; its first three lemmas instances of `LibLogRel/ValidityEscapeProp.v`'s |
| `MLTTTarget/Validity/Structural.v` | written | `MLTTUniverses/Validity/Structural.v`, unchanged but for its imports and for `VTyEq_at`, `VTmEq_at`, `VTyEq_ctx`, `VTmEq_ctx`, `VTyEq_ctx_conv` and `VTmEq_ctx_conv`, which D5's files for unit, booleans and sums read and D3 deleted on 2026-11-16; its lemmas instances of `LibLogRel/ValidityStructuralProp.v`'s, and `VTmEq_var` of `ValidityIntroVarProp.v`'s, moved here on 2026-11-17 from D5's `Validity/Introductions/Var.v`, deleted |
| `MLTTTarget/Validity/Substitution.v` | written | `MLTTUniverses/Validity/Substitution.v`, unchanged but for its imports; its lemmas instances of `LibLogRel/ValiditySubstitutionProp.v`'s |
| `MLTTTarget/Validity/Expansion.v` | written | `MLTTUniverses/Validity/Expansion.v`, unchanged but for its imports; its lemmas instances of `LibLogRel/ValidityExpansionProp.v`'s |
| `MLTTTarget/Validity/Introductions/Universe.v` | written | `MLTTUniverses/Validity/Introductions/Universe.v`, unchanged but for its imports; its theorems instances of `LibLogRel/ValidityIntroUniverseProp.v`'s |
| `MLTTTarget/Validity/Introductions/Empty.v` | written | `MLTTUniverses/Validity/Introductions/Empty.v`, unchanged but for its imports; its theorems instances of `LibLogRel/ValidityIntroEmptyProp.v`'s |
| `MLTTTarget/Validity/Introductions/Nat.v` | written | `MLTTUniverses/Validity/Introductions/Nat.v`, unchanged but for its imports, which take `elimSuccHypTy_subst` from `TypingProperties/SubstitutionPremises.v`; its theorems instances of `LibLogRel/ValidityIntroNatProp.v`'s |
| `MLTTTarget/Validity/Introductions/Pi.v` | written | `MLTTUniverses/Validity/Introductions/Pi.v`, unchanged but for its imports; its theorems instances of `LibLogRel/ValidityIntroPiProp.v`'s |
| `MLTTTarget/Validity/Introductions/Lambda.v` | written | `MLTTUniverses/Validity/Introductions/Lambda.v`, unchanged but for its imports; its theorems instances of `LibLogRel/ValidityIntroLambdaProp.v`'s and `ValidityIntroEtaProp.v`'s, `VTmEq_eta` moved here on 2026-11-17 from D5's `Validity/Introductions/Eta.v`, deleted |
| `MLTTTarget/Validity/Introductions/Sigma.v` | written | `MLTTUniverses/Validity/Introductions/Sigma.v`, unchanged but for its imports; its theorems instances of `LibLogRel/ValidityIntroSigmaProp.v`'s, `ValidityIntroPiProp.v`'s and `ValidityIntroSigmaEtaProp.v`'s, `VTmEq_pair_eta` moved here on 2026-11-17 from D5's `Validity/Introductions/SigmaEta.v`, deleted |
| `MLTTTarget/Validity/Introductions/SigmaPair.v` | written | `MLTTUniverses/Validity/Introductions/SigmaPair.v`, unchanged but for its imports; its theorems instances of `LibLogRel/ValidityIntroSigmaPairProp.v`'s |
| `MLTTTarget/Validity/Introductions/Id.v` | written | `MLTTUniverses/Validity/Introductions/Id.v`, unchanged but for its imports; its theorems instances of `LibLogRel/ValidityIntroIdProp.v`'s |
| `MLTTTarget/Validity/Introductions/IdElim.v` | written | `MLTTUniverses/Validity/Introductions/IdElim.v`, unchanged but for its imports; its theorems instances of `LibLogRel/ValidityIntroIdElimProp.v`'s |
| `MLTTTarget/Validity/Introductions/Unit.v` | written | In the form of `MLTTTarget/Validity/Introductions/Nat.v` and `Empty.v`, with η for unit |
| `MLTTTarget/Validity/Introductions/Bool.v` | written | In the form of `MLTTTarget/Validity/Introductions/Nat.v`, without a successor case |
| `MLTTTarget/Validity/Introductions/Sum.v` | written | In the form of `MLTTTarget/Validity/Introductions/Pi.v` and `Bool.v` |
| `MLTTTarget/Validity/Introductions/SumElim.v` | written | In the form of `MLTTTarget/Validity/Introductions/IdElim.v` and `Bool.v`, the branches moved to the right summands' contexts |
| `MLTTTarget/Validity/Introductions/Decoding.v` | written | `MLTTUniverses/Validity/Introductions/Decoding.v`, unchanged but for its imports; its theorems instances of `LibLogRel/ValidityIntroDecodingProp.v`'s |
| `MLTTTarget/Validity/Introductions/LiftCodes.v` | written | `MLTTUniverses/Validity/Introductions/LiftCodes.v`, unchanged but for its imports; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroLiftCodesProp.v`'s |
| `MLTTTarget/Validity/Introductions/CodesUnitBoolSum.v` | written | In the form of `MLTTTarget/Validity/Introductions/Decoding.v` and `LiftCodes.v`, for the codes of unit, booleans and sums |
| `MLTTTarget/Fundamental/Definitions.v` | written | `MLTTUniverses/Fundamental/Definitions.v`, with its imports and with the tactic `fund_up`, which D5's cases for unit, booleans and sums use and which was deleted from D3's on 2026-11-16 |
| `MLTTTarget/Fundamental/CasesUnitBool.v` | written | In the form of `LibLogRel/FundamentalCasesTypingProp.v`, `FundamentalCasesTypingCodesProp.v`, `FundamentalCasesConvProp.v` and `FundamentalCasesConvCodesProp.v`, for unit and booleans |
| `MLTTTarget/Fundamental/CasesSum.v` | written | In the form of `LibLogRel/FundamentalCasesTypingProp.v`, `FundamentalCasesTypingCodesProp.v`, `FundamentalCasesConvProp.v` and `FundamentalCasesConvCodesProp.v`, for sums |
| `MLTTTarget/Fundamental/Fundamental.v` | written | `MLTTUniverses/Fundamental/Fundamental.v`, with the cases of unit, booleans, sums and their codes; since 2026-11-15 its Σ and identity cases are LibLogRel's, as D3's, and `Fundamental/CasesConvSigId.v` is removed; since 2026-11-16 so are its other cases for conversion but those of codes, and `Fundamental/CasesConv.v` is removed; since 2026-11-16 also those of codes, and `Fundamental/CasesConvCodes.v` is removed; since 2026-11-16 also its cases for contexts, types and terms, and `Fundamental/CasesTyping.v` is removed |
| `MLTTTarget/TypingProperties/SubstitutionConv.v` | adapted | `MLTTUniverses/TypingProperties/SubstitutionConv.v`, unchanged but for its imports; `subst_refl` an instance of `LibLogRel/SubstBasics.v`'s since 2026-11-16, deleted on 2026-11-16, its callers using the library's; `typing_subst_conv` and `typing_subst1_conv` instances of `LibLogRel/FundamentalSubstProp.v`'s since 2026-11-16 |
| `MLTTTarget/TypingProperties/TypeConstructors.v` | adapted | `MLTTUniverses/TypingProperties/TypeConstructors.v`, with the cases of unit, booleans and sums; with it, as there, the abbreviations of `LibLogRel/LogRelInstKripkeProp.v`'s lemmas, in `LogicalRelation/InstKripke.v` until 2026-11-17 |
| `MLTTTarget/TypingProperties/Boundary.v` | written | `MLTTUniverses/TypingProperties/Boundary.v`, unchanged but for its imports |
| `MLTTTarget/TypingProperties/SubjectReduction.v` | adapted | `MLTTUniverses/TypingProperties/SubjectReduction.v` up to its section on many steps, with the cases of booleans, sums and their codes |
| `MLTTTarget/TypingProperties/SubjectReductionSteps.v` | adapted | `MLTTUniverses/TypingProperties/SubjectReduction.v`, its section on many steps, unchanged |
| `MLTTTarget/TypingProperties/NormalisationDefinition.v` | adapted | `MLTTUniverses/TypingProperties/NormalisationDefinition.v`, unchanged but for its imports |
| `MLTTTarget/LogicalRelation/Normalising.v` | written | `MLTTUniverses/LogicalRelation/Normalising.v`, with the cases of unit, booleans and sums; the shared cases are `LibLogRel/LogRelNormalisingCasesProp.v`'s |
| `MLTTTarget/TypingProperties/Normalisation.v` | written | `MLTTUniverses/TypingProperties/Normalisation.v`, unchanged but for its imports |
| `MLTTTarget/TypingProperties/NormalisationType.v` | written | `MLTTUniverses/TypingProperties/NormalisationType.v`, unchanged but for its imports |
| `MLTTTarget/AlgorithmicJudgments.v` | adapted | `MLTTUniverses/AlgorithmicJudgments.v`, with the rules of unit, booleans, sums and their codes |
| `MLTTTarget/AlgorithmicInstances.v` | adapted | `MLTTUniverses/AlgorithmicInstances.v`, unchanged but for its imports |
| `MLTTTarget/AlgorithmicExamples.v` | written | `MLTTUniverses/AlgorithmicExamples.v`, unchanged but for its imports |
| `MLTTTarget/AlgorithmicExamplesUnitBoolSum.v` | written | in the form of `MLTTUniverses/AlgorithmicExamples.v` |
| `MLTTTarget/Algorithmic/ConvProperties.v` | adapted | `MLTTUniverses/Algorithmic/ConvProperties.v`, with the cases of unit, booleans, sums and their codes |
| `MLTTTarget/Algorithmic/ConvWeakening.v` | adapted | `MLTTUniverses/Algorithmic/ConvWeakening.v`, with the cases of unit, booleans, sums and their codes |
| `MLTTTarget/Algorithmic/TypingWeakening.v` | adapted | `MLTTUniverses/Algorithmic/TypingWeakening.v`, with the cases of unit, booleans, sums and their codes |
| `MLTTTarget/TypingProperties/Stability.v` | adapted | `MLTTUniverses/TypingProperties/Stability.v`, unchanged but for its imports; `_stability` and `_stability1` instances of `LibLogRel/SubstStability.v`'s since 2026-11-16; with D3's file, the instance of `LibLogRel/SubstProperties.v`'s `SubstTheoremProperties` since 2026-11-16; `ctx_refl`, `_convCtxSym`, `_convCtxTrans` and `_in_ctx_conv_r` deleted on 2026-11-16, their callers using the library's; with D3's file, `elimSuccHyp_well_subst` and `elimSuccHypTy_ty` deleted on 2026-11-16, their callers using `LibLogRel/SubstElimSucc.v`'s, and `elimSuccHypTy_conv`, which the audit lists, an instance of that file's since then, with the instance of its `ElimSuccTypingProperties` written here |
| `MLTTTarget/TypingProperties/ConvCtx.v` | adapted | `MLTTUniverses/TypingProperties/ConvCtx.v`, unchanged but for its imports; `in_ctx_conv_l`, which nothing used, deleted on 2026-11-05; `conv_ctx_trans` by `LibLogRel/SubstStability.v`'s since 2026-11-16; `in_ctx_conv_r` deleted on 2026-11-17, its callers using that file's |
| `MLTTTarget/TypingProperties/TypeUniqueness.v` | written | `MLTTUniverses/TypingProperties/TypeUniqueness.v`, with the case of the code of sums |
| `MLTTTarget/TypingProperties/Consistency.v` | written | following LogRel-Coq `theories/TypingProperties/NormalisationConsequences.v` at `9ca549d`, by the logical relation as `MLTTUniverses/TypingProperties/Consistency.v` and `Canonicity.v`, through `LibLogRel/ConsistencyProp.v`; `bool_canonicity` written here (2026-11-16) |
| `MLTTTarget/Algorithmic/ConvSoundness.v` | adapted | `MLTTUniverses/Algorithmic/ConvSoundness.v`, with the cases of unit, booleans, sums and their codes, and the substitution of the branches of the eliminator of sums |
| `MLTTTarget/Algorithmic/TypingSoundness.v` | adapted | `MLTTUniverses/Algorithmic/TypingSoundness.v`, with the cases of unit, booleans, sums and their codes |
| `MLTTTarget/Algorithmic/ConvConvBasics.v` | written | `MLTTUniverses/Algorithmic/ConvConvBasics.v`, with the positive types of booleans and sums |
| `MLTTTarget/Algorithmic/NeuElimFacts.v` | written | `MLTTUniverses/Algorithmic/NeuElimFacts.v`, with the eliminator of sums |
| `MLTTTarget/Algorithmic/ConvConv.v` | adapted | `MLTTUniverses/Algorithmic/ConvConv.v`, with the cases of unit, booleans, sums and their codes |
| `MLTTTarget/Algorithmic/ConvSymmetry.v` | adapted | `MLTTUniverses/Algorithmic/ConvSymmetry.v`, with the cases of unit, booleans, sums and their codes |
| `MLTTTarget/Algorithmic/ConvTransitivityBasics.v` | written | `MLTTUniverses/Algorithmic/ConvTransitivityBasics.v`, with a term conversion moved to a convertible context and retyped |
| `MLTTTarget/Algorithmic/ConvTransitivity.v` | adapted | `MLTTUniverses/Algorithmic/ConvTransitivity.v`, with the cases of unit, booleans, sums and their codes |
| `MLTTTarget/Algorithmic/IntermediateData.v` | adapted | `MLTTUniverses/Algorithmic/IntermediateData.v`, unchanged but for its imports |
| `MLTTTarget/Algorithmic/IntermediateConv.v` | adapted | `MLTTUniverses/Algorithmic/IntermediateConv.v`, with the fields of unit, booleans, sums and their codes; η for unit by weak-head normalisation |
| `MLTTTarget/Algorithmic/IntermediateNeuStructural.v` | adapted | `MLTTUniverses/Algorithmic/IntermediateNeuStructural.v`, unchanged but for its imports |
| `MLTTTarget/Algorithmic/IntermediateNeu.v` | adapted | `MLTTUniverses/Algorithmic/IntermediateNeu.v`, with the congruences of the eliminators of booleans and sums |
| `MLTTTarget/Algorithmic/IntermediateTyping.v` | adapted | `MLTTUniverses/Algorithmic/IntermediateTyping.v`, with the fields of unit, booleans, sums and their codes |
| `MLTTTarget/Algorithmic/IntermediateInstance.v` | adapted | `MLTTUniverses/Algorithmic/IntermediateInstance.v`, with the fields of unit, booleans, sums and their codes |
| `MLTTTarget/Algorithmic/ConvCompleteness.v` | adapted | `MLTTUniverses/Algorithmic/ConvCompleteness.v`, unchanged but for its imports |
| `MLTTTarget/Algorithmic/TypingCompleteness.v` | written | `MLTTUniverses/Algorithmic/TypingCompleteness.v`, with inferences reduced to booleans |
| `MLTTTarget/TypingProperties/DeepNormDefinition.v` | adapted | `MLTTUniverses/TypingProperties/DeepNormDefinition.v`, with the cases of unit, booleans, sums and their codes |
| `MLTTTarget/Algorithmic/DeepNormalisation.v` | adapted | `MLTTUniverses/Algorithmic/DeepNormalisation.v`, unchanged but for its imports |
| `MLTTTarget/TypingProperties/DeepNormProperties.v` | adapted | `MLTTUniverses/TypingProperties/DeepNormProperties.v`, unchanged but for its imports |
| `MLTTTarget/Checker/DeepNormBounds.v` | written | `MLTTUniverses/Checker/DeepNormBounds.v`, with the heights of the derivations of unit, booleans, sums and their codes |
| `MLTTTarget/Checker/DeepNormType.v` | written | `MLTTUniverses/Checker/DeepNormType.v`, with the cases of unit, booleans, sums and their codes, and transparent, its recursion guarded by `Acc_intro_generator`, so that the deciders compute |
| `MLTTTarget/Checker/DecisionBasics.v` | adapted | `MLTTUniverses/Checker/DecisionBasics.v`, with the unit type in the refutation tactic |
| `MLTTTarget/Checker/ConvInvariants.v` | adapted | `MLTTUniverses/Checker/ConvInvariants.v`, with the case of sums |
| `MLTTTarget/Checker/ConvInvariantsNeu.v` | adapted | `MLTTUniverses/Checker/ConvInvariantsNeu.v`, unchanged but for its imports |
| `MLTTTarget/Checker/ConvInvariantsNeuBoolSum.v` | written | in the form of `MLTTUniverses/Checker/ConvInvariantsNeu.v`, for the eliminators of booleans and sums |
| `MLTTTarget/Checker/ConvInvariantsTerm.v` | adapted | `MLTTUniverses/Checker/ConvInvariantsTerm.v`, with the injections and the code of sums |
| `MLTTTarget/Checker/ConvDecision.v` | adapted | `MLTTUniverses/Checker/ConvDecision.v`, with the cases of unit, booleans, sums and their codes |
| `MLTTTarget/Checker/ConvDecisionClosed.v` | adapted | `MLTTUniverses/Checker/ConvDecisionClosed.v`, unchanged but for its imports |
| `MLTTTarget/Checker/TypingDecisionBasics.v` | adapted | `MLTTUniverses/Checker/TypingDecisionBasics.v`, with the facts of the eliminators of booleans and sums |
| `MLTTTarget/Checker/CheckDecision.v` | adapted | `MLTTUniverses/Checker/CheckDecision.v`, unchanged but for its imports |
| `MLTTTarget/Checker/TypingDecision.v` | adapted | `MLTTUniverses/Checker/TypingDecision.v`, with the cases of unit, booleans, sums and their codes |
| `MLTTTarget/Checker/Decidability.v` | adapted | `MLTTUniverses/Checker/Decidability.v`, unchanged but for its imports |
| `MLTTTarget/Checker/DecisionExamples.v` | written | the deciders run by `vm_compute` on closed terms and on open terms in a context, for the experiment of `docs/experiments/decider-timing.md` |
| `MLTTTarget/DecidabilityAxioms.v` | written | `MLTTUnivalence/Decidability.v`, over D5's terms and checker |
| `MLTTTarget/DecidabilityFunext.v` | written | `DecidabilityAxioms.v` for the context `funext_axioms n` of `Funext.v` |
| `MLTTTarget/Signature/Judgments.v` | written | Signatures of axioms, opaque constants and definitions, as in a global environment of Rocq's kernel, their elaboration into D5, and the judgments over them by elaboration (row D5-Sig) |
| `MLTTTarget/Signature/Properties.v` | written | A well-formed signature's elaborated context, the last constant's type, and δ |
| `MLTTTarget/Signature/Stability.v` | written | Weakening of a signature, every constant's type, and an axiom instantiated or replaced by a definition, by D5's weakening and substitution through the elaboration |
| `MLTTTarget/Signature/Reduction.v` | written | Weak-head reduction over a signature: D5's rules with δ for a definition at the head, each step elaborated to at most one step of D5 |
| `MLTTTarget/Signature/SubjectReduction.v` | written | Subject reduction over a signature, terms and types, by D5's through the elaborated reduction |
| `MLTTTarget/Signature/Normalisation.v` | written | Weak-head normalisation over a signature: δ-steps at the head terminate, a term with no definition at its head takes the step of its elaboration, and D5's normalisation lifted back |
| `MLTTTarget/Signature/Decidability.v` | written | Deciders for well-formed signatures and the four judgments over one, by D5's on the elaboration |
| `MLTTTarget/Signature/Examples.v` | written | A signature of an axiom, an opaque constant and a definition; δ as conversion and as a reduction step, the opaque constant not unfolding, by D5's algorithmic conversion, normal forms over the signature, and the deciders run by `vm_compute` |
| `MLTTTarget/Families/Schema.v` | written | The schema of inductive families of D5-Ind, generic over the terms: the three forms, declarations, signatures and the computed types, following the scratch `Syntax.v` of the experiment "Inductive families on a small system" (variant (A), as of its batch 6) |
| `MLTTTarget/Families/Scoping.v` | written | Lifts and substitutions under binders, the instantiation of telescopes, and scoping stated by substitutions, for the schema of D5-Ind, generic over the terms |
| `MLTTTarget/Families/SchemaLaws.v` | written | The laws of the three forms under substitution, a declaration's scoping, and the induction hypotheses' and branch types commuting with substitution, following the experiment's scratch `SchemaSubst.v` |
| `MLTTTarget/Families/SchemaSubst.v` | written | The motive's type, the return indices and the right side of the ι-rule commuting with substitution, and the successor's branch type of the natural numbers computed by the laws |
| `MLTTTarget/Families/Rules.v` | written | The typing of a list of terms against a telescope and the class of the schema's four rules over a signature, generic over the terms and the judgments, following the experiment's scratch `Typing.v` |
| `MLTTTarget/Families/RulesSubst.v` | written | The four rules' instances under a substitution, the family's cases of the variant's substitution theorem, following the experiment's scratch `Subst.v` |
| `MLTTTarget/Families/Congruence.v` | written | The conversion of two lists of terms against a telescope and the class of the congruences of a family's former, constructors and eliminator, generic over the terms and the judgments, following D5's congruence rules in `DeclarativeTyping.v` |
| `MLTTTarget/Families/CongruenceSubst.v` | written | The three congruences' instances under a substitution, their cases of the variant's substitution theorem, following `Families/RulesSubst.v` |
| `MLTTTarget/Families/LogRelTele.v` | written | Related telescopes, generic over the terms: `TeleRel`, a Kripke relation per entry at each two prefixes, and `PreRel`, two lists related entry by entry, following `LibLogRel`'s `DomRel` (adapted from LogRel-Coq at 9ca549d) and the experiment's `PreRel` |
| `MLTTTarget/Families/LogRelInd.v` | written | The reducible types of an inductive family, generic over the terms: the data `IndRedTy` and the premises `IndRedAdequate` the family's case asks of its relations, following `LibLogRel`'s `IdRedTy` and the premises of D5's `LRPi` and `LRId` (adapted from LogRel-Coq at 9ca549d) and the experiment's `LRInd` |
| `MLTTTarget/Families/LogRelIndTm.v` | written | The term relation of an inductive family, generic over the terms: the mutual inductive `IndRedTmEq` and `IndPropEq` in `Prop` over a family's declaration, its left parameters and the case's relations, and at `IndRedTy`, at every weaker context and index list, with its `Scheme`, following `LibLogRel`'s `IdPropEq`, `IdRedTmEq` and `PiRedTmEq` (adapted from LogRel-Coq at 9ca549d) and the experiment's `IndRel` and `RecRel` |
| `MLTTTarget/Families/LogRelIndBase.v` | written | The first laws of the family's case, generic over the terms: escape, the reflection of neutrals and closure under reduction, following `LibLogRel`'s `escape_Id`, `escapeTm_Id`, `IdRedTmEq_reflect` and `IdRedTy_redSubst` with its term lemmas (adapted from LogRel-Coq at 9ca549d) |
| `MLTTTarget/Families/LogRelIndIrr.v` | written | Irrelevance of the family's term relation in the case's relations, generic over the terms: monotone in the index and argument relations and antitone in the domains', equivalent relations giving equivalent term relations, following `LibLogRel`'s `IdRedTmEq_irrel_impl` (adapted from LogRel-Coq at 9ca549d) and the experiment's `IndRel_transport` |

Notes, continuing the Follows cell of the row marked with their number:

1. `MLTTTarget/AutoSubst/Ast.v`: from LogRel-Coq `theories/AutoSubst/Ast.v` at `9ca549d` (generated by Autosubst 2); unit, booleans, sums and their codes written here in the same form
2. `MLTTTarget/AutoSubst/Extra.v`: the parts that mention no terms are in `LibLogRel/AutoSubst/SubstNotations.v`, and the substitution equations that mention no term constructor but the variables in `LibLogRel/Syntax/SubstLemmas.v`, since 2026-10-19 Since 2026-11-04 `subst_arr`, `subst_prod` and `subst_sig` are `LibLogRel/Syntax/PiLaws.v`'s and `Syntax/SigIdLaws.v`'s, named here, with the instance `SigIdLaws_term` and the instance `FormerLaws_term`, moved here from the axioms' file, and the unused `arr_ren1` is deleted. Since 2026-11-16 the instance `ElimSuccHypLaws_term` of `LibLogRel/Syntax/ElimSuccLaws.v`, by computation, for `LibLogRel/SubstElimSucc.v`.
3. `MLTTTarget/Notations.v`: the classes and their notations are in `LibLogRel/JudgmentNotations.v` since 2026-10-19, named here for the terms by abbreviations, as is `class`
4. `MLTTTarget/Syntax/NormalForms.v`: the normal forms of unit, booleans and sums, `isBool` and `isSum` written here
5. `MLTTTarget/Syntax/NormalFormsCanonical.v`: the canonical forms of unit, booleans and sums written here; the destructors of booleans and sums, written here with the stacks, deleted with them on 2026-11-15
6. `MLTTTarget/Syntax/UntypedReduction.v`: the reductions of booleans, sums and their codes written here; `cored`, which nothing used, deleted on 2026-11-04; its tactic `inv_whne`, which shadowed `Syntax/NormalForms.v`'s, deleted on 2026-11-05
7. `MLTTTarget/DeclarativeTyping.v`: the rules of unit (with η), booleans, sums and their codes written here
8. `MLTTTarget/DeclarativeInstances.v`: the neutral conversion of the eliminators of booleans and sums written here
9. `MLTTTarget/DeclarativeInduction.v`: the generation data of the new formers and `sum_ty_inv` written here
10. `MLTTTarget/Examples.v`: since 2026-10-20 the examples of the universes are in `ExamplesUniverses.v`
11. `MLTTTarget/GenericTyping.v`: since 2026-10-19 the bundled judgments, the reductions to weak-head normal form, reduction at a class, well-typed substitutions, context conversion and typing and conversion at a class are in `LibLogRel/GenericJudgments.v`; since 2026-10-19 the well-typed functions and pairs in weak-head normal form are in `LibLogRel/WellTypedForms.v`, and this file gives the term formers they take as instances of `LibLogRel/TermFormers.v`
12. `MLTTTarget/GenericTypingProperties.v`: the fields of unit, booleans, sums and their codes written here; since 2026-10-19 `WfContextProperties` is in `LibLogRel/GenericProperties.v`. Since 2026-11-02 the fields that mention no term constructor are the classes `WfTypeBaseProperties` and `TypingBaseProperties` of `LibLogRel/TypingBaseProperties.v`, `ConvTypeBaseProperties` of `LibLogRel/ConvTypeBaseProperties.v` and `ConvTermBaseProperties` of `LibLogRel/ConvTermBaseProperties.v`; type formation and type conversion at Π, Σ and identity types are `LibLogRel/SigIdTypeProperties.v`'s `WfTypeProperties` and `ConvTypeProperties`; the typing rules of the formers but codes are `LibLogRel/SigIdTypingProperties.v`'s `TypingProperties`; and the conversion of terms but codes is `LibLogRel/SigIdConvTermProperties.v`'s `ConvTermProperties`; each is named here for the terms, and this file keeps the rest as `WfTypeLevelProperties`, `TypingLevelProperties`, `ConvTypeLevelProperties` and `ConvTermLevelProperties`, with the fields of unit, booleans, sums and their codes.
13. `MLTTTarget/GenericTypingBundle.v`: the neutral conversion and reductions of the eliminators of booleans and sums, and the reductions of decoding and lifts of the new codes, written here. Since 2026-10-22 the class `RedTypeProperties` of typed reduction of types is `LibLogRel/RedTypeProperties.v`'s, and this file's class of the reductions of decoding is `RedTypeElProperties`. Since 2026-11-02 the neutral conversion and typed reduction of terms but J and lifts, booleans and sums are the classes of `LibLogRel/SigIdConvNeuProperties.v` and `LibLogRel/SigIdRedTermProperties.v`, and this file's classes keep the rest as `ConvNeuLevelProperties` and `RedTermLevelProperties`.
14. `MLTTTarget/GenericConsequences.v`: since 2026-10-19 `well_typed_well_formed` and `well_formed_well_typed` are in `LibLogRel/GenericJudgments.v`; the meta-conversion lemmas are in `LibLogRel/GenericProperties.v`. Since 2026-10-22 `tyr_wf_l`, `redty_red`, `redtywf_red`, `redtywf_refl` and `redtywf_trans` are those of `LibLogRel/RedTypeProperties.v`. Since 2026-10-22 also `redtmwf_wk` and `redtmwf_conv` are those of `LibLogRel/RedTermBaseProperties.v`. Since 2026-11-02 `redtywf_wk`, `convty_wfexp`, `convtm_wfexp`, `redtmwf_app` and `redtmwf_natElimZero` are those of `LibLogRel/SigIdGenericConsequences.v`. Since 2026-11-04 `redtmwf_appwk` is in `LibLogRel/SigIdGenericEta.v`.
15. `MLTTTarget/TypingProperties/WeakeningCases.v`: from LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d`
16. `MLTTTarget/TypingProperties/WeakeningCasesSum.v`: in the form of the cases of LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d`
17. `MLTTTarget/TypingProperties/DeclarativeProperties.v`: the cases of unit, booleans, sums and their codes written here
18. `MLTTTarget/TypingProperties/WeakDeclarativeInstance.v`: the fields of unit, booleans, sums and their codes written here
19. `MLTTTarget/AxiomsWeakening.v`: where the axioms sit in `axioms n`, and that they are variables of their types in every well-formed context of D5; since 2026-11-04 `LibLogRel/UnivalenceAxiomsWeakening.v`'s statements, proved by it.
20. `MLTTTarget/TypingProperties/SubstitutionPremises.v`: `elimSuccHypTy_subst` from LogRel-Coq `theories/LogicalRelation/Introductions/Nat.v` at `9ca549d`; the equation for the branches of the eliminator of sums written here
21. `MLTTTarget/GenericDeterminism.v`: since 2026-10-22 the lemmas `redtm_whnf` to `whredtm_whnf` but `redtmwf_det` are in `LibLogRel/GenericDeterminism.v`, and the instance `WhRedLaws_term` is written here, as in D3.
