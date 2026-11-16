# Source ledger: MLTTUniverses

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## MLTTUniverses

D3, D2 with a countable, cumulative hierarchy of Tarski universes with
lifts. Its Spec is D2's, adapted from LogRel-Coq at
`9ca549d553bd41a6c00efb0655d23fa9a8dabd48`, MIT, notice in
`licenses/LogRel-Coq.txt`, with LogRel-Coq's universe à la Russell
replaced by universes written here: a universe `U l` for every level,
codes for each type former, decoding `tEl` and the lift `cLift`. D1's
files that do not mention terms (`Utils`, `Tactics`, `AutoSubst/core`,
`AutoSubst/unscoped`) are imported from `LibLogRel`; `Syntax/BasicAst` is
not, since D3's universes are indexed by a natural number.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTUniverses/AutoSubst/Ast.v` | adapted | LogRel-Coq `theories/AutoSubst/Ast.v` at `9ca549d` [1] |
| `MLTTUniverses/AutoSubst/AstSubst.v` | adapted | The same file, substitution, its identity law and extensionality of renaming [2] |
| `MLTTUniverses/AutoSubst/AstExt.v` | adapted | The same file, extensionality of substitution and composition of renamings [3] |
| `MLTTUniverses/AutoSubst/AstComp.v` | adapted | The same file, composition of renamings with substitutions; the cases of the new constructors written here |
| `MLTTUniverses/AutoSubst/AstCompSubst.v` | adapted | The same file, composition of substitutions and the composition laws; the cases of the new constructors written here |
| `MLTTUniverses/AutoSubst/AstLaws.v` | adapted | The same file, renaming as substitution and the identity laws; the cases of the new constructors written here |
| `MLTTUniverses/AutoSubst/AstNotations.v` | adapted | The same file, instances, notations and `asimpl`; module wrapper removed |
| `MLTTUniverses/AutoSubst/Extra.v` | adapted | LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d` [4] |
| `MLTTUniverses/Syntax/Context.v` | ported | LogRel-Coq `theories/Syntax/Context.v` at `9ca549d` |
| `MLTTUniverses/Notations.v` | adapted | LogRel-Coq `theories/Notations.v` at `9ca549d` [5] |
| `MLTTUniverses/Syntax/NormalForms.v` | adapted | LogRel-Coq `theories/Syntax/NormalForms.v` at `9ca549d`; `isNat_zero`, `isNat_succ`, `isNat_ne`, `isId_refl`, `isId_ne` and `isNat_uniq`, which nothing used, deleted on 2026-11-05 [6] |
| `MLTTUniverses/Syntax/NormalFormsCanonical.v` | adapted | The same file, canonical forms; the codes written here; `can_whne_exclusive`, `whnf_can_whne`, `not_can_whne` and `not_whne_can`, which nothing used, deleted on 2026-11-05; the stacks (`dest_entry`, `ty_entry`, `nat_entry`, `zip1`, `stack`, `zip`), which nothing used, deleted on 2026-11-15, with the destructors `eEl` and `eLift` written here |
| `MLTTUniverses/Syntax/NormalFormsRen.v` | adapted | The same file, its renaming lemmas; `isLift_ren` and `isCode_ren` written here; `isPair_ren`, which nothing used, deleted on 2026-11-04 |
| `MLTTUniverses/Syntax/Weakening.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d` [7] |
| `MLTTUniverses/Syntax/WeakeningSimpl.v` | adapted | The same file, normal forms under weakening and `bsimpl`; `isPair_ren_wl`, which nothing used, deleted on 2026-11-04 |
| `MLTTUniverses/Syntax/WeakeningLemmas.v` | adapted | The same file, rewriting equations that mention term constructors [8] |
| `MLTTUniverses/Syntax/UntypedReduction.v` | adapted | LogRel-Coq `theories/Syntax/UntypedReduction.v` at `9ca549d`; `red_whne`, which nothing used, deleted on 2026-11-05 [9] |
| `MLTTUniverses/Syntax/UntypedReductionLemmas.v` | adapted | The same file, stability under renaming and congruence lemmas; the cases of decoding and lifts written here; `eta_expand_beta`, `eta_expand_beta_inv`, `eta_expand_fst_inv` and `eta_expand_snd_inv`, which nothing used, deleted on 2026-11-05 |
| `MLTTUniverses/Syntax/All.v` | adapted | LogRel-Coq `theories/Syntax/All.v` at `9ca549d`, listing the split files |
| `MLTTUniverses/DeclarativeTyping.v` | adapted | LogRel-Coq `theories/DeclarativeTyping.v` at `9ca549d` [10] |
| `MLTTUniverses/DeclarativeInstances.v` | adapted | The same file, typed reduction, neutral conversion and the instances; the neutral conversion of lifts written here |
| `MLTTUniverses/DeclarativeInduction.v` | adapted | The same file, the induction principle and generation; the generation data of the codes and `el_ty_inv` written here |
| `MLTTUniverses/Examples.v` | written | The declarative rules of LogRel-Coq, as adapted here [11] |
| `MLTTUniverses/ExamplesUniverses.v` | written | The rules of the universes, codes, decoding and lifts in `MLTTUniverses/DeclarativeTyping.v` |
| `MLTTUniverses/GenericTyping.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [12] |
| `MLTTUniverses/GenericTypingProperties.v` | adapted | The same file, the property classes for contexts, types, typing and conversion [13] |
| `MLTTUniverses/GenericTypingBundle.v` | adapted | The same file, the classes for neutral conversion and reduction, the bundle and its hints [14] |
| `MLTTUniverses/GenericTypingRenToWk.v` | adapted | The same file, the `renToWk` tactic [15] |
| `MLTTUniverses/GenericConsequences.v` | adapted | The same file, meta-conversion and well-typed reduction [16] |
| `MLTTUniverses/GenericDeterminism.v` | adapted | The same file, determinism of typed reduction; `isWfFun_isFun`, which nothing used, deleted on 2026-11-05 [120] |
| `MLTTUniverses/GenericAll.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: re-exports the files that one is split into |
| `MLTTUniverses/TypingProperties/WeakeningCases.v` | adapted | LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d` [17] |
| `MLTTUniverses/TypingProperties/WeakeningCasesUniv.v` | written | The cases of `typing_wk` for decoding [18] |
| `MLTTUniverses/TypingProperties/DeclarativeProperties.v` | adapted | LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d` [19] |
| `MLTTUniverses/TypingProperties/DeclarativeBoundaries.v` | adapted | The same file, boundaries and typed reduction; `redtydecl_el` written here |
| `MLTTUniverses/TypingProperties/WeakDeclarativeInstance.v` | adapted | The same file, the weak declarative instance of the generic interface [20] |
| `MLTTUniverses/TypingProperties/Examples.v` | written | The generic interface of LogRel-Coq, as adapted here, and weakening of codes and decodings |
| `MLTTUniverses/TypingProperties/SubstitutionBasics.v` | adapted | LogRel-Coq `theories/TypingProperties/SubstConsequences.v` at `9ca549d` [21] |
| `MLTTUniverses/TypingProperties/Substitution.v` | written | Stability under well-typed substitution by induction on derivations [22] |
| `MLTTUniverses/LogicalRelation/Definition/Prelude.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Prelude.v` at `9ca549d` [23]; the definitions moved to `LibLogRel/LogRelPreludeProp.v` on 2026-11-14, named here for this system's terms |
| `MLTTUniverses/LogicalRelation/Definition/Universe.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Universe.v` at `9ca549d` [24]; the definitions moved to `LibLogRel/LogRelUniverseProp.v` on 2026-11-14, named here for this system's terms |
| `MLTTUniverses/LogicalRelation/Definition/Neutral.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Ne.v` at `9ca549d` [25]; the definitions moved to `LibLogRel/LogRelNeutralProp.v` on 2026-11-14, named here for this system's terms |
| `MLTTUniverses/LogicalRelation/Definition/Pi.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Poly.v` [26]; the definitions moved to `LibLogRel/LogRelPiProp.v` on 2026-11-14, named here for this system's terms |
| `MLTTUniverses/LogicalRelation/Definition/Sig.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Sig.v` at `9ca549d` [27]; the definitions moved to `LibLogRel/LogRelSigProp.v` on 2026-11-14, named here for this system's terms |
| `MLTTUniverses/LogicalRelation/Definition/Nat.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Nat.v` at `9ca549d`, `NatRedTy`, `NatRedTmEq` and `NatPropEq`, in `Prop`; the definitions moved to `LibLogRel/LogRelNatProp.v` on 2026-11-14, named here for this system's terms |
| `MLTTUniverses/LogicalRelation/Definition/Empty.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Empty.v` at `9ca549d`, `EmptyRedTy` and `EmptyRedTmEq`, in `Prop`; the definitions moved to `LibLogRel/LogRelEmptyProp.v` on 2026-11-14, named here for this system's terms |
| `MLTTUniverses/LogicalRelation/Definition/Id.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Id.v` at `9ca549d` [28]; the definitions moved to `LibLogRel/LogRelIdProp.v` on 2026-11-14, named here for this system's terms |
| `MLTTUniverses/LogicalRelation/Definition/Def.v` | written | LogRel-Coq `theories/LogicalRelation/Definition/Def.v` at `9ca549d` [29] |
| `MLTTUniverses/LogicalRelation/Examples.v` | written | The test of the experiment "Predicative hierarchy for D3's relation" [30] |
| `MLTTUniverses/LogicalRelation/Escape.v` | written | LogRel-Coq `theories/LogicalRelation/Escape.v` at `9ca549d` [31]; since 2026-11-14 its cases are `LibLogRel/LogRelEscapeCasesProp.v`'s |
| `MLTTUniverses/LogicalRelation/Normalising.v` | written | following `MLTTUniverses/LogicalRelation/Escape.v`, by the same cases on the relation [32] |
| `MLTTUniverses/LogicalRelation/Cumulativity.v` | written | McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3` [33] |
| `MLTTUniverses/LogicalRelation/Irrelevance.v` | written | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d` [34]; since 2026-11-14 the term relations' parts are `LibLogRel/LogRelIrrelevancePartsProp.v`'s |
| `MLTTUniverses/LogicalRelation/Symmetry.v` | written | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d` [36] |
| `MLTTUniverses/LogicalRelation/TransitivityCases.v` | written | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d` [37] |
| `MLTTUniverses/LogicalRelation/Transitivity.v` | written | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d` [39] |
| `MLTTUniverses/LogicalRelation/WeakeningCases.v` | written | LogRel-Coq `theories/LogicalRelation/Weakening.v` at `9ca549d` [40]; the lemmas moved to `LibLogRel/LogRelWeakeningCasesProp.v` on 2026-11-14, this file giving the renaming laws of this system's formers |
| `MLTTUniverses/LogicalRelation/Weakening.v` | written | LogRel-Coq `theories/LogicalRelation/Weakening.v` at `9ca549d` [42] |
| `MLTTUniverses/LogicalRelation/Reduction.v` | written | LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d` [43] |
| `MLTTUniverses/LogicalRelation/NeutralCases.v` | written | LogRel-Coq `theories/LogicalRelation/Neutral.v` at `9ca549d` [44] |
| `MLTTUniverses/LogicalRelation/Neutral.v` | written | LogRel-Coq `theories/LogicalRelation/Neutral.v` at `9ca549d`, `reflectLR`, `neNfTermEq`, `var0conv` and `neu` |
| `MLTTUniverses/LogicalRelation/Inversion.v` | written | LogRel-Coq `theories/LogicalRelation/Inversion.v` [46] |
| `MLTTUniverses/LogicalRelation/InstKripke.v` | written | LogRel-Coq `theories/LogicalRelation/InstKripke.v` at `9ca549d`, `instKripke` and `instKripkeFam`; since 2026-11-14 abbreviations of `LibLogRel/LogRelInstKripkeProp.v`'s lemmas at this system's relation |
| `MLTTUniverses/LogicalRelation/Introductions/Pi.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/{Poly,Pi,Application,SimpleArr}.v` at `9ca549d` [47] |
| `MLTTUniverses/LogicalRelation/Introductions/Lambda.v` | written | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d` [48] |
| `MLTTUniverses/LogicalRelation/Introductions/Eta.v` | written | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d` [49] |
| `MLTTUniverses/LogicalRelation/Conversion.v` | written | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d` [50]; since 2026-11-14 abbreviations of `LibLogRel/LogRelConversionProp.v`'s lemmas at this system's relation, with `RedTmEq_conv` restated |
| `MLTTUniverses/LogicalRelation/Introductions/Universe.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Universe.v` at `9ca549d` [51] |
| `MLTTUniverses/LogicalRelation/Introductions/Nat.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Nat.v` at `9ca549d` [52] |
| `MLTTUniverses/LogicalRelation/Introductions/Empty.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Empty.v` at `9ca549d` [53] |
| `MLTTUniverses/LogicalRelation/Introductions/Sigma.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/{Poly,Sigma}.v` at `9ca549d` [54] |
| `MLTTUniverses/LogicalRelation/Introductions/SigmaPair.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/SigmaPair.v` at `9ca549d` [55] |
| `MLTTUniverses/LogicalRelation/Introductions/SigmaEta.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Sigma.v` at `9ca549d` [56] |
| `MLTTUniverses/LogicalRelation/Introductions/Id.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Id.v` at `9ca549d`, `IdRed`, `IdCongRedU` and `reflCongRed0` [122] |
| `MLTTUniverses/LogicalRelation/Introductions/IdElim.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Id.v` at `9ca549d`, `idElimPropCongRed` and `idElimCongRed` [121] |
| `MLTTUniverses/LogicalRelation/Introductions/Codes.v` | written | LogRel-Coq `theories/LogicalRelation/Introductions/Universe.v` [57] |
| `MLTTUniverses/LogicalRelation/Introductions/Lift.v` | written | The lift of reducibly equal codes and the decoding of a lift [58] |
| `MLTTUniverses/Validity/Validity.v` | written | McTT `theories/Core/Semantic/PER/Definitions.v` [59] |
| `MLTTUniverses/Validity/Properties.v` | written | McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3` [60] |
| `MLTTUniverses/Validity/Escape.v` | written | LogRel-Coq `theories/Validity/Properties.v` at `9ca549d` [61] |
| `MLTTUniverses/Validity/Structural.v` | written | LogRel-Coq `theories/Validity/Irrelevance.v` [62] |
| `MLTTUniverses/Validity/Introductions/Var.v` | written | LogRel-Coq `theories/Validity/Introductions/Var.v` at `9ca549d`, for D3's validity; since 2026-11-15 its theorem is an instance of `LibLogRel/ValidityIntroVarProp.v`'s |
| `MLTTUniverses/Validity/Introductions/Universe.v` | written | LogRel-Coq `theories/Validity/Introductions/Universe.v` at `9ca549d`; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroUniverseProp.v`'s [63] |
| `MLTTUniverses/Validity/Substitution.v` | written | LogRel-Coq `theories/Validity/Properties.v` at `9ca549d` [64]; since 2026-11-15 its lemmas are instances of `LibLogRel/ValiditySubstitutionProp.v`'s |
| `MLTTUniverses/Validity/Introductions/Nat.v` | written | LogRel-Coq `theories/Validity/Introductions/Nat.v` at `9ca549d` [65]; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroNatProp.v`'s |
| `MLTTUniverses/Validity/Introductions/Empty.v` | written | LogRel-Coq `theories/Validity/Introductions/Empty.v` at `9ca549d`, `emptyValid`, `emptyValidU` and `emptyElimCongValid`; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroEmptyProp.v`'s |
| `MLTTUniverses/Validity/Introductions/Pi.v` | written | LogRel-Coq `theories/Validity/Introductions/Pi.v` [66]; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroPiProp.v`'s |
| `MLTTUniverses/Validity/Introductions/Lambda.v` | written | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d`, `lamCongValid`, `lamValid` and `betaValid`; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroLambdaProp.v`'s |
| `MLTTUniverses/Validity/Introductions/Eta.v` | written | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d`, `etaValid`; since 2026-11-15 its theorem is an instance of `LibLogRel/ValidityIntroEtaProp.v`'s |
| `MLTTUniverses/Validity/Introductions/Sigma.v` | written | LogRel-Coq `theories/Validity/Introductions/Sigma.v` at `9ca549d`, `SigValid`, `SigValidU`, `fstValid` and `sndValid`; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroSigmaProp.v`'s and `ValidityIntroPiProp.v`'s |
| `MLTTUniverses/Validity/Introductions/SigmaPair.v` | written | LogRel-Coq `theories/Validity/Introductions/Sigma.v` at `9ca549d`; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroSigmaPairProp.v`'s [67] |
| `MLTTUniverses/Validity/Introductions/SigmaEta.v` | written | LogRel-Coq `theories/Validity/Introductions/Sigma.v` at `9ca549d`, `sigEtaValid`, without validity of the Σ type's parts; since 2026-11-15 its theorem is an instance of `LibLogRel/ValidityIntroSigmaEtaProp.v`'s |
| `MLTTUniverses/Validity/Introductions/Id.v` | written | LogRel-Coq `theories/Validity/Introductions/Id.v` at `9ca549d`, `IdValid`, `IdValidU` and `reflValid`; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroIdProp.v`'s |
| `MLTTUniverses/Validity/Introductions/IdElim.v` | written | LogRel-Coq `theories/Validity/Introductions/Id.v` at `9ca549d` [68]; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroIdElimProp.v`'s |
| `MLTTUniverses/Validity/Expansion.v` | written | LogRel-Coq `theories/Validity/Properties.v` at `9ca549d`, `redSubstValid`, for D3's validity; since 2026-11-15 its lemmas are instances of `LibLogRel/ValidityExpansionProp.v`'s |
| `MLTTUniverses/Validity/Introductions/Decoding.v` | written | The code `cU` and the computation rules of decoding [69]; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroDecodingProp.v`'s |
| `MLTTUniverses/Validity/Introductions/LiftCodes.v` | written | The computation rules of lifts [70]; since 2026-11-15 its theorems are instances of `LibLogRel/ValidityIntroLiftCodesProp.v`'s |
| `MLTTUniverses/Fundamental/Definitions.v` | written | LogRel-Coq `theories/Fundamental.v` at `9ca549d` [71] |
| `MLTTUniverses/Fundamental/CasesTyping.v` | written | LogRel-Coq `theories/Fundamental.v` at `9ca549d`, the cases for contexts, types and terms; the cases for codes are new |
| `MLTTUniverses/Fundamental/Fundamental.v` | written | LogRel-Coq `theories/Fundamental.v` at `9ca549d`, `Fundamental`, by D3's mutual induction on derivations [123] |
| `MLTTUniverses/TypingProperties/SubstitutionConv.v` | adapted | LogRel-Coq at `9ca549d` [74] |
| `MLTTUniverses/TypingProperties/TypeConstructors.v` | adapted | LogRel-Coq at `9ca549d` [75] |
| `MLTTUniverses/TypingProperties/Boundary.v` | written | following the corollaries `boundary_tm` [76] |
| `MLTTUniverses/TypingProperties/SubjectReduction.v` | adapted | LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d` [77] |
| `MLTTUniverses/TypingProperties/NormalisationDefinition.v` | adapted | `MLTTSigmaId/TypingProperties/NormalisationDefinition.v` [78] |
| `MLTTUniverses/TypingProperties/Normalisation.v` | written | following the corollaries `_tm_norm` and `_ty_norm` of LogRel-Coq [79] |
| `MLTTUniverses/TypingProperties/NormalisationType.v` | written | following the Type-valued normalisation of LogRel-Coq [80] |
| `MLTTUniverses/TypingProperties/Consistency.v` | written | following LogRel-Coq `theories/TypingProperties/NormalisationConsequences.v` at `9ca549d` [81] |
| `MLTTUniverses/TypingProperties/Canonicity.v` | written | following `MLTTSigmaId/TypingProperties/Canonicity.v`, with the conversion under `inhabited` and the numeral under `exists`, where upstream's `nat_canonicity` has `∑` |
| `MLTTUniverses/TypingProperties/Stability.v` | adapted | `MLTTSigmaId/TypingProperties/Stability.v` and `SubstConsequences.v` [82] |
| `MLTTUniverses/TypingProperties/ConvCtx.v` | adapted | `MLTTSigmaId/TypingProperties/ConvCtx.v`; `in_ctx_conv_l`, which nothing used, deleted on 2026-11-05 [83] |
| `MLTTUniverses/TypingProperties/TypeUniqueness.v` | written | following the generation lemma and injectivity of type constructors of LogRel-Coq at `9ca549d` [84] |
| `MLTTUniverses/AlgorithmicJudgments.v` | adapted | `MLTTSigmaId/AlgorithmicJudgments.v`, from LogRel-Coq `theories/AlgorithmicJudgments.v` at `9ca549d` [85] |
| `MLTTUniverses/AlgorithmicInstances.v` | adapted | `MLTTSigmaId/AlgorithmicInstances.v`, from the same file; unchanged but for its imports; added 2026-10-20 |
| `MLTTUniverses/AlgorithmicExamples.v` | written | The algorithmic rules of LogRel-Coq, as adapted here, at universes, decodings, codes and lifts; added 2026-10-20 |
| `MLTTUniverses/Algorithmic/ConvProperties.v` | adapted | `MLTTSigmaId/Algorithmic/ConvProperties.v` [86] |
| `MLTTUniverses/Algorithmic/ConvWeakening.v` | adapted | `MLTTSigmaId/Algorithmic/ConvWeakening.v`, from the same file, section ConvWk [87] |
| `MLTTUniverses/Algorithmic/TypingWeakening.v` | adapted | `MLTTSigmaId/Algorithmic/TypingWeakening.v` [88] |
| `MLTTUniverses/Algorithmic/ConvSoundness.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariants*.v` and `ConvSoundness.v` [89] |
| `MLTTUniverses/Algorithmic/TypingSoundness.v` | adapted | `MLTTSigmaId/Algorithmic/TypingSoundness.v` [90] |
| `MLTTUniverses/Algorithmic/ConvConvBasics.v` | written | for `ConvConv.v`, whose D2 counterpart uses Type-valued declarative facts [91] |
| `MLTTUniverses/Algorithmic/NeuElimFacts.v` | written | for `ConvConv.v`, `ConvSymmetry.v`, `ConvTransitivity.v` and the checker, whose D2 counterparts read these facts off bundled invariants [119] |
| `MLTTUniverses/Algorithmic/ConvConv.v` | adapted | `MLTTSigmaId/Algorithmic/ConvConv.v` [92] |
| `MLTTUniverses/Algorithmic/ConvSymmetry.v` | adapted | `MLTTSigmaId/Algorithmic/ConvSymmetry.v` [93] |
| `MLTTUniverses/Algorithmic/ConvTransitivityBasics.v` | written | for `ConvTransitivity.v`, whose D2 counterpart reads these facts off bundled invariants [94] |
| `MLTTUniverses/Algorithmic/ConvTransitivity.v` | adapted | `MLTTSigmaId/Algorithmic/ConvTransitivity.v` [95] |
| `MLTTUniverses/Algorithmic/IntermediateData.v` | adapted | `MLTTSigmaId/Algorithmic/Bundled.v` and `BundledInstances.v` [96] |
| `MLTTUniverses/Algorithmic/IntermediateConv.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInstances.v` and `IntermediateConv.v` [97] |
| `MLTTUniverses/Algorithmic/IntermediateNeuStructural.v` | adapted | `MLTTSigmaId/Algorithmic/ConvNeuInstance.v` [98] |
| `MLTTUniverses/Algorithmic/IntermediateNeu.v` | adapted | `MLTTSigmaId/Algorithmic/ConvNeuInstance.v` [99] |
| `MLTTUniverses/Algorithmic/IntermediateTyping.v` | adapted | `MLTTSigmaId/Algorithmic/IntermediateInstance.v` [100] |
| `MLTTUniverses/Algorithmic/IntermediateInstance.v` | adapted | `MLTTSigmaId/Algorithmic/IntermediateInstance.v` [101] |
| `MLTTUniverses/Algorithmic/ConvCompleteness.v` | adapted | `MLTTSigmaId/Algorithmic/ConvCompleteness.v` [102] |
| `MLTTUniverses/Algorithmic/TypingCompleteness.v` | written | following LogRel-Coq [103] |
| `MLTTUniverses/TypingProperties/DeepNormDefinition.v` | adapted | `MLTTSigmaId/TypingProperties/DeepNormDefinition.v` [104] |
| `MLTTUniverses/Algorithmic/DeepNormalisation.v` | adapted | `MLTTSigmaId/Algorithmic/DeepNormalisation.v` [105] |
| `MLTTUniverses/TypingProperties/DeepNormProperties.v` | adapted | `MLTTSigmaId/TypingProperties/DeepNormProperties.v` [106] |
| `MLTTUniverses/Checker/DeepNormBounds.v` | written | for the recursion of `Checker/DeepNormType.v` [107] |
| `MLTTUniverses/Checker/DeepNormType.v` | written | following `TypingProperties/NormalisationType.v` [108] |
| `MLTTUniverses/Checker/DecisionBasics.v` | adapted | `MLTTSigmaId/Checker/DecisionBasics.v` [109] |
| `MLTTUniverses/Checker/ConvInvariants.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariants.v` [110] |
| `MLTTUniverses/Checker/ConvInvariantsNeu.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariants.v` [114] |
| `MLTTUniverses/Checker/ConvInvariantsTerm.v` | adapted | `MLTTSigmaId/Algorithmic/ConvInvariantsTerm.v` [111] |
| `MLTTUniverses/Checker/ConvDecision.v` | adapted | `MLTTSigmaId/Checker/ConvDecision.v` [112] |
| `MLTTUniverses/Checker/ConvDecisionClosed.v` | adapted | `MLTTSigmaId/Checker/ConvDecisionClosed.v` [113] |
| `MLTTUniverses/Checker/TypingDecisionBasics.v` | written | for `Checker/TypingDecision.v` [115] |
| `MLTTUniverses/Checker/CheckDecision.v` | adapted | `MLTTSigmaId/Checker/TypingDecision.v` [116] |
| `MLTTUniverses/Checker/TypingDecision.v` | adapted | `MLTTSigmaId/Checker/TypingDecision.v` [117] |
| `MLTTUniverses/Checker/Decidability.v` | adapted | `MLTTSigmaId/Checker/Decidability.v` [118] |

Notes, continuing the Follows cell of the row marked with their number:

1. `MLTTUniverses/AutoSubst/Ast.v`: (generated by Autosubst 2): terms, congruence lemmas and renaming; the level of `tSort`, `tEl`, the codes and `cLift` written here in the same form
2. `MLTTUniverses/AutoSubst/AstSubst.v`: the cases of the new constructors written here
3. `MLTTUniverses/AutoSubst/AstExt.v`: the cases of the new constructors written here
4. `MLTTUniverses/AutoSubst/Extra.v`: the universe takes a level; the parts that mention no terms are in `LibLogRel/AutoSubst/SubstNotations.v`, and the substitution equations that mention no term constructor but the variables in `LibLogRel/Syntax/SubstLemmas.v`, since 2026-10-19 Since 2026-11-04 `subst_arr`, `subst_prod` and `subst_sig` are `LibLogRel/Syntax/PiLaws.v`'s and `Syntax/SigIdLaws.v`'s, named here, with the instance `SigIdLaws_term` and the instance `FormerLaws_term`, moved here from the axioms' file, and the unused `arr_ren1` is deleted.
5. `MLTTUniverses/Notations.v`: the judgment notations; logical relation and validity notations left out; the classes and their notations are in `LibLogRel/JudgmentNotations.v` since 2026-10-19, named here for the terms by abbreviations, as is `class`
6. `MLTTUniverses/Syntax/NormalForms.v`: normal and neutral forms and their restricted classes; `isLift`, the normal forms of codes, decodings and lifts, and `isCode` written here
7. `MLTTUniverses/Syntax/Weakening.v`: the renaming laws of the terms, `wk1` named for them, `fold_wk_ren` to `wk_up_ren`; the weakenings are in `LibLogRel/Syntax/WellWeakening.v` since 2026-10-19; `wk_up_ren`, which nothing used, deleted on 2026-11-04
8. `MLTTUniverses/Syntax/WeakeningLemmas.v`: (context access and the rest in `LibLogRel/Syntax/WellWeakeningLemmas.v`, and the equations on weakenings and substitution in `LibLogRel/Syntax/WeakeningSubstLemmas.v`, since 2026-10-19); `wk_cprod` and `wk_csig` written here Since 2026-11-04 `wk_prod`, `wk_lam`, `wk_sig`, `wk_pair`, `wk_fst`, `wk_snd`, `wk_Id`, `wk_refl` and `wk_idElim` are `LibLogRel/Syntax/PiLaws.v`'s and `Syntax/SigIdLaws.v`'s, named here, and the unused `wk_arr` and `wk_comp` are deleted.
9. `MLTTUniverses/Syntax/UntypedReduction.v`: reduction and determinism; the reductions of decoding and lifts written here; `cored`, which nothing used, deleted on 2026-11-04; its tactic `inv_whne`, which shadowed `Syntax/NormalForms.v`'s, deleted on 2026-11-05
10. `MLTTUniverses/DeclarativeTyping.v`: the five mutual judgments; its Russell universe replaced by the universes, codes, decoding and lifts written here
11. `MLTTUniverses/Examples.v`: since 2026-10-20 the examples of the universes are in `ExamplesUniverses.v`
12. `MLTTUniverses/GenericTyping.v`: the generic definitions, as adapted for D2; since 2026-10-19 the bundled judgments, the reductions to weak-head normal form, reduction at a class, well-typed substitutions, context conversion and typing and conversion at a class are in `LibLogRel/GenericJudgments.v`; since 2026-10-19 the well-typed functions and pairs in weak-head normal form are in `LibLogRel/WellTypedForms.v`, and this file gives the term formers they take as instances of `LibLogRel/TermFormers.v`
13. `MLTTUniverses/GenericTypingProperties.v`: the properties of the universes, codes and decodings, which replace the Russell universe's, written here; since 2026-10-19 `WfContextProperties` is in `LibLogRel/GenericProperties.v`. Since 2026-11-02 the fields that mention no term constructor are the classes `WfTypeBaseProperties` and `TypingBaseProperties` of `LibLogRel/TypingBaseProperties.v`, `ConvTypeBaseProperties` of `LibLogRel/ConvTypeBaseProperties.v` and `ConvTermBaseProperties` of `LibLogRel/ConvTermBaseProperties.v`; type formation and type conversion at Π, Σ and identity types are `LibLogRel/SigIdTypeProperties.v`'s `WfTypeProperties` and `ConvTypeProperties`; the typing rules of the formers but codes are `LibLogRel/SigIdTypingProperties.v`'s `TypingProperties`; and the conversion of terms but codes is `LibLogRel/SigIdConvTermProperties.v`'s `ConvTermProperties`; each is named here for the terms, and this file keeps the rest as `WfTypeLevelProperties`, `TypingLevelProperties`, `ConvTypeLevelProperties` and `ConvTermLevelProperties`.
14. `MLTTUniverses/GenericTypingBundle.v`: the neutral conversion of lifts and the reductions of decoding and lifts written here. Since 2026-10-22 the class `RedTypeProperties` of typed reduction of types is `LibLogRel/RedTypeProperties.v`'s, and this file's class of the reductions of decoding is `RedTypeElProperties`. Since 2026-11-02 the neutral conversion and typed reduction of terms but J and lifts are the classes of `LibLogRel/SigIdConvNeuProperties.v` and `LibLogRel/SigIdRedTermProperties.v`, and this file's classes keep the rest as `ConvNeuLevelProperties` and `RedTermLevelProperties`.
15. `MLTTUniverses/GenericTypingRenToWk.v`: since 2026-10-19 the tactics are in `LibLogRel/RenToWk.v`, applied here to the terms' `ren_term` and `upRen_term_term`
16. `MLTTUniverses/GenericConsequences.v`: `redtywf_el` written here; since 2026-10-19 `well_typed_well_formed` and `well_formed_well_typed` are in `LibLogRel/GenericJudgments.v`; the meta-conversion lemmas are in `LibLogRel/GenericProperties.v`. Since 2026-10-22 `tyr_wf_l`, `redty_red`, `redtywf_red`, `redtywf_refl` and `redtywf_trans` are those of `LibLogRel/RedTypeProperties.v`. Since 2026-10-22 also `redtmwf_wk` and `redtmwf_conv` are those of `LibLogRel/RedTermBaseProperties.v`. Since 2026-11-02 `redtywf_wk`, `convty_wfexp`, `convtm_wfexp`, `redtmwf_app` and `redtmwf_natElimZero` are those of `LibLogRel/SigIdGenericConsequences.v`. Since 2026-11-04 `redtmwf_appwk` is in `LibLogRel/SigIdGenericEta.v`.
17. `MLTTUniverses/TypingProperties/WeakeningCases.v`: the cases of `typing_wk` for the terms and term conversions of Σ and identity types, as adapted for D2
18. `MLTTUniverses/TypingProperties/WeakeningCasesUniv.v`: the codes, the lift and their conversions, in the form of the cases of the same file
19. `MLTTUniverses/TypingProperties/DeclarativeProperties.v`: stability under weakening, the cases in `WeakeningCases.v` and `WeakeningCasesUniv.v` applied by name
20. `MLTTUniverses/TypingProperties/WeakDeclarativeInstance.v`: the fields of the universes, codes, decoding and lifts written here
21. `MLTTUniverses/TypingProperties/SubstitutionBasics.v`: its lemmas `subst_wk`, `well_subst_up` and `id_subst`, proved from weakening alone; `well_subst_lift` and `well_subst_single` written here
22. `MLTTUniverses/TypingProperties/Substitution.v`: following `typing_wk` in `DeclarativeProperties.v`; `elimSuccHypTy_subst` adapted from LogRel-Coq `theories/LogicalRelation/Introductions/Nat.v` at `9ca549d`
23. `MLTTUniverses/LogicalRelation/Definition/Prelude.v`: its `RedRel`, here valued in `Prop`; McTT `theories/Core/Semantic/PER/Definitions.v` at `2643df3` (MIT), whose `per_univ_elem` takes its term relation up to equivalence (`RelEquiv`)
24. `MLTTUniverses/LogicalRelation/Definition/Universe.v`: `URedTy`, `URedTm` and `URedTmEq`, with the level a field, codes as terms and their decodings related at the lower level; McTT's universe case `per_univ_elem_core_univ` in the same file as above, over semantic types, McTT having no codes; the lifts of the codes, recorded in `URedTmEq` with `UCodeEq`, written here
25. `MLTTUniverses/LogicalRelation/Definition/Neutral.v`: `neRedTy` and `neRedTmEq`, with neutral types the decodings of neutral codes that are not lifts, each code neutral at its own universe and the decodings convertible
26. `MLTTUniverses/LogicalRelation/Definition/Pi.v`: and `Pi.v` at `9ca549d`, `ParamRedTyPack`, `isLRFun` and `PiRedTmEq`, with families of term relations indexed by terms in place of reducibility packs, where McTT's `out_rel` (`per_univ_elem_core_pi`, PER `Definitions.v` at `2643df3`) is indexed by two values and a proof that the domain relates them
27. `MLTTUniverses/LogicalRelation/Definition/Sig.v`: `isLRPair` and `SigRedTmEq`, over the families of term relations of `Pi.v`
28. `MLTTUniverses/LogicalRelation/Definition/Id.v`: `IdRedTyPack`, `IdPropEq` and `IdRedTmEq`, with the carrier's term relation a parameter
29. `MLTTUniverses/LogicalRelation/Definition/Def.v`: `LR`, `LogRelRec` and `LogRel`, with natural numbers as levels by structural recursion (`LogRelBelow`); McTT's `per_univ_elem_core` and `per_univ_elem` in the file named above, whose cases take their term relations as arguments
30. `MLTTUniverses/LogicalRelation/Examples.v`: `U 0` reducible at level 1, its code a reducible term of `U 1` at level 2, and `ℕ → ℕ` reducible at level 0
31. `MLTTUniverses/LogicalRelation/Escape.v`: `escape` and `escapeEqTerm`, by cases on the relation, with the judgments under `inhabited`
32. `MLTTUniverses/LogicalRelation/Normalising.v`: reducible types and terms reduce to weak-head normal forms, at any instance of the generic interface; the cases of each shape moved to `LibLogRel/LogRelNormalisingCasesProp.v` on 2026-11-14
33. `MLTTUniverses/LogicalRelation/Cumulativity.v`: `per_univ_elem_cumu` and `per_univ_elem_cumu_ge`, by induction on the relation
34. `MLTTUniverses/LogicalRelation/Irrelevance.v`: irrelevance of the term relation for one left type; McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3`, `per_univ_elem_right_irrel`, by induction on one derivation and inversion of the other
35. Removed on 2026-11-14: `LogicalRelation/SymmetryCases.v` moved to `LibLogRel/LogRelSymmetryCasesProp.v` and `LibLogRel/LogRelSymmetryParamProp.v` (note 115 of LibLogRel's ledger).
36. `MLTTUniverses/LogicalRelation/Symmetry.v`: `symLR`, the symmetric derivation carrying the flipped term relation; McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3`, `per_univ_elem_sym`, `per_elem_sym` and `per_univ_elem_left_irrel`, with the lower levels by well-founded induction
37. `MLTTUniverses/LogicalRelation/TransitivityCases.v`: `transLRU`; the cases of neutral types, natural numbers, the empty type and identity types moved to `LibLogRel/LogRelTransitivityCasesProp.v` on 2026-11-14
38. Removed on 2026-11-14: `LogicalRelation/TransitivityParam.v` moved to `LibLogRel/LogRelTransitivityParamProp.v` (note 116 of LibLogRel's ledger), and `LogicalRelation/TransitivityParts.v` to `LibLogRel/LogRelTransitivityPartsProp.v` (note 117).
39. `MLTTUniverses/LogicalRelation/Transitivity.v`: `transLR_rec` and `transLR`, by induction on the first derivation and inversion of the second; McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3`, `per_univ_elem_trans` and `per_elem_trans`, with the lower levels by well-founded induction
40. `MLTTUniverses/LogicalRelation/WeakeningCases.v`: `wkU`, `wkURedTerm`, `wkIdRedTy` and the weakening of neutral types, natural numbers and identity proofs, over term relations in place of reducibility packs
41. Removed on 2026-11-14: `LogicalRelation/WeakeningParam.v` moved to `LibLogRel/LogRelWeakeningParamProp.v` (note 114 of LibLogRel's ledger).
42. `MLTTUniverses/LogicalRelation/Weakening.v`: `wkLR` and `wkLRTm`, by induction on the derivation with the lower levels by well-founded induction, the weakened term relation given by an existential
43. `MLTTUniverses/LogicalRelation/Reduction.v`: `redSubst`, `redURedTm`, `redPiRedTm`, `redSigRedTm`, `redSubstLeftTmEq` and `redSubstTmEq`, by cases on the derivation, keeping its term relation; since 2026-10-22 `red_redtywf_trans` and `red_redtmwf_trans` are `LibLogRel/RedTypeProperties.v`'s and `LibLogRel/RedTermBaseProperties.v`'s; since 2026-11-14 `red_whnf_conv` is `LibLogRel/LogRelNeutralCasesProp.v`'s; since 2026-11-14 the cases but the universe's term case are `LibLogRel/LogRelReductionCasesProp.v`'s
44. `MLTTUniverses/LogicalRelation/NeutralCases.v`: `neu`, `neU`, `reflect` and `reflect_U`, for neutrals that are not lifts; `reflect_ne`, `reflect_Nat`, `reflect_Empty` and `reflect_Id`, and the property `Reflects`, moved on 2026-11-14 to `LibLogRel/LogRelNeutralCasesProp.v` and `LibLogRel/LogRelNeutralParamProp.v`, which it abbreviates
45. Removed on 2026-11-14: `LogicalRelation/NeutralParam.v`, whose lemmas followed `funred`, `reflect_Pi`, `sigred`, `hconv_fst`, `hconv_snd` and `reflect_Sig`, moved to `LibLogRel/LogRelNeutralParamProp.v` (note 118 of LibLogRel's ledger).
46. `MLTTUniverses/LogicalRelation/Inversion.v`: and `theories/LogicalRelation/NormalRed.v` at `9ca549d`, `invLRU`, `invLRΠ`, `invLRΣ`, `normRedΠ` and `normRedΣ`, with ℕ, the empty type and identity types
47. `MLTTUniverses/LogicalRelation/Introductions/Pi.v`: `mkParamRedTy`, `LRPiPoly`, `codSubst`, `appcongTerm` and `ArrRedTy`; `RedTyEq_arr`'s proof moved to `LibLogRel/LogRelIntroPiProp.v` on 2026-11-15, the file keeping it as the library theorem's instance
48. `MLTTUniverses/LogicalRelation/Introductions/Lambda.v`: `lamPiRedTm`, `lamPiRedTm'` and `lamCongValid`, stated for the relation, the abstractions' conversion coming from η; the proofs of `RedTyEq_cod_wk`, `lam_body_l` and `lam_body_r` moved to `LibLogRel/LogRelIntroPiProp.v` on 2026-11-15, the file keeping `redtm_app_wk` and `RedTmEq_eta` as the library's instances and the other two deleted as unread; those of `redtm_beta_wk` and `lam_body_wf`, and of the applications and η-expansions in `RedTmEq_lam`, moved to `LibLogRel/LogRelIntroLambdaProp.v` on 2026-11-15 likewise
49. `MLTTUniverses/LogicalRelation/Introductions/Eta.v`: `isLRFun_isWfFun`, `redtm_app_helper`, `ηeqEqTerm` and `etaValid`, stated for the relation; the proofs of `RedTmEq_app_wk`, `redtm_app_wk`, `eta_expand_subst_wk` and `RedTmEq_eta` moved to `LibLogRel/LogRelIntroEtaProp.v` on 2026-11-15, the file keeping `redtm_app_wk` and `RedTmEq_eta` as the library's instances and the other two deleted as unread
50. `MLTTUniverses/LogicalRelation/Conversion.v`: `irrLRConv`, from irrelevance, symmetry and transitivity
51. `MLTTUniverses/LogicalRelation/Introductions/Universe.v`: `redUOne` and `UnivEq`, for Tarski universes at every level; the lifts of codes in `RedTmEq_U_intro_red`, `RedTmEq_U_El_lifts` and `RedTmEq_U_code` written here; the proofs of `UCodeEq_conv`, `RedTmEq_U_conv_lifts` and `RedTmEq_U_intro_red` moved to `LibLogRel/LogRelIntroUniverseProp.v` on 2026-11-15, `UCodeEq_conv` then deleted as unread
52. `MLTTUniverses/LogicalRelation/Introductions/Nat.v`: `natRed`, `natTermRed`, `zeroRed`, `succRed` and `natElimRedEq`; the recursor's proof moved to `LibLogRel/LogRelIntroNatProp.v` on 2026-11-14; the code's, `RedTmEq_cNat`, to `LibLogRel/LogRelIntroConstCodeProp.v` on 2026-11-15
53. `MLTTUniverses/LogicalRelation/Introductions/Empty.v`: `emptyRed`, `emptyTermRed` and `emptyElimRedEq`; the eliminator's proof moved to `LibLogRel/LogRelIntroEmptyProp.v` on 2026-11-14; the code's, `RedTmEq_cEmpty`, to `LibLogRel/LogRelIntroConstCodeProp.v` on 2026-11-15
54. `MLTTUniverses/LogicalRelation/Introductions/Sigma.v`: `mkParamRedTy` for Σ, `redΣdom`, `redΣcodfst`, `fstRed` and `sndRed`
55. `MLTTUniverses/LogicalRelation/Introductions/SigmaPair.v`: `pairFstRed`, `pairSndRed`, `mkPair_isLRPair`, `pairSigRedTm` and `pairCongRed`; the proofs of `pair_wk`, `pair_fst` and `pair_snd` moved to `LibLogRel/LogRelIntroSigmaPairProp.v` on 2026-11-15, the file keeping `redtm_app_wk` and `RedTmEq_eta` as the library's instances and the other two deleted as unread, and `subst_wk_up` removed for `LibLogRel/Syntax/WeakeningSubstLemmas.v`'s `subst1_ren_wk_up`
56. `MLTTUniverses/LogicalRelation/Introductions/SigmaEta.v`: `sigEtaRed`, the projections transported to every weakening through the normal forms, and `theories/Validity/Introductions/Sigma.v`, `sigEtaValid`, stated for the relation; the proofs of `sig_ext_parts` and `RedTmEq_pair_eta` moved to `LibLogRel/LogRelIntroSigmaEtaProp.v` on 2026-11-15, the file keeping `redtm_app_wk` and `RedTmEq_eta` as the library's instances and the other two deleted as unread
57. `MLTTUniverses/LogicalRelation/Introductions/Codes.v`: and `theories/LogicalRelation/InstKripke.v` at `9ca549d`, `UnivEq` and `instKripkeFam`, for the codes of universes, Π and Σ; the universe code's proof, `RedTmEq_cU`, moved to `LibLogRel/LogRelIntroConstCodeProp.v` on 2026-11-15, the file keeping its statement as the library's instance
58. `MLTTUniverses/LogicalRelation/Introductions/Lift.v`: from the lifts recorded in the universe case and cumulativity; the lift's proof moved to `LibLogRel/LogRelIntroLiftProp.v` on 2026-11-15
59. `MLTTUniverses/Validity/Validity.v`: (`per_ctx_env`) and `theories/Core/Completeness/LogicalRelation/Definitions.v` (`rel_exp_under_ctx`) at `2643df3`, for substitutions into well-formed contexts, homogeneous in contexts; since 2026-11-15 the definitions are abbreviations of `LibLogRel/ValidityProp.v`'s at D3's relation
60. `MLTTUniverses/Validity/Properties.v`: `per_ctx_env_right_irrel`, `per_ctx_env_left_irrel`, `per_ctx_env_sym` and `per_ctx_env_trans`; pointwise equality and weakening written here; since 2026-11-15 the proofs are `LibLogRel/ValidityProp.v`'s, of which the lemmas are instances; `VCtx_wf`, which nothing read, deleted on 2026-11-16
61. `MLTTUniverses/Validity/Escape.v`: `soundCtxId`, `idSubst`, `escapeValidTy` and `escapeValidTm`, for D3's validity; since 2026-11-15 the proofs of `VCtx_id`, `VTyEq_RedTyEq` and `VTmEq_RedTmEq` are `LibLogRel/ValidityEscapeProp.v`'s, of which they are instances.
62. `MLTTUniverses/Validity/Structural.v`: `Properties.v` and `Validity.v` (`validSnoc`) at `9ca549d`, symmetry, transitivity and conversion of valid judgments, for D3's validity; conversion of the last type of a context written here; since 2026-11-15 its proofs are `LibLogRel/ValidityStructuralProp.v`'s, of which its lemmas are instances; `VTyEq_at`, `VTmEq_at`, `VTyEq_ctx`, `VTmEq_ctx`, `VTyEq_ctx_conv` and `VTmEq_ctx_conv`, which nothing read, deleted on 2026-11-16.
63. `MLTTUniverses/Validity/Introductions/Universe.v`: `UValid` and `univValid`, at every level; the lifts written here
64. `MLTTUniverses/Validity/Substitution.v`: `consSubst`, `liftSubst'`, `substS` and `substSTm`, for D3's validity
65. `MLTTUniverses/Validity/Introductions/Nat.v`: `natValid`, `natValidU`, `zeroValid`, `succValid`, `natElimCongValid`, `natElimZeroValid` and `natElimSuccValid`; the validity of the successor case's type comes from Π's, as in LogRel-Coq
66. `MLTTUniverses/Validity/Introductions/Pi.v`: `Application.v` and `SimpleArr.v` at `9ca549d`, `PiValid`, `PiValidU`, `appcongValid` and `simpleArrValid`, without the domain and codomain inversions that validity indexed by derivations needs
67. `MLTTUniverses/Validity/Introductions/SigmaPair.v`: `pairFstValid`, `pairSndValid` and `pairCongValid`, pairs taking the annotations of D3's `TermPairCong`
68. `MLTTUniverses/Validity/Introductions/IdElim.v`: `substIdElimMotive`, `IdElimValid` and `IdElimReflValid`, the right motive's context obtained by conversion of the last types of a context
69. `MLTTUniverses/Validity/Introductions/Decoding.v`: by weak-head expansion as in LogRel-Coq `theories/Validity/Introductions/Nat.v` at `9ca549d` (`natElimZeroValid`)
70. `MLTTUniverses/Validity/Introductions/LiftCodes.v`: by weak-head expansion as in LogRel-Coq `theories/Validity/Introductions/Nat.v` at `9ca549d` (`natElimZeroValid`)
71. `MLTTUniverses/Fundamental/Definitions.v`: `FundCon` to `FundTmEq`, asking for a level instead of validity derivations; since 2026-11-15 each is `LibLogRel/FundamentalDefProp.v`'s at D3's relation
72. `MLTTUniverses/Fundamental/CasesConv.v`, removed on 2026-11-16: the cases for conversion of types and of terms of functions, natural numbers and the empty type, and the equivalence rules, the cases for decoding new; now `LibLogRel/FundamentalCasesConvProp.v` and `LibLogRel/FundamentalCasesConvElProp.v` (notes 165 and 166 of LibLogRel's ledger) [123]
73. `MLTTUniverses/Fundamental/CasesConvCodes.v`, removed on 2026-11-16: the cases for conversion of codes and their lifts, new with D3's universes, in the shape of LogRel-Coq `theories/Fundamental.v` at `9ca549d`; now `LibLogRel/FundamentalCasesConvCodesProp.v` (note 167 of LibLogRel's ledger) [123]
74. `MLTTUniverses/TypingProperties/SubstitutionConv.v`: `Fundamental_subst_conv` in `theories/Fundamental.v`, rewritten for D3's validity as `VCtx_ConvSubst`; `_typing_subst` in `theories/TypingProperties/Substitution.v`; `subst_refl` and `typing_subst1` in `theories/TypingProperties/SubstConsequences.v`; conclusions stated as `inhabited`
75. `MLTTUniverses/TypingProperties/TypeConstructors.v`: `type_hd_view` in `theories/TypingProperties/PropertiesDefinition.v`, here a match on the types; `_ty_conv_inj` in `theories/TypingProperties/LogRelConsequences.v`, by cases on the derivation of D3's relation; `prod_ty_inj`, `sig_ty_inj` and `id_ty_inj` in `theories/TypingProperties/TypeInjectivityConsequences.v`; `univ_ty_inj` written here
76. `MLTTUniverses/TypingProperties/Boundary.v`: `boundary_ty_conv_l` and the like of LogRel-Coq `theories/TypingProperties/Boundary.v` at `9ca549d`, proved by escape of D3's fundamental lemma instead of by induction
77. `MLTTUniverses/TypingProperties/SubjectReduction.v`: its section `SubjectReduction`; the cases of decoding and lifts, and the generation helpers, written here
78. `MLTTUniverses/TypingProperties/NormalisationDefinition.v`: from LogRel-Coq `theories/TypingProperties/NormalisationDefinition.v` at `9ca549d`; unchanged but for its imports
79. `MLTTUniverses/TypingProperties/Normalisation.v`: `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, read off the relation at the declarative instance rather than at a second instance
80. `MLTTUniverses/TypingProperties/NormalisationType.v`: `theories/TypingProperties/LogRelConsequences.v` at `9ca549d`, through `MLTTSigmaId/TypingProperties/Normalisation.v`; decidability of reduction and the recursion on accessibility written here; added 2026-10-20
81. `MLTTUniverses/TypingProperties/Consistency.v`: its section `Consistency`; the term related at the empty type by the fundamental lemma rather than normalised
82. `MLTTUniverses/TypingProperties/Stability.v`: from LogRel-Coq `theories/TypingProperties/SubstConsequences.v` at `9ca549d` (`ctx_refl`, `conv_well_subst1`, `_stability1`, `_conv_well_subst`, sections `Stability` and `ElimSuccHyp`); from D3's `typing_subst`, with no class parameter
83. `MLTTUniverses/TypingProperties/ConvCtx.v`: from LogRel-Coq `theories/TypingProperties/Stability.v` at `9ca549d` (sections `ConvCtx` and `TypingStronger`) and `_idElimMotiveCtxConv` of `theories/TypingProperties/Boundary.v`; conclusions stated as `inhabited`; `conv_ctx_wf` written here
84. `MLTTUniverses/TypingProperties/TypeUniqueness.v`: as adapted for D3; added 2026-10-20
85. `MLTTUniverses/AlgorithmicJudgments.v`: the rules of universes, decodings, codes and lifts, replacing those of types as terms, written here; added 2026-10-20
86. `MLTTUniverses/Algorithmic/ConvProperties.v`: from LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d`; its section TermTypeConv, for a universe à la Russell, replaced by `algo_conv_neu_el` and `algo_conv_tm_el`, written here; added 2026-10-20
87. `MLTTUniverses/Algorithmic/ConvWeakening.v`: the cases of universes, decodings, codes and lifts written here; added 2026-10-20
88. `MLTTUniverses/Algorithmic/TypingWeakening.v`: from LogRel-Coq `theories/Algorithmic/AlgorithmicTypingProperties.v` at `9ca549d`; the cases of codes and lifts written here, and determinism proved by one inversion for every rule; added 2026-10-20
89. `MLTTUniverses/Algorithmic/ConvSoundness.v`: from LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d` (sections Invariants and ConvSoundness); one induction with `inhabited` conclusions, the neutral cases through `type_uniq`; the cases of universes, decodings, codes and lifts written here; added 2026-10-20
90. `MLTTUniverses/Algorithmic/TypingSoundness.v`: from LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d` (from `BundledTypingInduction` to the end); one induction with `inhabited` conclusions, uniqueness through `type_uniq`; the cases of universes, decodings, codes and lifts written here; added 2026-10-20
91. `MLTTUniverses/Algorithmic/ConvConvBasics.v`: a decidable type that is inhabited has an element, the decision of `in_ctx`, the head of a weak-head normal type read off its conversion (`ty_conv_inj`), weak-head normal forms in Type (`normalising_type`), and declarative facts across convertible contexts; added 2026-10-20
92. `MLTTUniverses/Algorithmic/ConvConv.v`: from LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d` (section AlgoConvConv); one induction with `inhabited` declarative premises instead of D2's bundled one, the Type-valued output computed through `ConvConvBasics.v`; the cases of universes, decodings, codes and lifts written here; added 2026-10-20
93. `MLTTUniverses/Algorithmic/ConvSymmetry.v`: from LogRel-Coq `theories/Algorithmic/TypedConvPER.v` at `9ca549d` (section Symmetry); one induction with `inhabited` declarative premises, as in `ConvConv.v`, a change of type by `algo_conv_retype`; the cases of universes, decodings, codes and lifts written here; added 2026-10-20
94. `MLTTUniverses/Algorithmic/ConvTransitivityBasics.v`: derivations moved to a convertible context, the output types of chained neutral conversions related by uniqueness of types, and a tactic discarding impossible inversion cases; added 2026-10-20
95. `MLTTUniverses/Algorithmic/ConvTransitivity.v`: from LogRel-Coq `theories/Algorithmic/TypedConvPER.v` at `9ca549d` (section Transitivity); one context instead of two convertible ones, the second derivation moved by `ConvConv.v`, `inhabited` premises, neutral output types related by uniqueness of types; the cases of universes, decodings, codes and lifts written here; added 2026-10-20
96. `MLTTUniverses/Algorithmic/IntermediateData.v`: from LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d` (the bundled conversion records and module BundledIntermediateData); one intermediate tag `ai` over declarative typing and reduction instead of D2's `bn` and `bni`, well-typedness `inhabited`; added 2026-10-20; since 2026-10-20 its contexts, types and terms are `inhabited` declarative judgments and its reductions an `inhabited` declarative one beside an untyped one, so that it is a generic typing instance
97. `MLTTUniverses/Algorithmic/IntermediateConv.v`: from LogRel-Coq `theories/Algorithmic/TypedConvInstances.v` at `9ca549d` (ConvTypeAlgProperties, ConvTermAlgProperties and their intermediate counterparts); each field proved once, at `ai`; the fields of universes, decodings and codes written here; added 2026-10-20
98. `MLTTUniverses/Algorithmic/IntermediateNeuStructural.v`: from LogRel-Coq `theories/Algorithmic/TypedConvInstances.v` at `9ca549d` (ConvNeuAlgProperties, its partial equivalence, conversion, weakening and neutrality fields); at `ai`, whose neutral conversion infers a type convertible to the given one, the reduction of that type computed by `normalising_type`; added 2026-10-20
99. `MLTTUniverses/Algorithmic/IntermediateNeu.v`: from LogRel-Coq `theories/Algorithmic/TypedConvInstances.v` at `9ca549d` (ConvNeuAlgProperties, its congruence fields); each side's well-typedness read off the declarative congruence by boundaries; the lift field written here; added 2026-10-20
100. `MLTTUniverses/Algorithmic/IntermediateTyping.v`: from LogRel-Coq `theories/Algorithmic/TypedConvInstances.v` at `9ca549d` (the intermediate instance's reuse of the declarative fields); each field the declarative instance's, read through `inhabited`; added 2026-10-20
101. `MLTTUniverses/Algorithmic/IntermediateInstance.v`: from LogRel-Coq `theories/Algorithmic/TypedConvInstances.v` at `9ca549d` (module IntermediateTypingProperties from RedTermIntProperties); the declarative half of each reduction from the declarative instance, the untyped half built from the premises', fields of decodings and lifts written here; added 2026-10-20
102. `MLTTUniverses/Algorithmic/ConvCompleteness.v`: from LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d` (section Completeness); the fundamental lemma escaped at `ai` alone, conclusions `inhabited`; added 2026-10-20
103. `MLTTUniverses/Algorithmic/TypingCompleteness.v`: written here, following LogRel-Coq `theories/Decidability.v` and `theories/TypingProperties/LogRelConsequences.v` at `9ca549d` (completeness of algorithmic typing); by induction on declarative derivations rather than the fundamental lemma at a bundled algorithmic instance; added 2026-10-20
104. `MLTTUniverses/TypingProperties/DeepNormDefinition.v`: from LogRel-Coq `theories/TypingProperties/NormalisationDefinition.v` at `9ca549d` (deep normalisation up to its induction principle), as adapted for D2; the cases of universes, decodings, codes and lifts, and the example `dnorm_code_arrow`, written here; added 2026-10-20
105. `MLTTUniverses/Algorithmic/DeepNormalisation.v`: from LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d` (sections AlgoConvNorm and CompleteNormalisation); the corollaries `inhabited`, without the class DeepNormalisation; added 2026-10-20
106. `MLTTUniverses/TypingProperties/DeepNormProperties.v`: from LogRel-Coq `theories/TypingProperties/NormalisationDefinition.v` at `9ca549d` (lemmas `dnf_whnf` and `dnf_det`), as adapted for D2; `dnf_ren` left out; the projections for one judgment written here; added 2026-10-20
107. `MLTTUniverses/Checker/DeepNormBounds.v`: written here; the heights of deep normalisation derivations, the problems and their bounds, and the accessibility of the relation `below`; added 2026-10-20
108. `MLTTUniverses/Checker/DeepNormType.v`: written here, following the recursion on accessibility of `TypingProperties/NormalisationType.v`, over LogRel-Coq's deep normalisation at `9ca549d`; `inhabited` deep normalisation to a derivation in `Type`; added 2026-10-20
109. `MLTTUniverses/Checker/DecisionBasics.v`: D2's file, which follows LogRel-Coq `theories/Checkers/Termination.v` at `9ca549d` (section ConversionTerminates); weak-head normal forms from `inhabited` typing written here; added 2026-10-20
110. `MLTTUniverses/Checker/ConvInvariants.v`: D2's `Algorithmic/ConvInvariants.v`, which follows LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d` (section Invariants), its lemmas for types; only the pre-conditions, as `inhabited` facts, with proofs from D3's soundness; the case of decodings written here; added 2026-10-20
111. `MLTTUniverses/Checker/ConvInvariantsTerm.v`: D2's `Algorithmic/ConvInvariantsTerm.v` and `ConvInvariantsSigId.v`, as for note 110; the cases of codes written here; added 2026-10-20
112. `MLTTUniverses/Checker/ConvDecision.v`: D2's file, which follows LogRel-Coq `theories/Checkers/Functions.v` and `theories/Checkers/Termination.v` at `9ca549d`; pre-conditions `inhabited`; the cases of universes, codes, decodings and lifts written here; added 2026-10-20
113. `MLTTUniverses/Checker/ConvDecisionClosed.v`: D2's file, which follows LogRel-Coq `theories/Decidability.v` at `9ca549d`; the declarative decisions are of `inhabited` judgments; added 2026-10-20
114. `MLTTUniverses/Checker/ConvInvariantsNeu.v`: D2's `Algorithmic/ConvInvariants.v` and `ConvInvariantsElim.v`, their lemmas for neutrals, as for note 110; the case of lifts written here; added 2026-10-20
115. `MLTTUniverses/Checker/TypingDecisionBasics.v`: written here; the contexts and types of the typing decision's subproblems from soundness of algorithmic typing, as `inhabited` judgments, after the premises LogRel-Coq's `theories/Checkers/Functions.v` at `9ca549d` establishes; the steps for J from `Algorithmic/TypingSoundness.v`; added 2026-10-20
116. `MLTTUniverses/Checker/CheckDecision.v`: the first part of D2's `Checker/TypingDecision.v`, which follows LogRel-Coq `theories/Checkers/Functions.v` at `9ca549d`; contexts and checked types `inhabited`; the inference of a universe written here; added 2026-10-20
117. `MLTTUniverses/Checker/TypingDecision.v`: the recursion of D2's `Checker/TypingDecision.v`, which follows LogRel-Coq `theories/Checkers/Termination.v` at `9ca549d` (section TypingTerminates); D2's rule for terms that infer the universe dropped; the cases of universes, decodings, codes and lifts written here; added 2026-10-20
118. `MLTTUniverses/Checker/Decidability.v`: D2's file, which follows LogRel-Coq `theories/Decidability.v` at `9ca549d`; the declarative decisions and their preconditions are `inhabited` judgments; added 2026-10-20
119. `MLTTUniverses/Algorithmic/NeuElimFacts.v`: the declarative facts of J's neutral conversion, once derived in each of `ConvConv.v`, `ConvSymmetry.v`, `ConvTransitivityBasics.v` and `Checker/ConvInvariantsNeu.v`; added 2026-10-20
120. `MLTTUniverses/GenericDeterminism.v`: since 2026-10-22 the lemmas `redtm_whnf` to `whredtm_whnf` but `redtmwf_det` are in `LibLogRel/GenericDeterminism.v`, and the instance `WhRedLaws_term` is written here, as in D2
121. `MLTTUniverses/LogicalRelation/Introductions/IdElim.v`: `idElimPropCongRed` and `idElimCongRed`; the eliminator's proof moved to `LibLogRel/LogRelIntroIdElimProp.v` on 2026-11-14
122. `MLTTUniverses/LogicalRelation/Introductions/Id.v`: the proofs of `RedTmEq_cId` and `RedTmEq_refl` moved to `LibLogRel/LogRelIntroIdProp.v` on 2026-11-15, the file keeping `redtm_app_wk` and `RedTmEq_eta` as the library's instances and the other two deleted as unread
123. `MLTTUniverses/Fundamental/Fundamental.v`: since 2026-11-15 its cases for conversion of terms of Σ and identity types are `LibLogRel/FundamentalCasesConvSigIdProp.v`'s, given D3's validity of each rule and cumulativity; `Fundamental/CasesConvSigId.v`, which stated them, removed (note 164 of LibLogRel's ledger); since 2026-11-16 so are its other cases for conversion but those of codes, by `LibLogRel/FundamentalCasesConvProp.v` and `LibLogRel/FundamentalCasesConvElProp.v`, and `Fundamental/CasesConv.v` is removed (note 72); since 2026-11-16 also those of codes, by `LibLogRel/FundamentalCasesConvCodesProp.v`, and `Fundamental/CasesConvCodes.v` is removed (note 73).
