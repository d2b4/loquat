# Source ledger: MLTT

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## MLTT

D1, the core of Martin-Löf type theory: Π with η, one universe, natural
numbers and the empty type. Adapted from LogRel-Coq (Adjedj,
Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP
2024), <https://github.com/CoqHott/logrel-coq>, MIT, at commit
`9ca549d553bd41a6c00efb0655d23fa9a8dabd48` (2025-05-13), read on
2026-10-18; notice in `licenses/LogRel-Coq.txt`. Common changes: Σ
types and identity types are removed; the Smpl plugin, which the pinned
libraries do not include, is replaced by redefining the refolding
tactic; the deprecated `fixme` axiom of `Utils.v` is removed; imports
use `Stdlib` for Rocq 9.1; and files over 250 lines are split, so one
upstream file may have several rows. The upstream Autosubst support
files (`core.v`, `unscoped.v`) come from Autosubst-OCaml, also MIT.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTT/AutoSubst/Ast.v` | adapted | LogRel-Coq `theories/AutoSubst/Ast.v` at `9ca549d` [1] |
| `MLTT/AutoSubst/AstExt.v` | adapted | The same file, extensionality and composition of renamings |
| `MLTT/AutoSubst/AstComp.v` | adapted | The same file, the remaining compositions |
| `MLTT/AutoSubst/AstLaws.v` | adapted | The same file, the σ-calculus laws |
| `MLTT/AutoSubst/AstNotations.v` | adapted | The same file, instances, notations and `asimpl`; module wrapper removed |
| `MLTT/AutoSubst/Extra.v` | adapted | LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d`; `arr_ren1`, which nothing used, deleted [2] |
| `MLTT/Syntax/Context.v` | ported | LogRel-Coq `theories/Syntax/Context.v` at `9ca549d` |
| `MLTT/Notations.v` | adapted | LogRel-Coq `theories/Notations.v` at `9ca549d` [3] |
| `MLTT/Syntax/NormalForms.v` | adapted | LogRel-Coq `theories/Syntax/NormalForms.v` at `9ca549d`, without the Σ and identity forms; `isNat_zero`, `isNat_succ`, `isNat_ne`, `isNat_uniq`, `not_can_whne` and `not_whne_can`, which nothing used, deleted; the stacks (`dest_entry`, `ty_entry`, `nat_entry`, `zip1`, `stack`, `zip`), which nothing used, deleted on 2026-11-15 |
| `MLTT/Syntax/NormalFormsRen.v` | adapted | The same file, its renaming lemmas |
| `MLTT/Syntax/Weakening.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d` [4] |
| `MLTT/Syntax/WeakeningSimpl.v` | adapted | The same file, normal forms under weakening and `bsimpl` |
| `MLTT/Syntax/WeakeningLemmas.v` | adapted | The same file, rewriting equations that mention term constructors; `wk_arr` and `wk_comp`, which nothing used, deleted [5] |
| `MLTT/Syntax/UntypedReduction.v` | adapted | LogRel-Coq `theories/Syntax/UntypedReduction.v` at `9ca549d`, reduction and determinism, without projections and J; `cored`, which nothing used, deleted on 2026-11-04; its tactic `inv_whne`, which shadowed `Syntax/NormalForms.v`'s, deleted on 2026-11-05, `whnf_nored` proved from `whne_nored` as in D3 |
| `MLTT/Syntax/UntypedReductionLemmas.v` | adapted | The same file, stability under renaming and congruence lemmas |
| `MLTT/Syntax/All.v` | ported | LogRel-Coq `theories/Syntax/All.v` at `9ca549d`, listing the split files |
| `MLTT/DeclarativeTyping.v` | adapted | LogRel-Coq `theories/DeclarativeTyping.v` at `9ca549d`, the five mutual judgments, without the Σ and identity rules |
| `MLTT/DeclarativeInstances.v` | adapted | The same file, typed reduction, neutral conversion and the instances; its record of typed reduction is LibLogRel's `RedClosureClass` since 2026-11-16 |
| `MLTT/DeclarativeInduction.v` | adapted | The same file, the induction principle and generation |
| `MLTT/Examples.v` | written | The declarative rules of LogRel-Coq, as adapted here |
| `MLTT/GenericTyping.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [6] |
| `MLTT/GenericTypingProperties.v` | adapted | The same file, the property classes for contexts, types, typing and conversion, without Σ and identity types [7] |
| `MLTT/GenericTypingBundle.v` | adapted | The same file, the classes for neutral conversion and reduction, the bundle and its hints [8] |
| `MLTT/GenericTypingRenToWk.v` | adapted | The same file, the `renToWk` tactic [9] |
| `MLTT/GenericConsequences.v` | adapted | The same file, meta-conversion and well-typed reduction; `redtmwf_appwk`, which nothing used, deleted [10] |
| `MLTT/GenericDerived.v` | adapted | The same file, derived rules for arrows, identity and composition; `convneu_simple_app`, `ty_id`, `ty_id'`, `redtm_id_beta`, `convtm_id`, `ty_comp` and `redtm_comp_beta`, which nothing used, deleted [11] |
| `MLTT/GenericDerivedComp.v` | adapted | The same file, conversion of compositions, η and congruence of abstraction; `convtm_comp_app` and `convtm_comp`, which nothing used, deleted |
| `MLTT/GenericDeterminism.v` | adapted | The same file, determinism of typed reduction; `isWfFun_isFun`, which nothing used, deleted [12] |
| `MLTT/TypingProperties/DeclarativeProperties.v` | adapted | LogRel-Coq `theories/TypingProperties/DeclarativeProperties.v` at `9ca549d` [13] |
| `MLTT/TypingProperties/DeclarativeBoundaries.v` | ported | The same file, boundaries and typed reduction; the consequences of typed reduction that name no former moved to `LibLogRel/RedClosureProps.v` on 2026-11-16, its weakening staying |
| `MLTT/TypingProperties/WeakDeclarativeInstance.v` | adapted | The same file, the weak declarative instance of the generic interface, without the Σ and identity cases; and LogRel-Coq `theories/TypingProperties/SubstConsequences.v` at `9ca549d`, its section `ElimSuccHyp` [32] |
| `MLTT/TypingProperties/Examples.v` | written | The generic interface of LogRel-Coq, as adapted here |
| `MLTT/GenericAll.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d`: re-exports the files that one is split into |
| `MLTT/LogicalRelation/Definition/Prelude.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Prelude.v` at `9ca549d` [14] |
| `MLTT/LogicalRelation/Definition/Universe.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Universe.v` at `9ca549d`; `level_unique'`, which nothing used, deleted [15] |
| `MLTT/LogicalRelation/Definition/Ne.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Ne.v` at `9ca549d` [16] |
| `MLTT/LogicalRelation/Definition/Poly.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Poly.v` at `9ca549d` [17] |
| `MLTT/LogicalRelation/Definition/Pi.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Pi.v` at `9ca549d` [18] |
| `MLTT/LogicalRelation/Definition/Nat.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Nat.v` at `9ca549d` [19] |
| `MLTT/LogicalRelation/Definition/Empty.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Empty.v` at `9ca549d` [20] |
| `MLTT/LogicalRelation/Definition/Def.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Def.v` at `9ca549d`, without the Σ and identity cases; `LRbuild0`, `rec1`, `LogRel1`, `LRPi_`, `redTmRecFwd` and `redTmRecBwd`, which nothing used, deleted |
| `MLTT/LogicalRelation/Definition/Helper.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Helper.v` at `9ca549d`, without the Σ and identity parts; `eta`, `beta_pack` and `beta_ad`, which nothing used, deleted |
| `MLTT/LogicalRelation.v` | adapted | LogRel-Coq `theories/LogicalRelation.v` at `9ca549d`, without `Sig` and `Id` |
| `MLTT/LogicalRelation/Examples.v` | written | The logical relation of LogRel-Coq, as adapted here |
| `MLTT/LogicalRelation/Induction.v` | adapted | LogRel-Coq `theories/LogicalRelation/Induction.v` at `9ca549d`; `LR_rec`, which nothing used, deleted [21] |
| `MLTT/LogicalRelation/Inversion.v` | adapted | The same file, its inversion principles, without the Σ and identity cases; `invLRU` and `invLRne`, which nothing used, deleted |
| `MLTT/LogicalRelation/Escape.v` | adapted | LogRel-Coq `theories/LogicalRelation/Escape.v` at `9ca549d`, without the Σ and identity cases; `escapeConv`, which nothing used, deleted |
| `MLTT/LogicalRelation/Irrelevance.v` | adapted | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d`, without the Σ and identity cases |
| `MLTT/LogicalRelation/Symmetry.v` | adapted | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d`, without the Σ and identity cases |
| `MLTT/LogicalRelation/TransitivityLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d` [22] |
| `MLTT/LogicalRelation/Transitivity.v` | adapted | The same file, from there to `transLR`, without the Σ and identity cases |
| `MLTT/LogicalRelation/TransitivityConsequences.v` | adapted | The same file, from `perLRTy` to the end; `kripkeLRurefl`, which nothing used, deleted |
| `MLTT/LogicalRelation/Weakening.v` | adapted | LogRel-Coq `theories/LogicalRelation/Weakening.v` at `9ca549d`, without the Σ and identity cases |
| `MLTT/LogicalRelation/Neutral.v` | adapted | LogRel-Coq `theories/LogicalRelation/Neutral.v` at `9ca549d`, without the Σ and identity cases; `neuTerm`, which nothing used, deleted |
| `MLTT/LogicalRelation/InstKripke.v` | adapted | LogRel-Coq `theories/LogicalRelation/InstKripke.v` at `9ca549d`; `instKripkeTm` and `instKripkeFamConvTm`, which nothing used, deleted |
| `MLTT/LogicalRelation/Reduction.v` | adapted | LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d`; `redwfSubst`, `redSubstTmEq'` and `redwfSubstTmEq`, which nothing used, deleted [23] |
| `MLTT/LogicalRelation/NormalRed.v` | adapted | LogRel-Coq `theories/LogicalRelation/NormalRed.v` at `9ca549d`, without the Σ and identity cases; `normRedNe0`, which nothing used, deleted |
| `MLTT/LogicalRelation/Properties.v` | adapted | LogRel-Coq `theories/LogicalRelation/Properties.v` at `9ca549d`, listing the split files |
| `MLTT/LogicalRelation/Introductions/Universe.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Universe.v` at `9ca549d` |
| `MLTT/LogicalRelation/Introductions/Poly.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Poly.v` at `9ca549d` |
| `MLTT/LogicalRelation/Introductions/Pi.v` | adapted | LogRel-Coq `theories/LogicalRelation/Introductions/Pi.v` at `9ca549d`; `LRPiPoly`, which nothing used, deleted |
| `MLTT/LogicalRelation/Introductions/Application.v` | adapted | LogRel-Coq `theories/LogicalRelation/Introductions/Application.v` at `9ca549d`; `codSubst`, which nothing used, deleted [24] |
| `MLTT/LogicalRelation/Introductions/SimpleArr.v` | adapted | LogRel-Coq `theories/LogicalRelation/Introductions/SimpleArr.v` at `9ca549d`; `polyRedArrExt`, which nothing used, deleted |
| `MLTT/LogicalRelation/Introductions/Nat.v` | adapted | LogRel-Coq `theories/LogicalRelation/Introductions/Nat.v` at `9ca549d`; since 2026-11-04 without `liftSubst_singleSubst_eq`, `liftSubst_scons_eq` at `ids`, with which this file and `Validity/Introductions/Nat.v` rewrite |
| `MLTT/LogicalRelation/Introductions/Empty.v` | ported | LogRel-Coq `theories/LogicalRelation/Introductions/Empty.v` at `9ca549d` |
| `MLTT/Validity/Validity.v` | adapted | LogRel-Coq `theories/Validity/Validity.v` at `9ca549d`, up to its section `Inductions` |
| `MLTT/Validity/Induction.v` | adapted | The same file, from its section `Inductions` to the end |
| `MLTT/Validity/Irrelevance.v` | adapted | LogRel-Coq `theories/Validity/Irrelevance.v` at `9ca549d`, up to `transValid` |
| `MLTT/Validity/IrrelevancePER.v` | adapted | The same file, from `perValid` to the end; `irrValidTyRfl` and `irrelevanceLift`, which nothing used, deleted |
| `MLTT/Validity/Properties.v` | adapted | LogRel-Coq `theories/Validity/Properties.v` at `9ca549d`, up to `embValidTyOne`; `wellformedSubstEq`, which nothing used, deleted |
| `MLTT/Validity/Escape.v` | adapted | The same file, from `soundCtxId` to the end; `escapeValid` and `escapeValidTy`, which nothing used, deleted |
| `MLTT/Validity/ValidityTactics.v` | adapted | LogRel-Coq `theories/Validity/ValidityTactics.v` at `9ca549d`, up to its module `Examples` |
| `MLTT/Validity/ValidityTacticsMore.v` | adapted | The same file, from its module `Examples` to the end; its lemmas stated as `Example`s, since examples are what they are [25] |
| `MLTT/Validity/Introductions/Universe.v` | ported | LogRel-Coq `theories/Validity/Introductions/Universe.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Var.v` | adapted | LogRel-Coq `theories/Validity/Introductions/Var.v` at `9ca549d`; `var1Valid`, which nothing used, deleted |
| `MLTT/Validity/Introductions/Poly.v` | adapted | LogRel-Coq `theories/Validity/Introductions/Poly.v` at `9ca549d`, without the unused `eq_subst_1` |
| `MLTT/Validity/Introductions/Pi.v` | ported | LogRel-Coq `theories/Validity/Introductions/Pi.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Application.v` | ported | LogRel-Coq `theories/Validity/Introductions/Application.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Lambda.v` | adapted | LogRel-Coq `theories/Validity/Introductions/Lambda.v` at `9ca549d`, up to `betaValid`, with the substitution equations stated in `Poly.v` and `LibLogRel` used from there |
| `MLTT/Validity/Introductions/Eta.v` | adapted | The same file, from `redtm_app_helper` to the end, with the section's context restated |
| `MLTT/Validity/Introductions/SimpleArr.v` | ported | LogRel-Coq `theories/Validity/Introductions/SimpleArr.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Nat.v` | ported | LogRel-Coq `theories/Validity/Introductions/Nat.v` at `9ca549d` |
| `MLTT/Validity/Introductions/Empty.v` | ported | LogRel-Coq `theories/Validity/Introductions/Empty.v` at `9ca549d` |
| `MLTT/Fundamental/Definitions.v` | ported | LogRel-Coq `theories/Fundamental.v` at `9ca549d`, its records `FundCon` to `FundSubstConv` |
| `MLTT/Fundamental/Cases.v` | adapted | The same file, the cases from `FundConNil` to `FundTmEqFunEta` [26] |
| `MLTT/Fundamental/CasesConv.v` | adapted | The same file, the cases from `FundTmEqRefl` to `FundTmEqEmptyElimCong`, without Σ and identity types [27] |
| `MLTT/Fundamental/Fundamental.v` | adapted | The same file, from `Fundamental` to the end, without the Σ and identity cases |
| `MLTT/TypingProperties/NormalisationDefinition.v` | adapted | LogRel-Coq `theories/TypingProperties/NormalisationDefinition.v` at `9ca549d` [28] |
| `MLTT/TypingProperties/DeepNormDefinition.v` | adapted | The same file, deep normalisation up to its induction principle, without the Σ and identity cases [29] |
| `MLTT/TypingProperties/DeepNormProperties.v` | adapted | The same file, its lemmas `dnf_whnf`, `dnf_ren` and `dnf_det`, without the Σ and identity cases |
| `MLTT/TypingProperties/PropertiesDefinition.v` | adapted | LogRel-Coq `theories/TypingProperties/PropertiesDefinition.v` at `9ca549d` [30] |
| `MLTT/TypingProperties/Substitution.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d` [31] |
| `MLTT/TypingProperties/Boundary.v` | adapted | The same file, its section `Boundary` to `boundary_ctx_conv_l`, without the Σ and identity cases |
| `MLTT/TypingProperties/ConvCtx.v` | adapted | The same file, its sections `ConvCtx` and `TypingStronger`, without `idElimMotiveCtxConv`; `conv_well_subst`, which nothing used, deleted; `ConvCtxTrans` by `LibLogRel/SubstStability.v`'s since 2026-11-16; `in_ctx_conv_r`, `in_ctx_conv_l` and `stability1` deleted on 2026-11-17, their callers using that file's |
| `MLTT/TypingProperties/TypeConstructors.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d` [33] |
| `MLTT/TypingProperties/TypeInjectivity.v` | adapted | LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d`; `conv_univ_r`, which nothing used, deleted [34] |
| `MLTT/TypingProperties/SubjectReduction.v` | adapted | The same file, its section `SubjectReduction`, without the cases of projections and J [35] |
| `MLTT/TypingProperties/NormalisationInstance.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d` [36] |
| `MLTT/TypingProperties/Normalisation.v` | adapted | The same file, the section `Normalisation` from `_tm_norm` [37] |
| `MLTT/TypingProperties/WhClassification.v` | adapted | LogRel-Coq `theories/TypingProperties/TypeInjectivityConsequences.v` at `9ca549d`; `nat_isNat`, `neutral_isNeutral` and `isType_ty`, which nothing used, deleted [38] |
| `MLTT/TypingProperties/Consistency.v` | adapted | LogRel-Coq `theories/TypingProperties/NormalisationConsequences.v` at `9ca549d` [39] |
| `MLTT/TypingProperties/Canonicity.v` | written | The statement of `nat_canonicity` in the same file's section `Canonicity` [40] |
| `MLTT/TypingProperties/NeutralConv.v` | adapted | LogRel-Coq `theories/TypingProperties/NeutralConvProperties.v` at `9ca549d` [41] |
| `MLTT/TypingProperties/NeutralConvPER.v` | adapted | The same section from `conv_neu_sym`, without the cases of projections and J |
| `MLTT/TypingProperties/DeclarativeInstance.v` | adapted | The same file, its module `DeclarativeTypingProperties`, without the Σ case [42] |
| `MLTT/AlgorithmicJudgments.v` | adapted | LogRel-Coq `theories/AlgorithmicJudgments.v` at `9ca549d` [43] |
| `MLTT/AlgorithmicInstances.v` | adapted | The same file, from its instances to the end, without untyped conversion [44] |
| `MLTT/AlgorithmicExamples.v` | written | The algorithmic rules of LogRel-Coq, as adapted here |
| `MLTT/UntypedConversion.v` | adapted | LogRel-Coq `theories/AlgorithmicJudgments.v` at `9ca549d` [45] |
| `MLTT/Algorithmic/Bundled.v` | adapted | LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d`, the tags and records of the bundled judgments |
| `MLTT/Algorithmic/BundledInstances.v` | adapted | The same file, its modules `BundledTypingData` and `BundledIntermediateData` [46] |
| `MLTT/Algorithmic/ConvInvariants.v` | adapted | The same file, its section `Invariants` up to `neuAppCongAlg_concl`, without the Σ and identity cases |
| `MLTT/Algorithmic/ConvInvariantsElim.v` | adapted | The same section from `neuNatElimCong_prem0` to `neuConvRed_concl`, without the cases of projections and J; `neuConvRed_prem0`, which nothing used, deleted on 2026-11-04 |
| `MLTT/Algorithmic/ConvInvariantsTerm.v` | adapted | The same section from `termConvRed_prem3` to the end, without the Σ and identity cases |
| `MLTT/Algorithmic/BundledConv.v` | adapted | The same file, its section `BundledConv`, without the Σ and identity cases |
| `MLTT/Algorithmic/ConvSoundness.v` | adapted | The same file, its section `ConvSoundness` and `bn_conv_sound`; `algo_conv_sound_tm` written here |
| `MLTT/Algorithmic/BundledTyping.v` | adapted | The same file, its section `BundledTyping`, without the Σ and identity cases |
| `MLTT/Algorithmic/TypingSoundness.v` | adapted | The same file, from `BundledTypingInduction` to the end; `bn_alg_typing_sound`, which nothing used, deleted |
| `MLTT/Algorithmic/Soundness.v` | written | The soundness theorems of the same file [47] |
| `MLTT/Algorithmic/ConvWeakening.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d` [48] |
| `MLTT/Algorithmic/ConvProperties.v` | adapted | The same file, its sections `AlgoConvWh` [49] |
| `MLTT/Algorithmic/ConvConv.v` | adapted | The same file, its section `AlgoConvConv` up to `bundled_conv_conv`, without the Σ and identity cases |
| `MLTT/Algorithmic/ConvConvAlgo.v` | adapted | The same section, its corollary `algo_conv_conv` |
| `MLTT/Algorithmic/ConvSymmetry.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvPER.v` at `9ca549d`, its section `Symmetry`, without the Σ and identity cases |
| `MLTT/Algorithmic/ConvTransitivity.v` | adapted | The same file, its section `Transitivity`, without the Σ and identity cases [50] |
| `MLTT/Algorithmic/ConvInstances.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvInstances.v` at `9ca549d` [51] |
| `MLTT/Algorithmic/ConvNeuInstance.v` | adapted | The same module from `ConvNeuAlgProperties`, without the cases of projections and J [52] |
| `MLTT/Algorithmic/IntermediateConv.v` | adapted | The same file, its module `IntermediateTypingProperties` up to `ConvNeuIntProperties` [53] |
| `MLTT/Algorithmic/IntermediateInstance.v` | adapted | The same module from `RedTermIntProperties`, without the Σ and identity cases [54] |
| `MLTT/Algorithmic/ConvCompleteness.v` | adapted | LogRel-Coq `theories/TypingProperties/LogRelConsequences.v` at `9ca549d` [55] |
| `MLTT/Algorithmic/TypingWeakening.v` | adapted | LogRel-Coq `theories/Algorithmic/AlgorithmicTypingProperties.v` at `9ca549d` [56] |
| `MLTT/Algorithmic/TypingShapes.v` | adapted | The same file, its sections `SmallLarge` and `InferShape`, without `infer_sig` |
| `MLTT/Algorithmic/AlgorithmicTyping.v` | adapted | The same file, its module `AlgorithmicTypingProperties` up to `TypingAlgProperties` [57] |
| `MLTT/Algorithmic/AlgorithmicInstance.v` | adapted | The same module from `RedTermAlgProperties`, without the Σ and identity cases [58] |
| `MLTT/Algorithmic/TypingCompleteness.v` | written | The closed completeness theorems [59] |
| `MLTT/Algorithmic/DeepNormalisation.v` | adapted | LogRel-Coq `theories/Algorithmic/TypedConvProperties.v` at `9ca549d` [60] |
| `MLTT/Checker/DecisionBasics.v` | written | The type of decisions and the tactic refuting mismatched conversions written here [61] |
| `MLTT/Checker/ConvDecision.v` | written | LogRel-Coq `theories/Checkers/Functions.v` at `9ca549d` [62] |
| `MLTT/Checker/ConvDecisionClosed.v` | written | The decisions for well-typed sides [63] |
| `MLTT/Checker/TypingDecision.v` | written | LogRel-Coq `theories/Checkers/Functions.v` at `9ca549d` [64] |
| `MLTT/Checker/Decidability.v` | written | LogRel-Coq `theories/Decidability.v` at `9ca549d` [65] |
| `MLTT/Algorithmic/UConvInvariants.v` | adapted | LogRel-Coq `theories/Algorithmic/UntypedConvSoundness.v` at `9ca549d` [66] |
| `MLTT/Algorithmic/UConvSoundness.v` | adapted | The same file, its section `UConvSound`, without the Σ and identity cases; the closed corollaries written here |
| `MLTT/Algorithmic/UConvStrengthening.v` | adapted | LogRel-Coq `theories/Algorithmic/Strengthening.v` at `9ca549d`, its section `UConvStr`, without the Σ and identity cases |
| `MLTT/Algorithmic/UConvCompleteness.v` | adapted | LogRel-Coq `theories/Algorithmic/UntypedTypedConv.v` at `9ca549d` [67] |
| `MLTT/Algorithmic/UConvInvariantsRed.v` | adapted | LogRel-Coq `theories/Algorithmic/UntypedConvSoundness.v` at `9ca549d` [68] |
| `MLTT/Algorithmic/UConvTyped.v` | adapted | LogRel-Coq `theories/Algorithmic/UntypedTypedConv.v` at `9ca549d` [69] |
| `MLTT/Algorithmic/UConvClosed.v` | written | The closed implications and equivalences [70] |
| `MLTT/Algorithmic/UTyping.v` | written | The tag `ual` for algorithmic typing over untyped conversion [71] |
| `MLTT/Algorithmic/UTypingTyped.v` | written | The translations between typing over untyped and over typed conversion [72] |
| `MLTT/Checker/UTypingDecision.v` | written | Completeness and decision of typing over untyped conversion, carried from the typed ones [73] |

Notes, continuing the Follows cell of the row marked with their number:

1. `MLTT/AutoSubst/Ast.v`: (generated by Autosubst 2), terms to the identity law; Σ and identity constructors removed
2. `MLTT/AutoSubst/Extra.v`: the Σ substitution lemma removed; the parts that mention no terms are in `LibLogRel/AutoSubst/SubstNotations.v`, and the substitution equations that mention no term constructor but the variables in `LibLogRel/Syntax/SubstLemmas.v`, since 2026-10-19
3. `MLTT/Notations.v`: the judgment notations; logical relation and validity notations left out; the classes and their notations are in `LibLogRel/JudgmentNotations.v` since 2026-10-19, named here for the terms by abbreviations, as is `class`
4. `MLTT/Syntax/Weakening.v`: the renaming laws of the terms, `wk1` named for them, `fold_wk_ren` to `wk_up_ren`; the weakenings are in `LibLogRel/Syntax/WellWeakening.v` since 2026-10-19; `wk_up_ren`, which nothing used, deleted on 2026-11-04
5. `MLTT/Syntax/WeakeningLemmas.v`: (context access and the rest in `LibLogRel/Syntax/WellWeakeningLemmas.v`, and the equations on weakenings and substitution in `LibLogRel/Syntax/WeakeningSubstLemmas.v`, since 2026-10-19), without those for Σ and identity types
6. `MLTT/GenericTyping.v`: the generic definitions; `isWfPair` removed; since 2026-10-19 the bundled judgments, the reductions to weak-head normal form, reduction at a class, well-typed substitutions, context conversion and typing and conversion at a class are in `LibLogRel/GenericJudgments.v`; since 2026-10-19 the well-typed functions in weak-head normal form are in `LibLogRel/WellTypedForms.v`, and this file gives the term formers they take as instances of `LibLogRel/TermFormers.v`; since 2026-10-20 a hint gives the universe as `HasU`, as D2's does
7. `MLTT/GenericTypingProperties.v`: since 2026-10-19 `WfContextProperties` is in `LibLogRel/GenericProperties.v`, and the fields of `WfTypeProperties`, `TypingProperties`, `ConvTypeProperties` and `ConvTermProperties` that mention no term constructor but the universe are the classes `WfTypeBaseProperties` and `TypingBaseProperties` in `LibLogRel/TypingBaseProperties.v`, `ConvTypeBaseProperties` in `LibLogRel/ConvTypeBaseProperties.v` and `ConvTermBaseProperties` in `LibLogRel/ConvTermBaseProperties.v`, named here for the terms
8. `MLTT/GenericTypingBundle.v`: since 2026-10-19 `RedTypeProperties` is in `LibLogRel/RedTypeProperties.v`, and the fields of `ConvNeuProperties` and `RedTermProperties` that mention no term constructor are the classes `ConvNeuBaseProperties` and `RedTermBaseProperties` in `LibLogRel/ConvNeuBaseProperties.v` and `LibLogRel/RedTermBaseProperties.v`, all named here for the terms. Since 2026-10-22 its field `redty_term` is the class `RedTypeTermProperties` of the same file, a field of the bundle.
9. `MLTT/GenericTypingRenToWk.v`: since 2026-10-19 the tactics are in `LibLogRel/RenToWk.v`, applied here to the terms' `ren_term` and `upRen_term_term`
10. `MLTT/GenericConsequences.v`: since 2026-10-19 `well_typed_well_formed` and `well_formed_well_typed` are in `LibLogRel/GenericJudgments.v`; the meta-conversion lemmas are in `LibLogRel/GenericProperties.v`; the lemmas on well-formed reduction that need only `RedTypeProperties` or `RedTermBaseProperties` are in `LibLogRel/RedTypeProperties.v` and `LibLogRel/RedTermBaseProperties.v`; since 2026-10-20 `redtywf_wk`, `redtywf_term`, `redtmwf_wk`, `redtmwf_conv`, `convty_wfexp` and `convtm_wfexp` are abbreviations of `LibLogRel/SigIdGenericConsequences.v`'s Since 2026-10-22 `redtmwf_wk` and `redtmwf_conv` are those of `LibLogRel/RedTermBaseProperties.v`, no longer named by abbreviations.
11. `MLTT/GenericDerived.v`: the section's local hints restated; since 2026-10-20 `wft_wk1` is an abbreviation of `LibLogRel/SigIdGenericDerived.v`'s
12. `MLTT/GenericDeterminism.v`: `isWfPair_isPair` removed; since 2026-10-19 the lemmas `redtm_whnf` to `whredtm_whnf` but `redtmwf_det` are in `LibLogRel/GenericDeterminism.v`, and the instance `WhRedLaws_term` is written here
13. `MLTT/TypingProperties/DeclarativeProperties.v`: stability under weakening, without the Σ and identity cases
14. `MLTT/LogicalRelation/Definition/Prelude.v`: without the hint database `logrel`, `LRPack`, `LRPackAdequate`, `LRAdequate`, `WhRedTyRel`, `WhRedTm` and `WhRedTmRel`, which are in `LibLogRel/LogRelPrelude.v` since 2026-10-19; the classes are named here by abbreviations
15. `MLTT/LogicalRelation/Definition/Universe.v`: since 2026-10-19 the levels, the records `URedTy`, `URedTm` and `URedTmEq`, and `URedTy.wfCtx` are in `LibLogRel/LogRelUniverse.v`, and the records are named here by abbreviations
16. `MLTT/LogicalRelation/Definition/Ne.v`: since 2026-10-19 the records `neRedTy`, `neRedTmEq` and `NeNf.RedTmEq` and the lemma `NeNf.conv_` are in `LibLogRel/LogRelNe.v`, and `neRedTy` is named here by an abbreviation
17. `MLTT/LogicalRelation/Definition/Poly.v`: since 2026-10-19 its packs are in `LibLogRel/LogRelPoly.v`, which this file re-exports
18. `MLTT/LogicalRelation/Definition/Pi.v`: since 2026-10-19 its definitions are in `LibLogRel/LogRelPi.v`, which this file re-exports, and they are named here by abbreviations
19. `MLTT/LogicalRelation/Definition/Nat.v`: since 2026-10-19 its record `NatRedTy`, the inductive `NatRedTmEq` and `NatPropEq` and their schemes are in `LibLogRel/LogRelNat.v`, which this file re-exports, and they are named here by abbreviations
20. `MLTT/LogicalRelation/Definition/Empty.v`: since 2026-10-19 its records are in `LibLogRel/LogRelEmpty.v`, which this file re-exports, and they are named here by abbreviations
21. `MLTT/LogicalRelation/Induction.v`: embedding and induction principles, without the Σ and identity cases
22. `MLTT/LogicalRelation/TransitivityLemmas.v`: its section `TransitivityLemmas`, without the Σ and identity cases
23. `MLTT/LogicalRelation/Reduction.v`: without the Σ and identity cases; `red_redtywf_trans` and `red_redtmwf_trans` are `LibLogRel`'s, since 2026-10-22 those of `LibLogRel/RedTypeProperties.v` and `LibLogRel/RedTermBaseProperties.v`
24. `MLTT/LogicalRelation/Introductions/Application.v`: its Smpl hook replaced by a redefinition of the refolding step
25. `MLTT/Validity/ValidityTacticsMore.v`: since 2026-10-20 its module `HoistLetIn` is `LibLogRel/HoistLetIn.v`
26. `MLTT/Fundamental/Cases.v`: `FundTmEqAppCong` builds its record before the term case, since `opector` leaves the goals in another order here
27. `MLTT/Fundamental/CasesConv.v`: the congruences of the eliminators prove the type of the conversion by `substS`
28. `MLTT/TypingProperties/NormalisationDefinition.v`: the record `normalising`; deep normalisation is in `DeepNormDefinition.v`; the record `normalising` is in `LibLogRel/NormalisationDefinition.v` since 2026-10-19 and named here by an abbreviation
29. `MLTT/TypingProperties/DeepNormDefinition.v`: the example `dnorm_succ_zero` written here
30. `MLTT/TypingProperties/PropertiesDefinition.v`: the classes `TypingSubst`, `TypeReductionComplete`, `TypeConstructorsInj`, `ConvNeutralConv`, `NeutralInj`, `Normalisation`, `DeepNormalisation`, `ConvImplies` and `TypingImplies`, without the Σ and identity cases; `TypeReductionComplete`, `ConvNeutralConv`, `Normalisation`, `DeepNormalisation`, `ConvImplies` and `TypingImplies` are in `LibLogRel/PropertiesDefinition.v` since 2026-10-19 and named here by abbreviations
31. `MLTT/TypingProperties/Substitution.v`: its section `Subst` and the instance `TypingSubstLogRel`, exported instead of local
32. `MLTT/TypingProperties/WeakDeclarativeInstance.v`: its part after the module `WeakDeclarativeTypingProperties` merged here on 2026-11-16 from `TypingProperties/SubstConsequences.v`, deleted then: with `typing_subst1` deleted, its callers applying `LibLogRel/SubstSingle.v`'s through `SubstSingle.eapply_typing_subst1`, that file held only the instances of `LibLogRel/SubstProperties.v`'s classes and the section `ElimSuccHyp`, identical to D2's and D2-W's apart from its imports. That file's history: its section `MoreSubst`, without `scons2_well_subst` and `typing_subst2`; `subst_wk`, `well_subst_up`, `id_subst` and `subst_refl` instances of `LibLogRel/SubstBasics.v`'s since 2026-11-16, `subst_wk`, which nothing read, deleted on 2026-11-16; `ctx_refl` and `_stability1` instances of `LibLogRel/SubstStability.v`'s since 2026-11-16, `conv_well_subst1` and `_conv_well_subst`, which nothing read, deleted on 2026-11-16; `well_subst_up`, `id_subst`, `subst_refl` and `typing_substmap1` deleted on 2026-11-16, their callers using the library's; the instances of `LibLogRel/SubstProperties.v`'s classes written here on 2026-11-16; `_stability1`'s premise `[Γ |- A']`, which its proof discarded, dropped on 2026-11-16, as in D3, D5 and the library; `typing_subst1` and `typing_substmap1` instances of `LibLogRel/SubstSingle.v`'s since 2026-11-16; `ctx_refl` and `_stability1` deleted on 2026-11-16, their callers using the library's; the section `ElimSuccHyp` moved here on 2026-11-16 from `TypingProperties/Stability.v`, deleted then: with its wrappers of `LibLogRel/SubstStability.v` gone, it held only that section; `typing_subst1` deleted on 2026-11-16, its callers using the library's, so that the file keeps only `ElimSuccHyp` of LogRel-Coq's
33. `MLTT/TypingProperties/TypeConstructors.v`: its section `TypeConstructors` and two instances, exported instead of local, without the Σ and identity cases
34. `MLTT/TypingProperties/TypeInjectivity.v`: its first section `TypeConstructors`, without the Σ and identity cases
35. `MLTT/TypingProperties/SubjectReduction.v`: the two closed corollaries are written here
36. `MLTT/TypingProperties/NormalisationInstance.v`: its section `Normalisation` up to the instance for the tag `nf`, without the cases of pairs, projections and J; the tag and its instances made global, in a module
37. `MLTT/TypingProperties/Normalisation.v`: and the instance `NormalisationLogRel`, exported instead of local
38. `MLTT/TypingProperties/WhClassification.v`: its section `WhClassification`, without the Σ and identity cases
39. `MLTT/TypingProperties/Consistency.v`: its section `Consistency`, without the cases of projections and J, and with `subject_reduction_raw` for `boundary` in `wty_norm`; the two closed corollaries are written here
40. `MLTT/TypingProperties/Canonicity.v`: the proof is an induction on reducibility at `tNat`, since deep normalisation is not adapted
41. `MLTT/TypingProperties/NeutralConv.v`: its section `NeuConvProperties` up to `conv_neu_neu_inj`, without the cases of projections and J
42. `MLTT/TypingProperties/DeclarativeInstance.v`: the conversion fields that do not mention neutral conversion proved as in `WeakDeclarativeInstance.v`
43. `MLTT/AlgorithmicJudgments.v`: its section `Definitions`, without the Σ and identity rules; untyped conversion is in `UntypedConversion.v`
44. `MLTT/AlgorithmicInstances.v`: its Smpl hooks replaced by one redefinition of the refolding step
45. `MLTT/UntypedConversion.v`: its section on untyped conversion and the scheme `UAlgoConvInduction`, without the Σ and identity rules, and `algo_uconv_wh` from `theories/Algorithmic/UntypedConvSoundness.v`; the examples written here
46. `MLTT/Algorithmic/BundledInstances.v`: `BundledTypingData` also redefines the refolding step with every fold, in place of the Smpl hooks
47. `MLTT/Algorithmic/Soundness.v`: with the instances of the logical relation, and examples of the bundled judgments
48. `MLTT/Algorithmic/ConvWeakening.v`: its section `ConvWk`, without the Σ and identity cases
49. `MLTT/Algorithmic/ConvProperties.v`: `AlgoConvDet` and `TermTypeConv` and the two expansion lemmas, without the Σ and identity cases; the sections `AlgoConvNorm` and `CompleteNormalisation` left out, since deep normalisation is not adapted
50. `MLTT/Algorithmic/ConvTransitivity.v`: the hypotheses that inversion names are named in its patterns, and a local tactic replaces the repeated proof that a type convertible to `U` or `tNat` is it
51. `MLTT/Algorithmic/ConvInstances.v`: its module `AlgorithmicConvProperties` up to `ConvTermAlgProperties`, without the Σ and identity cases; the module is named `AlgorithmicConvTmProperties` here
52. `MLTT/Algorithmic/ConvNeuInstance.v`: the module exports `AlgorithmicConvTmProperties`
53. `MLTT/Algorithmic/IntermediateConv.v`: without the Σ and identity cases; the module is named `IntermediateConvProperties` here
54. `MLTT/Algorithmic/IntermediateInstance.v`: the module exports `IntermediateConvProperties`
55. `MLTT/Algorithmic/ConvCompleteness.v`: its section `Completeness`; the closed corollaries `bni_conv_complete`, `algo_conv_ty_complete_closed` and `algo_conv_tm_complete_closed` written here
56. `MLTT/Algorithmic/TypingWeakening.v`: its sections `TypingWk` and `AlgoTypingDet`, without the Σ and identity cases
57. `MLTT/Algorithmic/AlgorithmicTyping.v`: without the Σ and identity cases; the module is named `AlgorithmicTypingTyProperties` here
58. `MLTT/Algorithmic/AlgorithmicInstance.v`: the module exports `AlgorithmicTypingTyProperties`
59. `MLTT/Algorithmic/TypingCompleteness.v`: following LogRel-Coq `theories/Decidability.v` at `9ca549d`, which takes the same instances; `type_uniqueness` adapted from the end of `theories/Algorithmic/AlgorithmicTypingProperties.v`
60. `MLTT/Algorithmic/DeepNormalisation.v`: its sections `AlgoConvNorm` and `CompleteNormalisation`; the closed corollaries `dnorm_tm_closed` and `dnorm_ty_closed` written here
61. `MLTT/Checker/DecisionBasics.v`: the uniqueness of neutral types restates the use of `dnf_det` and `algo_conv_dnorm` in LogRel-Coq `theories/Checkers/Termination.v` at `9ca549d`, section `ConversionTerminates`
62. `MLTT/Checker/ConvDecision.v`: its conversion functions, and `theories/Checkers/Termination.v`, its section `ConversionTerminates`; the decision is defined by the induction on deep normalisation that the termination proof uses, without the partial-function monad
63. `MLTT/Checker/ConvDecisionClosed.v`: combining the decision with soundness and completeness as LogRel-Coq `theories/Decidability.v` at `9ca549d` does for type checking
64. `MLTT/Checker/TypingDecision.v`: its typing functions, and `theories/Checkers/Termination.v`, its section `TypingTerminates`; the decision is defined by recursion on the term, without the partial-function monad; `term_eq_dec` and `in_ctx_dec` written here
65. `MLTT/Checker/Decidability.v`: its function `check`, here `typing_dec`; the other decisions written here
66. `MLTT/Algorithmic/UConvInvariants.v`: its section `PremisePreserve`, without the lemmas used only for termination and the Σ and identity cases
67. `MLTT/Algorithmic/UConvCompleteness.v`: its section `TypedToUntyped`, without the Σ and identity cases; the closed corollaries written here
68. `MLTT/Algorithmic/UConvInvariantsRed.v`: its lemmas `LamCongUAlg_prem0_red`, `LamNeUAlg_prem0_red` and `NeLamUAlg_prem0_red`, and `theories/Algorithmic/UntypedTypedConv.v`, its section `NeutralConversion`
69. `MLTT/Algorithmic/UConvTyped.v`: its section `UntypedToTyped`, without the Σ and identity cases
70. `MLTT/Algorithmic/UConvClosed.v`: following LogRel-Coq `theories/Algorithmic/UntypedTypedConv.v` at `9ca549d`, which states them under the instances discharged here
71. `MLTT/Algorithmic/UTyping.v`: its examples and soundness, following LogRel-Coq `theories/AlgorithmicJudgments.v` at `9ca549d`, whose typing is parametric in its conversion
72. `MLTT/Algorithmic/UTypingTyped.v`: following the invariant induction of LogRel-Coq `theories/Algorithmic/Bundled.v` at `9ca549d`
73. `MLTT/Checker/UTypingDecision.v`: LogRel-Coq's separate untyped checker is not adapted
