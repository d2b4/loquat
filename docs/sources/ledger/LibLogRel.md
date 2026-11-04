# Source ledger: LibLogRel

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## LibLogRel

The library of LogRel-Coq's files that do not mention terms, or that
are generic over them, shared by D1 to D5 and D2-W. The first eight
files below were written as part of D1 (section MLTT, whose common
changes apply to them) and moved here unchanged on 2026-10-19; the next
two were moved out of the five copies of `Syntax/Weakening.v` and
`Syntax/Sections.v` the same day, and `ContextAccess.v` out of the five
copies of `Syntax/Context.v`, made generic over the terms; the later
files were moved out of the five copies in the same way.
Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024),
<https://github.com/CoqHott/logrel-coq>, MIT, at commit
`9ca549d553bd41a6c00efb0655d23fa9a8dabd48` (2025-05-13); notice in
`licenses/LogRel-Coq.txt`. The Autosubst support files (`core.v`,
`unscoped.v`) come from Autosubst-OCaml, also MIT.

| File | Kind | Follows |
| --- | --- | --- |
| `LibLogRel/Utils.v` | adapted | LogRel-Coq `theories/Utils.v` at `9ca549d` [1] |
| `LibLogRel/Tactics.v` | adapted | LogRel-Coq `theories/Utils.v` at `9ca549d` [2] |
| `LibLogRel/PERTacticsUF.v` | adapted | LogRel-Coq `theories/PERTactics.v` at `9ca549d`, up to its module `PER`; Ltac2 ships with `rocq-core` |
| `LibLogRel/PERTactics.v` | adapted | The same file, its module `PER` |
| `LibLogRel/HoistLetIn.v` | adapted | LogRel-Coq `theories/Validity/ValidityTactics.v` at `9ca549d` [3] |
| `LibLogRel/PackedPER.v` | adapted | LogRel-Coq `theories/Utils.v` at `9ca549d` [4] |
| `LibLogRel/AutoSubst/core.v` | adapted | LogRel-Coq `theories/AutoSubst/core.v` at `9ca549d` [5] |
| `LibLogRel/AutoSubst/unscoped.v` | adapted | LogRel-Coq `theories/AutoSubst/unscoped.v` at `9ca549d`, the Autosubst 2 support library |
| `LibLogRel/AutoSubst/SubstNotations.v` | adapted | LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d` [6] |
| `LibLogRel/Syntax/BasicAst.v` | ported | LogRel-Coq `theories/Syntax/BasicAst.v` at `9ca549d` |
| `LibLogRel/Syntax/RawWeakening.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d` [7] |
| `LibLogRel/Syntax/RenamingSections.v` | adapted | LogRel-Coq `theories/Syntax/Sections.v` at `9ca549d` [8] |
| `LibLogRel/Syntax/ContextAccess.v` | adapted | LogRel-Coq `theories/Syntax/Context.v` at `9ca549d` [9] |
| `LibLogRel/Syntax/RenamingLaws.v` | written | Written here: a class of three renaming laws [10] |
| `LibLogRel/Syntax/WellWeakening.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` [11] |
| `LibLogRel/Syntax/WellWeakeningLemmas.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d` [12] |
| `LibLogRel/Syntax/SubstitutionLaws.v` | written | Written here: a class of five substitution laws [13] |
| `LibLogRel/Syntax/SubstLemmas.v` | adapted | LogRel-Coq `theories/AutoSubst/Extra.v` at `9ca549d` [14] |
| `LibLogRel/Syntax/WeakeningSubstLemmas.v` | adapted | LogRel-Coq `theories/Syntax/Weakening.v` at `9ca549d` [15] |
| `LibLogRel/JudgmentNotations.v` | adapted | LogRel-Coq `theories/Notations.v` at `9ca549d` [16] |
| `LibLogRel/NotationsLogRel.v` | adapted | LogRel-Coq `theories/Notations.v` at `9ca549d` [17] |
| `LibLogRel/RenToWk.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [18] |
| `LibLogRel/GenericJudgments.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [19] |
| `LibLogRel/LogRelPrelude.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Prelude.v` at `9ca549d` [20] |
| `LibLogRel/LogRelNe.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Ne.v` at `9ca549d` [21] |
| `LibLogRel/LogRelPoly.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Poly.v` at `9ca549d` [22] |
| `LibLogRel/LogRelUniverse.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Universe.v` at `9ca549d` [23] |
| `LibLogRel/LogRelWhRedTy.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Universe.v` [24] |
| `LibLogRel/LogRelWhRedTm.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Universe.v` [25] |
| `LibLogRel/LogRelWhRedTyHelper.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Helper.v` at `9ca549d` [26] |
| `LibLogRel/LogRelWhRedTmHelper.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Pi.v` [27] |
| `LibLogRel/LogRelEscape.v` | adapted | LogRel-Coq `theories/LogicalRelation/Escape.v` [28] |
| `LibLogRel/LogRelIrrelevanceSigId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d` [29] |
| `LibLogRel/LogRelInversion.v` | adapted | LogRel-Coq `theories/LogicalRelation/Induction.v` at `9ca549d` [30] |
| `LibLogRel/LogRelFold.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Def.v` at `9ca549d` [31] |
| `LibLogRel/LogRelIrrelevance.v` | adapted | LogRel-Coq `theories/LogicalRelation/Irrelevance.v` at `9ca549d` [32] |
| `LibLogRel/LogRelSymmetryLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d` [33] |
| `LibLogRel/LogRelSymmetrySigId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d` [34] |
| `LibLogRel/LogRelSymmetry.v` | adapted | LogRel-Coq `theories/LogicalRelation/Symmetry.v` at `9ca549d` [35] |
| `LibLogRel/TermFormerLaws.v` | written | Written here on 2026-10-19 [36] |
| `LibLogRel/LogRelTransitivityLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d` [37] |
| `LibLogRel/LogRelTransitivityLemmasSigId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d` [38] |
| `LibLogRel/LogRelTransitivity.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d` [39] |
| `LibLogRel/LogRelTransitivityConsequences.v` | adapted | LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d` [40] |
| `LibLogRel/LogRelReductionLemmas.v` | adapted | LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d` [41] |
| `LibLogRel/LogRelReduction.v` | adapted | LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d` [42] |
| `LibLogRel/LogRelPi.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Pi.v` at `9ca549d` [43] |
| `LibLogRel/LogRelEmpty.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Empty.v` at `9ca549d` [44] |
| `LibLogRel/LogRelSig.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Sig.v` at `9ca549d` [45] |
| `LibLogRel/LogRelId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Id.v` at `9ca549d` [46] |
| `LibLogRel/TermFormers.v` | written | one class per term former that a definition generic over the terms finds by instance resolution [47] |
| `LibLogRel/LogRelDef.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Def.v` at `9ca549d` [48] |
| `LibLogRel/LogRelHelper.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Helper.v` at `9ca549d` [49] |
| `LibLogRel/LogRelHelperId.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Helper.v` at `9ca549d` [50] |
| `LibLogRel/LogRelInduction.v` | adapted | LogRel-Coq `theories/LogicalRelation/Induction.v` at `9ca549d` [51] |
| `LibLogRel/WellTypedForms.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [52] |
| `LibLogRel/SigIdTypeProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [53] |
| `LibLogRel/SigIdConvTermProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [54] |
| `LibLogRel/SigIdTypingProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [55] |
| `LibLogRel/SigIdConvNeuProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [56] |
| `LibLogRel/SigIdRedTermProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [57] |
| `LibLogRel/SigIdGenericConsequences.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [58] |
| `LibLogRel/SigIdGenericDerived.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [59] |
| `LibLogRel/LogRelNat.v` | adapted | LogRel-Coq `theories/LogicalRelation/Definition/Nat.v` at `9ca549d` [60] |
| `LibLogRel/GenericProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [61] |
| `LibLogRel/GenericDeterminism.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [62] |
| `LibLogRel/NormalisationDefinition.v` | adapted | LogRel-Coq `theories/TypingProperties/NormalisationDefinition.v` at `9ca549d` [63] |
| `LibLogRel/PropertiesDefinition.v` | adapted | LogRel-Coq `theories/TypingProperties/PropertiesDefinition.v` at `9ca549d` [64] |
| `LibLogRel/RedTypeProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [65] |
| `LibLogRel/ConvNeuBaseProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [66] |
| `LibLogRel/TypingBaseProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [67] |
| `LibLogRel/ConvTypeBaseProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [68] |
| `LibLogRel/ConvTermBaseProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [69] |
| `LibLogRel/RedTermBaseProperties.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [70] |
| `LibLogRel/Syntax/Lifts.v` | written | Iterated lifts of codes and their renaming and substitution laws, for the universe case of the logical relation [71] |
| `LibLogRel/Syntax/FormerLaws.v` | written | Renaming and substitution through Σ, identity types and the universes, as a class [72] |
| `LibLogRel/UnivalenceAxioms.v` | written | HoTT book sections 3.5 and 4.4 and Theorem 5.8.4, as D4's `Axioms.v` cites them [73] |
| `LibLogRel/UnivalenceAxiomsWeakening.v` | written | Where the axioms sit in `axioms n`, and that they are variables of their types in every well-formed context with them [74] |
| `LibLogRel/UnivalenceAxiomsTyping.v` | written | HoTT book sections 3.5 and 4.4, as D4's `AxiomsTyping.v` cites them: the axioms well formed at every instance of the generic typing interface [75] |
| `LibLogRel/Syntax/PiLaws.v` | written | Renaming and substitution through variables, Π, abstraction and application, as a class [76] |
| `LibLogRel/SigIdGenericComp.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [77] |
| `LibLogRel/SigIdGenericEta.v` | adapted | LogRel-Coq `theories/GenericTyping.v` at `9ca549d` [77] |

Notes, continuing the Follows cell of the row marked with their number:

1. `LibLogRel/Utils.v`: notations, pairs and sums in `Type`, reflexive transitive closure; packed PERs in `PackedPER.v`
2. `LibLogRel/Tactics.v`: its tactics; `refold` extended by redefinition instead of the Smpl plugin, `fixme` axiom removed
3. `LibLogRel/HoistLetIn.v`: its module `HoistLetIn`, as the file's top level; moved from the three copies of `Validity/ValidityTacticsMore.v` in D1, D2 and D2-W on 2026-10-20, without its commented-out debugging lines
4. `LibLogRel/PackedPER.v`: pairs with primitive projections and indexed partial equivalence relations, with their packed forms
5. `LibLogRel/AutoSubst/core.v`: the Autosubst 2 support library (Stark, Schäfer and Kaiser, CPP 2019)
6. `LibLogRel/AutoSubst/SubstNotations.v`: its notations, instance and `Arguments` lines that mention no terms; moved from the five copies of `AutoSubst/Extra.v` on 2026-10-19
7. `LibLogRel/Syntax/RawWeakening.v`: raw weakenings, their renamings and composition, without `_wk_id`; moved from the five copies of `Syntax/Weakening.v` on 2026-10-19, `wk_compose_compose` reproved without the systems' `asimpl`
8. `LibLogRel/Syntax/RenamingSections.v`: up to `section_wk`, and its instance `Ren1_sec`; moved unchanged from the five copies of `Syntax/Sections.v` on 2026-10-19
9. `LibLogRel/Syntax/ContextAccess.v`: from `in_ctx` on; moved from the five copies of `Syntax/Context.v` on 2026-10-19, generic over the terms and their renaming, `in_ctx_inj`'s last step by `eauto`
10. `LibLogRel/Syntax/RenamingLaws.v`: after the lemmas Autosubst 2 generates (`extRen_term`, `rinstId'_term`, `renRen_term`)
11. `LibLogRel/Syntax/WellWeakening.v`: `_wk_id` to `wk1_ren`, and `theories/Syntax/Sections.v`, from `section_wk` on, at `9ca549d`; moved from the five copies of `Syntax/Weakening.v` and `Syntax/Sections.v` on 2026-10-19, generic over the terms, their renaming and `RenamingLaws`, the proofs that used `asimpl` rewritten with the laws
12. `LibLogRel/Syntax/WellWeakeningLemmas.v`: context access under weakenings and the rewriting equations that mention only contexts, weakenings and renaming; moved from the five copies of `Syntax/WeakeningLemmas.v` on 2026-10-19, generic over the terms, the proofs that used `asimpl` and `bsimpl` rewritten with the renaming laws Since 2026-11-04 it also holds `shift_up_ren` (from `Syntax/FormerLaws.v`), `wk_up_wk1_ren` (from `SigIdGenericEta.v`) and `wk_up_up_ren`, written here, at Autosubst 2's `up_ren`; `Syntax/WeakeningSubstLemmas.v` derives `shift_upRen`, `wk_up_ren_on` and `wk_up_wk1_ren_on` from them.
13. `LibLogRel/Syntax/SubstitutionLaws.v`: after the lemmas Autosubst 2 generates (`ext_term`, `varL'_term`, `instId'_term`, `rinstInst'_term`, `substSubst_term`), and a class relating the substitution and liftings Autosubst 2 generates to the generic operations
14. `LibLogRel/Syntax/SubstLemmas.v`: the substitution equations that mention no term constructor but the variables; moved from the five copies of `AutoSubst/Extra.v` on 2026-10-19, generic over the terms, their variables written `ids`, and over the substitution and liftings Autosubst 2 generates for them, the proofs that used `asimpl` rewritten with the substitution laws
15. `LibLogRel/Syntax/WeakeningSubstLemmas.v`: the rewriting equations on weakenings and substitution that mention no term constructor but the variables; moved from the five copies of `Syntax/WeakeningLemmas.v` on 2026-10-19, generic over the terms, their variables written `ids`, and over the substitution and lifting of renamings Autosubst 2 generates for them, the proofs that used `bsimpl` and `asimpl` rewritten with the renaming and substitution laws
16. `LibLogRel/JudgmentNotations.v`: the judgment notations and `class`; moved from the five copies of `Notations.v` on 2026-10-19, each class, and `class`, taking the type of terms as a parameter
17. `LibLogRel/NotationsLogRel.v`: the logical relation and validity notations; moved from `MLTT/NotationsLogRel.v` on 2026-10-19, and those for identity types from `MLTTSigmaId/NotationsLogRel.v` and `MLTTSigmaId_WeakJ/NotationsLogRel.v`, deleted, the same day
18. `LibLogRel/RenToWk.v`: the tactics `renToWk0` and `renToWk`; moved from the five copies of `GenericTypingRenToWk.v` on 2026-10-19, taking the renaming function and the lifting of renamings as arguments
19. `LibLogRel/GenericJudgments.v`: the judgments bundled with their side conditions (`TypeConvWf` to `TermRedWf`), `WellSubst`, `ConvSubst`, `ConvCtx`, `well_subst_ext`, `well_typed`, and `WellClass` to `ConvClass`, with `well_typed_well_formed` and `well_formed_well_typed`; moved from the five copies of `GenericTyping.v` and `GenericConsequences.v` on 2026-10-19, generic over the terms and their substitution, `well_subst_ext` proved from the substitution laws; `TypeRedWhnf`, `TermRedWhnf` and `RedClosureClass`, moved from the five copies of `GenericTyping.v` the same day, generic also over the normal-form predicates and the untyped reduction
20. `LibLogRel/LogRelPrelude.v`: the hint database `logrel`, `LRPack`, `LRPackAdequate`, `LRAdequate`, `WhRedTyRel`, `WhRedTm` and `WhRedTmRel`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms (the classes also over the normal-form predicates), the type of the reducibility relation written out in place of `RedRel`
21. `LibLogRel/LogRelNe.v`: the records `neRedTy`, `neRedTmEq` and `NeNf.RedTmEq` and the lemma `NeNf.conv_`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, the universe made an implicit argument, `NeNf.conv_` asking only the properties of typing and neutral conversion that mention no term constructor
22. `LibLogRel/LogRelPoly.v`: the records `PolyRedPack`, `PolyRedPackAdequate`, `ParamTy` and `ParamRedTyPack`, the definitions `whred`, `outTy`, `whredL0` and `whredR0`, and the coercion from `ParamRedTyPack` to `PolyRedPack`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, their renaming, substitution and variables, the weak-head normal types made an implicit argument, the type of the reducibility relation written out in place of `RedRel`
23. `LibLogRel/LogRelUniverse.v`: `TypeLevel`, `TypeLevelLt`, `LtSubst`, `elim`, `ltInd`, the records `URedTy`, `URedTm` and `URedTmEq`, and `URedTy.wfCtx`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, the universe and the weak-head normal types made implicit arguments, the type of the reducibility relation written out in place of `RedRel`
24. `LibLogRel/LogRelWhRedTy.v`: `Ne.v`, `Nat.v` and `Empty.v` at `9ca549d`: `whredL` and `whredR` of `URedTy`, `neRedTy`, `NatRedTy` and `EmptyRedTy` and their instances of `WhRedTyRel`; moved from the copies of those files in D2 and D2-W on 2026-10-19, generic over the terms, with the normal-form constructors they use the class `WhTypeLaws`, written here
25. `LibLogRel/LogRelWhRedTm.v`: `Ne.v`, `Empty.v` and `Helper.v` at `9ca549d`: `whred`, `whredL` and `whredR` of `URedTm`, `whredL` and `whredR` of `neRedTmEq`, `NeNf` and `EmptyRedTmEq`, and their instances of `WhRedTm` and `WhRedTmRel`; moved from the copies of those files in D2 and D2-W on 2026-10-19, generic over the terms, with the facts of normal forms they use the classes `WhRedLaws` and `WhTypeLaws`
26. `LibLogRel/LogRelWhRedTyHelper.v`: `whredL` and `whredR` of `PiRedTy`, `SigRedTy` and `IdRedTy` and their instances of `WhRedTyRel`; moved from the copies of `Helper.v` and `HelperSigId.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the normal-form constructors they use the fields `isType_Prod`, `isType_Sig` and `isType_Id` of `WhTypeLaws` in `LogRelWhRedTy.v`, and the proofs written as terms
27. `LibLogRel/LogRelWhRedTmHelper.v`: `Sig.v`, `Id.v`, `Nat.v` and `Helper.v` at `9ca549d`: the access to weak-head normal forms of terms at Π, Σ, identity types and natural numbers (`whred`, `whredL`, `whredR`, `whnfL`, `whnfR` of `PiRedTmEq`, `SigRedTmEq`, `IdRedTmEq` and `NatRedTmEq`) and their instances of `WhRedTm` and `WhRedTmRel`; moved from the copies of those files and `HelperSigId.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the normal-form constructors they use the class `WhTermLaws`, written here
28. `LibLogRel/LogRelEscape.v`: and `whredTyLR`, `whredTmLR` and `whredL_conv` of `theories/LogicalRelation/Induction.v` at `9ca549d`; moved from the copies of `Escape.v` and `Inversion.v` in D2 and D2-W on 2026-10-19, generic over the terms, with `escapeTy` and `escapeTm` proved from the access to weak-head normal forms of the whole relation
29. `LibLogRel/LogRelIrrelevanceSigId.v`: sections `IrrΣ` and `IrrId`; moved from the copies of `IrrelevanceSigId.v` in D2 and D2-W on 2026-10-19, generic over the terms
30. `LibLogRel/LogRelInversion.v`: `invLRTyEqL`, `invLREqL`, `invLREqL_whred` and `invLREqL_whred'`; moved from the copies of `Inversion.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the match on `isType` replaced by the heads `TypeHead` and the class `TypeHeadLaws`, and the tactic `invLRHead`, which rewrites the head by its law where the library cannot compute it; since 2026-10-19 `invLRHead` also rewrites the head of a neutral type found on the right of an equality, for transitivity
31. `LibLogRel/LogRelFold.v`: section `LogRelRecFoldLemmas`; moved from the copies of `Def.v` in D2 and D2-W on 2026-10-19, generic over the terms
32. `LibLogRel/LogRelIrrelevance.v`: but its sections `IrrΣ` and `IrrId`; moved from the copies of `Irrelevance.v` in D2 and D2-W on 2026-10-19, generic over the terms, with `cumImpl`, `cum` and `irr` in a section of their own so that their universe instances are unchanged, and the inversion by `invLRHead`
33. `LibLogRel/LogRelSymmetryLemmas.v`: the record `sym` and section `SymLemmas` up to `symNatRedTmEq`; moved from the copies of `SymmetryLemmas.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the record `sym` in a section of its own so that its universe instance is unchanged, and symmetry of conversion at a term former given by local hints; split from `LogRelSymmetry.v` on 2026-10-20
34. `LibLogRel/LogRelSymmetrySigId.v`: sections `SymΣ` and `SymId`; moved from the copies of `SymmetryLemmas.v` in D2 and D2-W on 2026-10-19, generic over the terms, and split from `LogRelSymmetry.v` on 2026-10-20
35. `LibLogRel/LogRelSymmetry.v`: from `symLR_rec` to the end; moved from the copies of `Symmetry.v` in D2 and D2-W on 2026-10-19, generic over the terms; its cases are in `LogRelSymmetryLemmas.v` and `LogRelSymmetrySigId.v` since 2026-10-20
36. `LibLogRel/TermFormerLaws.v`: the class `TermFormerLaws` of the laws of zero, successor and reflexivity that the proof of transitivity in LogRel-Coq `theories/LogicalRelation/Transitivity.v` at `9ca549d` gets by inversion on concrete terms
37. `LibLogRel/LogRelTransitivityLemmas.v`: section `TransitivityLemmas` without `transΣ` and `transId`; moved from the copies of `TransitivityLemmas.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the record `trans` in a section of its own so that its universe instance is unchanged
38. `LibLogRel/LogRelTransitivityLemmasSigId.v`: sections `transΣ` and `transId`; moved from the copies of `TransitivityLemmasSigId.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the inversions on reflexivity by the laws of `TermFormerLaws.v`
39. `LibLogRel/LogRelTransitivity.v`: from the end of `TransitivityLemmas` to `transLR`; moved from the copies of `Transitivity.v` in D2 and D2-W on 2026-10-19, generic over the terms, with the inversions on zero and successor by the laws of `TermFormerLaws.v` and the heads of inversions rewritten by `invLRHead`
40. `LibLogRel/LogRelTransitivityConsequences.v`: from `perLRTy` to the end; moved from the copies of `TransitivityConsequences.v` in D2 and D2-W on 2026-10-19, generic over the terms, with its instances local
41. `LibLogRel/LogRelReductionLemmas.v`: up to `redwfSubstTmEq`; moved from the copies of `ReductionLemmas.v` in D2 and D2-W on 2026-10-19, generic over the terms; since 2026-10-22 `red_redtywf_trans` and `red_redtmwf_trans` are in `RedTypeProperties.v` and `RedTermBaseProperties.v`
42. `LibLogRel/LogRelReduction.v`: from `redFwd` to the end; moved from the copies of `Reduction.v` in D2 and D2-W on 2026-10-19, generic over the terms
43. `LibLogRel/LogRelPi.v`: `PiRedTyPack`, `PiRedTyAdequate`, `isLRFun`, `PiRedTmEq.appRed` and the records `PiRedTm` and `PiRedTmEq`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, Π, λ and application made implicit arguments, substitution and variables reached by instance resolution, the type of the reducibility relation written out in place of `RedRel`
44. `LibLogRel/LogRelEmpty.v`: the records `EmptyRedTy` and `EmptyRedTmEq`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, the empty type made an implicit argument
45. `LibLogRel/LogRelSig.v`: `SigRedTyPack`, `SigRedTyAdequate`, `isLRPair` and the records `SigRedTm` and `SigRedTmEq`; moved from the copies in D2 and D2-W on 2026-10-19, generic over the terms, Σ, pairs and projections made implicit arguments, substitution and variables reached by instance resolution
46. `LibLogRel/LogRelId.v`: the records `IdRedTyPack` and `IdRedTyAdequate`, `outTy`, the inductive `IdPropEq` and the record `IdRedTmEq`; moved from the copies in D2 and D2-W on 2026-10-19, generic over the terms, the identity type and reflexivity made implicit arguments
47. `LibLogRel/TermFormers.v`: so that the systems can write it with a universe instance; written on 2026-10-19 for the move of `Def.v`; `HasRel`, for variables, added on 2026-10-19 for the move of `ConvTermProperties`; `HasNatElim`, `HasEmptyElim` and `HasIdElim` added on 2026-10-19 for the move of `TypingProperties` `HasEl` and `HasLift`, for decoding and lifts of codes, added on 2026-10-22 for the move of `Syntax/Lifts.v`; `HasSort`, for the universe at each level, added on 2026-11-04 for the move of D4's and D5's `Axioms.v`.
48. `LibLogRel/LogRelDef.v`: the inductive `LR` and its closure by levels; moved from the copies in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`; the folding lemmas are in `LibLogRel/LogRelFold.v` since 2026-10-19
49. `LibLogRel/LogRelHelper.v`: the records `PolyRed` and `ParamRedTy` with their conversions to and from the packs, `PiRedTy`, `SigRedTy`, `LRPi'` and `LRSig'`; moved from the copies in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`, substitution and variables reached by instance resolution
50. `LibLogRel/LogRelHelperId.v`: the record `IdRedTy` with its conversions to and from the packs, `IdRedTmEq`, `IdPropEq` and `LRId'`; moved from the copies of `HelperSigId.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`
51. `LibLogRel/LogRelInduction.v`: `LR_embedding`, the induction principles `LR_rect` to `LR_case_TyUr` and the tactics `indLR` and `caseLR`; moved from the copies of `Induction.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`
52. `LibLogRel/WellTypedForms.v`: the inductives `isWfFun` and `isWfPair`; moved from the copies of `GenericTyping.v` in D1 (`isWfFun` only), D2, D2-W, D3 and D5 on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`
53. `LibLogRel/SigIdTypeProperties.v`: the classes `WfTypeProperties` and `ConvTypeProperties`, whose fields are the formation and conversion rules of Π, Σ and identity types; moved from the copies of `GenericTypingProperties.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`
54. `LibLogRel/SigIdConvTermProperties.v`: the class `ConvTermProperties`, less the fields of `ConvTermBaseProperties`, its fields at the universe split into `ConvTermUnivProperties` on 2026-11-02 so that D3 and D5 take the rest; moved from the copies of `GenericTypingProperties.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers and variables found by instance resolution through `TermFormers.v`, the positive types an implicit argument
55. `LibLogRel/SigIdTypingProperties.v`: the class `TypingProperties`, less the fields of `TypingBaseProperties`, its fields at the universe split into `TypingUnivProperties` on 2026-11-02 so that D3 and D5 take the rest; moved from the copy of `GenericTypingProperties.v` in D2, which D2-W extends by one field, on 2026-10-19, generic over the terms, the term formers and variables found by instance resolution through `TermFormers.v`, `elimSuccHypTy` an implicit argument
56. `LibLogRel/SigIdConvNeuProperties.v`: the class `ConvNeuProperties`, less the fields of `ConvNeuBaseProperties` and the case of J; moved from the copies of `GenericTypingBundle.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers and variables found by instance resolution through `TermFormers.v`, `elimSuccHypTy` an implicit argument
57. `LibLogRel/SigIdRedTermProperties.v`: the class `RedTermProperties`, less the fields of `RedTermBaseProperties` and the reductions of J; moved from the copies of `GenericTypingBundle.v` in D2-W and, but for J's reductions, D2 on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`, `elimSuccHypTy` an implicit argument
58. `LibLogRel/SigIdGenericConsequences.v`: the lemmas `redtywf_wk` to `redtmwf_natElimZero` but `redtmwf_appwk`; moved from the copies of `GenericConsequences.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`, `elimSuccHypTy` an implicit argument, and the proofs by `gen_typing` written with the fields they use Since 2026-10-22 `redtmwf_wk` and `redtmwf_conv` are in `RedTermBaseProperties.v`.
59. `LibLogRel/SigIdGenericDerived.v`: the lemmas `ty_var0`, `wft_simple_arr`, `convty_simple_arr`, `ty_simple_app`, `convneu_simple_app`, `ty_id`, `ty_id'` and `wft_wk1`; moved from the copies of `GenericDerived.v` in D2 and D2-W on 2026-10-19, generic over the terms, the term formers found by instance resolution through `TermFormers.v`, the simple arrow and the identity function written out, and the proofs by `gen_typing`, `renToWk` and `asimpl` written with the lemmas they use; and `ty_var1` and `ty_wk1`, written here after `ty_var0` and `wft_wk1`, moved from D4's and D5's `AxiomsTyping.v` on 2026-11-02
60. `LibLogRel/LogRelNat.v`: the record `NatRedTy`, the mutual inductive `NatRedTmEq` and `NatPropEq`, and their schemes; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, ℕ, zero and successor made implicit arguments; `NatRedEqInduction`, a headline theorem, stays in each system
61. `LibLogRel/GenericProperties.v`: `WfContextProperties` and its hints, generic over the terms; moved from the copies of `GenericTypingProperties.v` and `GenericTypingBundle.v` in D1, D2, D2-W, D3 and D5 on 2026-10-19; the meta-conversion lemmas `typing_meta_conv` to `redtmwf_meta_conv_ty`, moved from the copies of `GenericConsequences.v` the same day
62. `LibLogRel/GenericDeterminism.v`: the lemmas `redtm_whnf` to `whredtm_whnf` but the headline theorem `redtmwf_det`; moved from the copies of `GenericDeterminism.v` in D1, D2 and D2-W on 2026-10-19, and from those of D3 and D5 on 2026-10-22 (when the section's unused hypothesis `RedTypeTermProperties` was dropped), generic over the terms, the weak-head normal forms and the untyped reduction; the class `WhRedLaws` of the facts of untyped reduction they use is written here
63. `LibLogRel/NormalisationDefinition.v`: the record `normalising`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, the reduction and the weak-head normal forms made implicit arguments
64. `LibLogRel/PropertiesDefinition.v`: the classes `TypeReductionComplete`, `ConvNeutralConv`, `Normalisation`, `DeepNormalisation`, `ConvImplies` and `TypingImplies`; moved from the copies in D1, D2 and D2-W on 2026-10-19, generic over the terms, the normal-form predicates, the reduction and deep normalisation made implicit arguments
65. `LibLogRel/RedTypeProperties.v`: the class `RedTypeProperties` and the lemmas `tyr_wf_l`, `redty_red`, `redtywf_red`, `redtywf_refl` and `redtywf_trans`; moved from the copies of `GenericTypingBundle.v` and `GenericConsequences.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms, the universe and the untyped reduction made implicit arguments. On 2026-10-22 the field `redty_term`, which names the one universe, became the class `RedTypeTermProperties`, so that D3 and D5 take the class `RedTypeProperties` and keep only their reductions of decoding, as `RedTypeElProperties`. Also on 2026-10-22, `red_redtywf_trans`, from LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d`, moved here from `LogRelReductionLemmas.v` and from D3's and D5's `LogicalRelation/Reduction.v`.
66. `LibLogRel/ConvNeuBaseProperties.v`: the fields of `ConvNeuProperties` that mention no term constructor, made the class `ConvNeuBaseProperties`; moved from the copies of `GenericTypingBundle.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms, the neutral-term predicate made an implicit argument
67. `LibLogRel/TypingBaseProperties.v`: the fields of `WfTypeProperties` and `TypingProperties` that mention no term constructor but the universe, made the classes `WfTypeBaseProperties` and `TypingBaseProperties`, `wft_U` and `wft_term` the class `WfTypeUnivProperties` on 2026-11-02; moved from the copies of `GenericTypingProperties.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms, the universe made an implicit argument
68. `LibLogRel/ConvTypeBaseProperties.v`: the fields of `ConvTypeProperties` that mention no term constructor but the universe, made the class `ConvTypeBaseProperties`, `convty_term` and `convty_uni` the class `ConvTypeUnivProperties` on 2026-11-02; moved from the copies of `GenericTypingProperties.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms, the universe made an implicit argument
69. `LibLogRel/ConvTermBaseProperties.v`: the fields of `ConvTermProperties` that mention no term constructor, made the class `ConvTermBaseProperties`; moved from the copies of `GenericTypingProperties.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms
70. `LibLogRel/RedTermBaseProperties.v`: the fields of `RedTermProperties` that mention no term constructor, made the class `RedTermBaseProperties`, and the lemmas `tmr_wf_l`, `redtm_red`, `redtmwf_red`, `redtmwf_refl` and `redtmwf_trans`; moved from the copies of `GenericTypingBundle.v` and `GenericConsequences.v` in D1, D2 and D2-W on 2026-10-19, generic over the terms, the untyped reduction made an implicit argument. On 2026-10-22 `red_redtmwf_trans`, from LogRel-Coq `theories/LogicalRelation/Reduction.v` at `9ca549d`, moved here from `LogRelReductionLemmas.v` and from D3's and D5's `LogicalRelation/Reduction.v`. On 2026-10-22 also `redtmwf_wk` and `redtmwf_conv`, from LogRel-Coq `theories/GenericTyping.v`, moved here from `SigIdGenericConsequences.v` and the copies in D3 and D5, under the class `TypingBaseProperties` added after the class.
71. `LibLogRel/Syntax/Lifts.v`: written for D3 on 2026-10-20; moved from the copies of `Syntax/Lifts.v` in D3 and D5 on 2026-10-22, generic over the terms, the lift and the decoding, with the class `LiftLaws` of their laws under renaming and substitution and `WhneLiftLaw`, which each system's `Syntax/NormalForms.v` instantiates; `lifts_cLift` renamed `lifts_Lift`.
72. `LibLogRel/Syntax/FormerLaws.v`: written on 2026-11-04 for the move of D4's and D5's `Axioms.v`; the class `FormerLaws` holds the equations by which Autosubst 2's generated renaming and substitution compute through these formers, which each system instantiates by computation. Since 2026-11-04 its laws through variables, Π and application are `Syntax/PiLaws.v`'s. Since 2026-11-04 its `shift_up_ren` is in `Syntax/WellWeakeningLemmas.v`.
73. `LibLogRel/UnivalenceAxioms.v`: moved from the copies of `Axioms.v` in D4 and D5 on 2026-11-04, generic over the terms, the term formers found by instance resolution; `D4Context` and `D5Context` became `AxiomsContext`, and the proofs by `asimpl` are written with the laws of `Syntax/FormerLaws.v` and `Syntax/Lifts.v`.
74. `LibLogRel/UnivalenceAxiomsWeakening.v`: moved from D4's `Weakening.v` and D5's `AxiomsWeakening.v` on 2026-11-04, generic over the terms and the instance of the generic typing interface, the term formers found by instance resolution; `ty_ua_axiom` and `ty_resize_axiom` take only the typing of variables.
75. `LibLogRel/UnivalenceAxiomsTyping.v`: moved from the copies of `AxiomsTyping.v` in D4 and D5 on 2026-11-04, generic over the terms and the instance of the generic typing interface of the systems with Σ and identity types; the formation of the universe at each level and the decoding of its codes, fields of D3's and D5's `WfTypeLevelProperties`, are section hypotheses (decisions.md, 2026-11-04).
76. `LibLogRel/Syntax/PiLaws.v`: split from `Syntax/FormerLaws.v` on 2026-11-04, its laws through variables, Π and application with those through abstraction added, so that D2 and D2-W, which have no universe levels, instantiate it; each of D2, D2-W, D3 and D5 gives the instance in its `AutoSubst/Extra.v`, by computation. Since 2026-11-04 it also holds `Rel_ids`, `up_shift_var` and `prod_wk`, moved from `SigIdGenericEta.v`.
77. `LibLogRel/SigIdGenericComp.v` and `LibLogRel/SigIdGenericEta.v`: the lemmas `redtm_id_beta`, `convtm_id`, `ty_comp`, `redtm_comp_beta`, `convtm_comp_app` and `convtm_comp` in the first, `typing_eta`, `lambda_cong`, `ty_app_ren` and `convneu_app_ren` in the second; moved on 2026-11-04 from the copies of `GenericDerived.v` and `GenericDerivedComp.v` in D2, D2-W, D3 and D5, which were deleted, generic over the terms, the identity function, composition, simple arrow and η-expansion written out, and the proofs by `asimpl`, `bsimpl`, `renToWk` and `gen_typing` written with the laws of `Syntax/PiLaws.v` and the lemmas they use. `redtmwf_appwk` was moved into the second on 2026-11-04 from the copies of `GenericConsequences.v` in the same systems, D2's and D2-W's then deleted.
