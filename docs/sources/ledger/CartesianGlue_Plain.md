# Source ledger: CartesianGlue_Plain

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianGlue_Plain

C2-Plain, the variant that runs the experiments "Lifting plainness from
C2's Dec" and "Soundness of (a′) on C2-Plain" of map section 7: C2's
fragment of booleans with a dependent `if`, Glue types, `glue`,
`unglue`, `abort` and systems, without Π, Σ, path types or Kan
composition, its equivalences pairs of open
functions, over C2's syntax and its laws. Written here, following C2,
whose rules follow Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
and Licata, "Syntax and models of Cartesian cubical type theory" (MSCS
31, 2021, published version). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianGlue_Plain/Typing.v` | written | The rules of C2's `Typing.v` for the fragment; Angiuli et al., MSCS 2021, §2.4, §2.11 (p. 447), §2.13 (p. 451) |
| `CartesianGlue_Plain/Stability.v` | written | C2's `CofStability.v`, `DimStability.v` and `Renaming.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439), §2.6 (p. 441) |
| `CartesianGlue_Plain/Substitution.v` | written | C2's `Substitution.v`, for the fragment; Angiuli et al., MSCS 2021, §2.6 (p. 441) |
| `CartesianGlue_Plain/Functionality.v` | written | C2's `Functionality.v`, for the fragment; Angiuli et al., MSCS 2021, §2.5, the functionality principles (p. 441), for every variable at once, and §2.6 (p. 441) |
| `CartesianGlue_Plain/Inversion.v` | written | C2's `EquivTyping.v`, `CtxConv.v`, `TypingInversion.v` and `GlueTyping.v`, for the fragment; Angiuli et al., MSCS 2021, §2.11 (p. 447) |
| `CartesianGlue_Plain/Presupposition.v` | written | C2's `Presupposition.v`, for the fragment; Angiuli et al., MSCS 2021, §2.11 (p. 447) |
| `CartesianGlue_Plain/NfOf.v` | written | C2's `NfOf.v`, with a normal Glue type's parts as systems; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9) |
| `CartesianGlue_Plain/NfOfRen.v` | written | C2's `NfOfRen.v`, for the fragment |
| `CartesianGlue_Plain/Injectivity.v` | written | C2's `Injectivity.v`, for the fragment, with equal open terms of the equivalences; Huber, arXiv 1607.04156v2, §3, rule Gl-E (p. 7), differing from it in judging, not forcing, and in Glue types whose cofibrations entail each other, with partial types equal on the cofibration for the Glue types forced equal there |
| `CartesianGlue_Plain/Gluing.v` | written | C2's `Gluing.v`, for the fragment, by recursion on the type rather than a shape; Hu, Jang and Pientka, JFP 33 (2023), §7.2 (from p. 30), differing from it as C2's does |
| `CartesianGlue_Plain/GluingConv.v` | written | C2's `GluingConv.v`, for the fragment, by induction on the sizes of the types |
| `CartesianGlue_Plain/GluingRenaming.v` | written | C2's `GluingRenaming.v`, for the fragment |
| `CartesianGlue_Plain/GluingTypes.v` | written | C2's `GluingTypes.v`, for the fragment, with both open terms of the equivalence glued at every renaming (`open_glued`) |
| `CartesianGlue_Plain/GluingReflection.v` | written | C2's `GluingReflection.v` and `GluingReflectionLaws.v`, for the fragment, by induction on the size of the type |
| `CartesianGlue_Plain/GluingReifyTy.v` | written | C2's `GluingReifyTy.v`, with a Glue type's parts reified, its open terms under the binder of their argument |
| `CartesianGlue_Plain/GluingEnv.v` | written | C2's `GluingEnv.v`, for the fragment, with the judgments at an instance and a typed substitution of C2's `Restriction.v` and `OpenSubst.v` |
| `CartesianGlue_Plain/GluingSemantic.v` | written | C2's `GluingSemantic.v` and `GluingCof.v`, for the fragment, without shapes |
| `CartesianGlue_Plain/GluingIf.v` | written | C2's `GluingIf.v`, for the fragment, at every motive, Glue types included |
| `CartesianGlue_Plain/GluingGlue.v` | written | C2's `GluingGlue.v` and `GluingGlueType.v`, for the fragment, with both open terms of the equivalence glued under the binder of their argument; Angiuli et al., MSCS 2021, §2.11 (p. 447), whose equivalence, a function with contractible fibers, is here a pair of open terms of which only the first acts |
| `CartesianGlue_Plain/GluingFundamental.v` | written | C2's `GluingFundamental.v`, for the fragment, without plainness and with the glued judgments as motives; Hu, Jang and Pientka, JFP 33 (2023), §7.5 |
| `CartesianGlue_Plain/Soundness.v` | written | the soundness half of C2's `Decision.v`, for the fragment, without plainness, with a normal form shared by equal terms; Hu, Jang and Pientka, JFP 33 (2023), Theorem 7.5 |
| `CartesianGlue_Plain/DimConv.v` | written | C2's `DimConv.v`, for the fragment, with a Glue type's open terms in the motive; Angiuli et al., MSCS 2021, §2.4, equality reflection (pp. 439–440) |
| `CartesianGlue_Plain/CtxConv.v` | written | C2's `CtxConv.v`, for the fragment |
| `CartesianGlue_Plain/SysFaces.v` | written | C2's `SysFaces.v` and `tm_eq_or` of its `CofStability.v`, for the fragment's systems, and the same for types |
| `CartesianGlue_Plain/NfOfInv.v` | written | C2's `NfOfInv.v`, for the fragment, a normal Glue type inverting to its parts' systems |
| `CartesianGlue_Plain/NfOfCtx.v` | written | C2's `NfOfCtx.v`, for the fragment, a system's context converted only at its faces |
| `CartesianGlue_Plain/NfOfUnique.v` | written | C2's `NfOfUnique.v`, for the fragment, two Glue types with one normal form equal part by part at the faces |
| `CartesianGlue_Plain/Decision.v` | written | C2's `Decision.v`, for the fragment, types decided by their normal forms; Sterling and Angiuli, LICS 2021, arXiv 2101.11479v2, Corollary 47 |
| `CartesianGlue_Plain/Examples.v` | written | The finding of 2026-10-23 on C2's Dec part (d6), in the history of `docs/process/backlog.md` |
| `CartesianGlue_Plain/Domain.v` | written | C2's `Domain.v`, for the fragment; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9) |
| `CartesianGlue_Plain/Evaluation.v` | written | C2's `Evaluation.v`, for the fragment, with a readback of Glue types that keeps their parts; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9) |
| `CartesianGlue_Plain/NormExamples.v` | written | The finding of 2026-10-23 on C2's Dec part (d6) |
| `CartesianGlue_Plain/FuelOrder.v` | written | C2's `FuelOrder.v`, for the fragment |
| `CartesianGlue_Plain/Fuel.v` | written | C2's `Fuel.v`, for the fragment, with the readback of systems of types and of open terms; Abel, habilitation thesis, LMU München, §3.2 (p. 21) |
| `CartesianGlue_Plain/ReadingLaws.v` | written | C2's `ReadingLaws.v`, for the fragment |
| `CartesianGlue_Plain/StageLaws.v` | written | C2's `StageLaws.v`, for the fragment |
| `CartesianGlue_Plain/EvalStage.v` | written | C2's `EvalStageExt.v` and `EvalStage.v`, for the fragment, with the readback of systems of types and of open terms |
| `CartesianGlue_Plain/Computations.v` | written | C2's `Computations.v`, for the fragment, with the open terms of an equivalence applied by evaluation; Abel, habilitation thesis, LMU München, §3.2 (p. 21) |
| `CartesianGlue_Plain/NbePer.v` | written | C2's `NbePer.v`, for the fragment, its equality of Glue closures relating both open terms of the equivalences; Abel, habilitation thesis, §4.4 (p. 46); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9) |
| `CartesianGlue_Plain/NbeRegular.v` | written | C2's `NbeRegular.v`, for the fragment |
| `CartesianGlue_Plain/NbeClaws.v` | written | C2's `NbeClaws.v`, unchanged but for the system |
| `CartesianGlue_Plain/NbePerGlue.v` | written | C2's `NbePerGlue.v`, with the clauses of the open terms of the equivalences |
| `CartesianGlue_Plain/NbePerLawsGlue.v` | written | C2's `NbePerLawsGlue.v`, with the clauses of the open terms of the equivalences; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue_Plain/NbePerLaws.v` | written | C2's `NbePerLaws.v`, for the fragment; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue_Plain/NbePerExt.v` | written | C2's `NbePerExt.v`, its statements, proved by induction on the type without C2's similarity |
| `CartesianGlue_Plain/NbePerShift.v` | written | C2's `NbePerShift.v` and `NbePerShiftGlue.v`, for the fragment |
| `CartesianGlue_Plain/EvalRen.v` | written | C2's `RenLaws.v` and `EvalRen.v`, for the fragment, with the readback of systems of types and of open terms; Abel, habilitation thesis, §3.2 (p. 21), which renames nothing |
| `CartesianGlue_Plain/NbePerRen.v` | written | C2's `NbePerRen.v`, for the fragment |
| `CartesianGlue_Plain/NbeCofinal.v` | written | C2's `NbeCofinalGlue.v`, `NbeCofinal.v` and `NbeBoolLaws.v`, for the fragment |
| `CartesianGlue_Plain/EvalSimilar.v` | written | C2's `Similarity.v` and `EvalSimilar.v`, for the fragment and for renamings only; Abel, habilitation thesis, §3.5 (p. 26, footnote 8) |
| `CartesianGlue_Plain/NbeCtx.v` | written | C2's `NbeCtx.v`, for the fragment |
| `CartesianGlue_Plain/NbeGlue.v` | written | C2's `NbeGlue.v`, for the fragment; Abel, habilitation thesis, §4.5 (p. 47) |
| `CartesianGlue_Plain/NbeGlueBool.v` | written | C2's `NbeGlueBool.v` and `NbeBoolLaws.v`, for the fragment |
| `CartesianGlue_Plain/NbeGlueGlue.v` | written | C2's `NbeGlueGlue.v`, for the fragment |
| `CartesianGlue_Plain/NbeNeUnglue.v` | written | C2's `NbeNeUnglue.v`, for the fragment |
| `CartesianGlue_Plain/NbeGlueGlueRefl.v` | written | C2's `NbeGlueGlueRefl.v`, for the fragment |
| `CartesianGlue_Plain/NbeReify.v` | written | C2's `NbeReify.v` and `NbeGluePi.v`'s variable and readback under a binder, for the fragment; Abel, habilitation thesis, §4.5 (pp. 47–48) |
| `CartesianGlue_Plain/NbeReifyTy.v` | written | C2's `NbeReify.v`, its type readback, with a Glue type's `T` and open terms read at the faces |
| `CartesianGlue_Plain/NbeSim.v` | written | C2's `NbeSim.v` and `NbeSubst.v`, for the fragment: similarity of closures for `cper` only |
| `CartesianGlue_Plain/NbeSubst.v` | written | C2's `NbeSubst.v` and the first part of `NbeSemMotive.v`, for the fragment |
| `CartesianGlue_Plain/NbeSemJudg.v` | written | C2's `NbeSemJudg.v`, unchanged but for its imports |
| `CartesianGlue_Plain/NbeSemForm.v` | written | C2's `NbeSemForm.v` and `NbeSemVar.v`, without Π and Σ |
| `CartesianGlue_Plain/NbeNeIf.v` | written | C2's `NbeNeIf.v` and `IfReadings.v`, unchanged but for their imports and `cnf_eq` for `cnf_comp_eq` |
| `CartesianGlue_Plain/NbeSemMotive.v` | written | C2's `NbeSemMotive.v`, unchanged but for its imports |
| `CartesianGlue_Plain/NbeSemIfStage.v` | written | C2's `NbeSemIfStage.v`, unchanged but for its imports and `cnf_eq` for `cnf_comp_eq` |
| `CartesianGlue_Plain/NbeSemIf.v` | written | C2's `NbeSemIf.v`, unchanged but for its imports |
| `CartesianGlue_Plain/NbeSplit.v` | written | C2's `NbeSplit.v`, unchanged but for its imports |
| `CartesianGlue_Plain/NbeSemSplit.v` | written | C2's `NbeSemSplit.v`, unchanged but for its imports |
| `CartesianGlue_Plain/NbeUnglueCross.v` | written | C2's `NbeUnglueCross.v`, for the fragment, an equivalence's function applied by evaluation |
| `CartesianGlue_Plain/NbeSemGlueTy.v` | written | C2's `NbeSemGlueTy.v`, for the fragment, with both open terms of the equivalence related |
| `CartesianGlue_Plain/NbeGlueEval.v` | written | C2's `NbeGlueEval.v`, for the fragment |
| `CartesianGlue_Plain/NbeSemUnglue.v` | written | C2's `NbeSemUnglue.v`, for the fragment |
| `CartesianGlue_Plain/NbeSemGlue.v` | written | C2's `NbeSemGlue.v`, for the fragment |
| `CartesianGlue_Plain/NbeValid.v` | written | C2's `NbeValidSubst.v` and `NbeValidDeep.v`, for the fragment, without substitutions of dimensions |
| `CartesianGlue_Plain/NbeFundMotive.v` | written | C2's `NbeFundMotive.v`, for the fragment, its motives without substitutions of dimensions |
| `CartesianGlue_Plain/NbeFundamental.v` | written | C2's `NbeFundamental.v`, for the fragment; Hu, Jang and Pientka, JFP 33 (2023), §6.4, Theorem 6.7, p. 29 |
| `CartesianGlue_Plain/NbeCompleteness.v` | written | C2's `NbeCompleteness.v`, for the fragment; Hu, Jang and Pientka, JFP 33 (2023), Theorem 6.8 |
| `CartesianGlue_Plain/Reduction.v` | written | C2's `Reduction.v`, for the fragment; Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §2 (pp. 2–3; Glue, p. 3) |
| `CartesianGlue_Plain/SubjectReduction.v` | written | C2's `SubjectReduction.v`, for the fragment; Huber, arXiv 1607.04156v2, §2 (p. 2) |
| `CartesianGlue_Plain/Consistency.v` | written | C2's `Consistency.v`; for canonicity, Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §1 (p. 1) and Corollary 4.21 (p. 29), stated for `N` with a unique numeral, here with `bool` and without uniqueness |
| `CartesianGlue_Plain/FaceNormalization.v` | written | C2's `NormalTrees.v`, its faces without the trees; Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23), its first step only |
| `CartesianGlue_Plain/Restriction.v` | written | C2's `Restriction.v`, its case analysis on the faces, asking no valid type of terms; Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23) |
| `CartesianGlue_Plain/FaceDecision.v` | written | C2's `FaceDecision.v`, with C2-Plain's deciders of `Decision.v`; Sterling and Angiuli, arXiv 2101.11479v2, Remark 48 (p. 12) |
| `CartesianGlue_Plain/CheckerCases.v` | written | C2's `CheckerCases.v` and the `abort` and system cases of its `CheckerIntro.v`, with the inversions of typing they use and the laws of `Injectivity.v`'s `whd` |
| `CartesianGlue_Plain/GlueInversion.v` | written | the inversions of C2's `CheckerGlue.v` and its `HypInversion.v`'s `glue_inv_prime`, through `Injectivity.v`'s `ty_eq_inv`, with the inversions of typing at `glue` and `unglue` |
| `CartesianGlue_Plain/CheckerGlue.v` | written | C2's `CheckerGlue.v` and the Glue case of its `CheckerTypes.v`, an equivalence decided as a pair of open terms |
| `CartesianGlue_Plain/Checker.v` | written | C2's `Checker.v`, for the fragment, refuting the terms and types of C2's syntax that no rule of C2-Plain types |
| `CartesianGlue_Plain/CheckerDecision.v` | written | C2's `CheckerDecision.v`, with examples of the fragment |
