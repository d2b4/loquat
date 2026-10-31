# Source ledger: CartesianGlue_Plain

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianGlue_Plain

C2-Plain, the variant that runs the experiment "Lifting plainness from
C2's Dec" of map section 7: C2's fragment of booleans with a dependent
`if`, Glue types, `glue`, `unglue`, `abort` and systems, without Π, Σ,
path types or Kan composition, its equivalences pairs of open
functions, over C2's syntax and its laws. Written here, following C2,
whose rules follow Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
and Licata, "Syntax and models of Cartesian cubical type theory" (MSCS
31, 2021, published version). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianGlue_Plain/Typing.v` | written | The rules of C2's `Typing.v` for the fragment; Angiuli et al., MSCS 2021, §2.4, §2.11 (p. 447), §2.13 (p. 451) |
| `CartesianGlue_Plain/Stability.v` | written | C2's `CofStability.v`, `DimStability.v` and `Renaming.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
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
| `CartesianGlue_Plain/EvalRen.v` | written | C2's `RenLaws.v` and `EvalRen.v`, for the fragment, with the readback of systems of types and of open terms; Abel, habilitation thesis, §3.2 (p. 21) |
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
