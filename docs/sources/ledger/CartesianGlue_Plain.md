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
