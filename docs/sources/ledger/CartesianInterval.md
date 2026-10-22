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
| `CartesianInterval/Syntax.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436) and §2.4 (p. 438); σ-calculus of Abadi et al. |
| `CartesianInterval/Entailment.v` | written | Angiuli et al., MSCS 2021, §2.4 (pp. 438–439); transport rule of Riehl and Shulman 2017; fresh-variable rule written here |
| `CartesianInterval/Stability.v` | written | Angiuli et al., MSCS 2021, admissible rules of §2.3 (p. 436) and §2.4 (p. 439); `entails_cshift_bot`, `entails_bot_cons` and `cof_le_tl2` moved from C1b's `Inversion.v` and `CheckerComplete.v` |
| `CartesianInterval/Semantics.v` | written | Angiuli et al., MSCS 2021, §2.4 (pp. 437–439), formulas as sieves on the cube category |
| `CartesianInterval/Valuations.v` | written | Angiuli et al., MSCS 2021, §2.4 (pp. 437–439), the cube model at substitutions of constants; moved from C1b and C1c |
| `CartesianInterval/Normal.v` | written | Angiuli et al., MSCS 2021, §2.4; elimination of ∀ written here |
| `CartesianInterval/NormalEquiv.v` | written | Angiuli et al., MSCS 2021, §2.4; elimination of ∀ written here |
| `CartesianInterval/Unify.v` | written | Written here: unification of dimension terms |
| `CartesianInterval/Decision.v` | written | Angiuli et al., MSCS 2021, §2.4 (p. 439) and §1.3 (p. 433); the procedure written here |
| `CartesianInterval/EqnSort.v` | written | Sorting for `Faces.v`, written here |
| `CartesianInterval/Faces.v` | written | Huber, arXiv 1607.04156v2, p. 23 (irreducible cofibrations, before Remark 4.18); canonicity written here; `forallb_in_ext` moved from C1b's `VcomLaws.v` and C1c's `FuelOrder.v` |
| `CartesianInterval/Instances.v` | written | Huber, arXiv 1607.04156v2, §4, before Theorem 4.3 (pp. 16–17); moved from C1b's `Fundamental.v`, and `sat_nil` from C1b's and C1c's `Normalization.v`, for C1b and C1c |
| `CartesianInterval/InstanceLaws.v` | written | Huber, arXiv 1607.04156v2, §4, before Theorem 4.3 (pp. 16–17), as `Instances.v`; moved from C1b's `NbeRules.v`, `NbeCom.v`, `NbeModel.v`, `NbeSemCom.v`, `NbeSemPaths.v`, `NbeComEq.v` and `VcomTyping.v` and C1c's `NbeSemForm.v`, `NbeSemPath.v`, `NbeSplit.v` and `NbeSemSplit.v`, each law once |
| `CartesianInterval/Unifiers.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.5 (pp. 440–441); Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); moved from C1b's `DimConv.v`, `CtxConv.v`, `KanTyping.v` and `NormalSystems.v`, and `face_solve` and `face_unifier` from C1b's and C1c's `NormalTrees.v`, for C1b and C1c |
| `CartesianInterval/Stages.v` | written | C1b-SNe's domain; moved from C1b's `Domain.v` and `StageLaws.v`, with C1c's laws of stages, for C1b, C1b-SNe and C1c |
