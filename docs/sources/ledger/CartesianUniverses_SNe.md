# Source ledger: CartesianUniverses_SNe

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianUniverses_SNe

C4-SNe, the variant that runs the experiment "Injectivity under a
cubical universe" of map section 7: C1b-SNe's fragment (booleans and
path types, without Kan composition or cofibrations) with one Tarski
universe of codes for booleans and path types, over C4's syntax and its
laws. Written here, following C1b-SNe and C4, whose rules follow
Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, "Syntax
and models of Cartesian cubical type theory" (MSCS 31, 2021, published
version). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianUniverses_SNe/Typing.v` | written | The rules of C1b-SNe's `Typing.v`, and those of C4's `Typing.v` for one universe with codes of booleans and path types; Angiuli et al., MSCS 2021, §2.10, §2.12, §2.13 [1] |
| `CartesianUniverses_SNe/Stability.v` | written | C1b-SNe's `Stability.v`, with C4's cases of the universe; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6 (p. 441) |
| `CartesianUniverses_SNe/Presupposition.v` | written | C4's `Presupposition.v`, for the fragment |
| `CartesianUniverses_SNe/Examples.v` | written | The rules of `Typing.v`; Angiuli et al., MSCS 2021, §2.10, §2.12 |
| `CartesianUniverses_SNe/Reduction.v` | written | C1b-SNe's `Reduction.v`, with C4-SNe's path β premise; Huber, arXiv 1607.04156v2, §2 (pp. 2–4), its path types dependent over the dimension, where Huber's `Path` is not |
| `CartesianUniverses_SNe/SubjectReduction.v` | written | C1b-SNe's `SubjectReduction.v`; Huber, arXiv 1607.04156v2, §2 (p. 2) |
| `CartesianUniverses_SNe/Domain.v` | written | C1b's `Domain.v`; Hu, Jang and Pientka, JFP 33 (2023), §5; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 6 [2] |
| `CartesianUniverses_SNe/DomainLaws.v` | written | C1b's `ReadingLaws.v` and `StageLaws.v` |
| `CartesianUniverses_SNe/Evaluation.v` | written | C1b-SNe's `Evaluation.v`; Hu, Jang and Pientka, JFP 33 (2023), §5 |
| `CartesianUniverses_SNe/EvalLaws.v` | written | C1b-SNe's `EvalLaws.v` |
| `CartesianUniverses_SNe/EvalSubst.v` | written | C1b-SNe's `EvalSubst.v` |
| `CartesianUniverses_SNe/NormalForms.v` | written | C1b-SNe's `NormalForms.v`, not indexed by shapes, and C4's normal codes; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 6, Fig. 12 |
| `CartesianUniverses_SNe/Model.v` | written | C1b's `TypedReadings.v` and C1b-SNe's `Model.v`; Hu, Jang and Pientka, JFP 33 (2023), §6.1, §6.2 [3] |
| `CartesianUniverses_SNe/ReadbackNormal.v` | written | No source: readback of values well typed in `Model.v`, with the fuel of `Fuel.v`, is normal |
| `CartesianUniverses_SNe/ModelRules.v` | written | C1b-SNe's `ModelRules.v` |
| `CartesianUniverses_SNe/Fundamental.v` | written | C1b-SNe's `Completeness.v`; Hu, Jang and Pientka, JFP 33 (2023), §6.4, Theorem 6.7, p. 29, without its clauses for substitutions and context equality, which this syntax has no judgments for |
| `CartesianUniverses_SNe/Completeness.v` | written | C1b-SNe's `Completeness.v`; Hu, Jang and Pientka, JFP 33 (2023), Theorem 6.8 |
| `CartesianUniverses_SNe/RenameReadings.v` | written | No source: a relation of readings, values and evaluation along renamings of dimension variables, for `Fuel.v` |
| `CartesianUniverses_SNe/Fuel.v` | written | No source: the fuel of `Domain.v`'s readback suffices, by the relation of readings along renamings of `RenameReadings.v` |
| `CartesianUniverses_SNe/NormLaws.v` | written | No source: the normal forms of `Evaluation.v`'s normalization function at `bool`, the universe and path types, and of terms of path types, in terms of their parts |
| `CartesianUniverses_SNe/NormDecode.v` | written | No source: the normal type of a decoding is the decoding of its code's normal form, on readings whose codes never decode to the universe |
| `CartesianUniverses_SNe/Computability.v` | written | Following `CartesianPaths_SNe/Computability.v` (C1b-SNe): computability predicates by levels, Kripke over substitutions of dimensions, stated at the normal type read back from the type's reading |
| `CartesianUniverses_SNe/ComputabilityLaws.v` | written | Following `CartesianPaths_SNe/Computability.v` and `CartesianPaths_SNe/Reflection.v` (C1b-SNe): closure of the predicates under equal types and equal terms, and reification |
| `CartesianUniverses_SNe/ReflectionLines.v` | written | No source: the line of a path type at a dimension, its stages, and the reflection hypothesis carried from a path to its lines |
| `CartesianUniverses_SNe/Reflection.v` | written | Following `CartesianPaths_SNe/Reflection.v` (C1b-SNe): a term computable or reflecting a neutral at every stage, with a value well typed in the model, is computable |
| `CartesianUniverses_SNe/CompPaths.v` | written | Following the path cases of `CartesianPaths_SNe/Normalization.v` (C1b-SNe): the predicates at path types, with a path type's syntactic line carried beside its normal one [4] |
| `CartesianUniverses_SNe/CompRules.v` | written | Following the cases of `CartesianPaths_SNe/Normalization.v` (C1b-SNe): the semantic rules of types and paths, over renamings into larger contexts |
| `CartesianUniverses_SNe/CompCodes.v` | written | No source: the semantic rules of the codes of booleans and path types |
| `CartesianUniverses_SNe/CompConv.v` | written | Following the cases of variables and conversion of `CartesianPaths_SNe/Normalization.v` (C1b-SNe): environments, and equal types and terms under the computability predicates |
| `CartesianUniverses_SNe/CompEnv.v` | written | Following the cases of variables and `if` of `CartesianPaths_SNe/Normalization.v` (C1b-SNe): the semantic rules that read the environment or the model |
| `CartesianUniverses_SNe/CompFundamental.v` | written | Following the fundamental lemma of `CartesianPaths_SNe/Normalization.v` (C1b-SNe), carrying a type's syntactic path lines [4] |
| `CartesianUniverses_SNe/Soundness.v` | written | Following `CartesianPaths_SNe/Decision.v` (C1b-SNe): soundness from the fundamental lemma, equality by normal forms; Sterling and Angiuli, arXiv 2101.11479v2, Theorem 42 (p. 12), its soundness (2) from a term equal to its normal form |
| `CartesianUniverses_SNe/Normal.v` | written | C1b-SNe's `Normalization.v` (its `normalization` and `normalization_ty`); Sterling and Angiuli, arXiv 2101.11479v2, Theorem 41 (p. 12), with Theorem 42 (p. 12) for the corollaries |
| `CartesianUniverses_SNe/Canonicity.v` | written | C1b-SNe's `Canonicity.v`; Huber, arXiv 1607.04156v2, Corollaries 4.21 and 4.22, p. 29, stated for `N`, here with `bool` |
| `CartesianUniverses_SNe/Injectivity.v` | written | No source: injectivity of path types and decodings from equal normal forms |
| `CartesianUniverses_SNe/Decision.v` | written | C1b-SNe's `Decision.v`, its decision of equality; Sterling and Angiuli, arXiv 2101.11479v2, Corollary 47 (p. 12) |
| `CartesianUniverses_SNe/Checker.v` | written | C1b-SNe's `Checker.v`, every type inferred and a path application's read through its normal type |
| `CartesianUniverses_SNe/CheckerSound.v` | written | C1b-SNe's `CheckerSound.v` |
| `CartesianUniverses_SNe/CheckerComplete.v` | written | C1b-SNe's `CheckerComplete.v`, path types read through completeness of normalization |
| `CartesianUniverses_SNe/CheckerDecision.v` | written | C1b-SNe's `CheckerDecision.v` |

1. One universe `TU 0`, with no composition, so no Glue types; no code
   of a universe and no lifts; as in C1b-SNe, `if` is non-dependent
   and judgments have no context of cofibrations.
2. A code reads as the type it decodes to, and readback recurs on fuel
   rather than on the shape of the syntactic type, since the shape of
   a decoded type varies with the stage.
3. Well-typed readings recur on the reading of the type, in two
   layers: the small types, with no universe, and the readings of the
   universe, which code small types.
4. `E_path_beta` takes the typing of the body, as C4's does, and
   `TE_El_path` the premises of `T_cpath` rather than its conclusion,
   an equivalent rule; so presupposition and the soundness proof's
   induction need no injectivity of path types or of codes (decided
   2026-10-23, decisions.md). The predicates are stated at the normal type,
   so the fundamental lemma carries a path type's syntactic line.
