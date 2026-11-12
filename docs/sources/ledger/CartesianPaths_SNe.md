# Source ledger: CartesianPaths_SNe

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianPaths_SNe

C1b-SNe, the variant of C1b that runs the experiment "Cubical
normalization" of map section 7: the fragment of C1b without Kan
composition, systems or cofibration hypotheses, over C1b's syntax and
C1a's cofibrations, normalized with the stabilized neutrals of Sterling
and Angiuli, "Normalization for Cubical Type Theory" (LICS 2021, arXiv
2101.11479v2). It also runs the experiment "Decision of equality for
cubical normalization", by normalization by evaluation after Hu, Jang
and Pientka, "Normalization by evaluation for modal dependent type
theory" (JFP 33, 2023). Written here; no code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianPaths_SNe/Typing.v` | written | The rules of C1b's `Typing.v` for booleans and path types, without cofibrations [1] |
| `CartesianPaths_SNe/Stability.v` | written | C1b's `DimStability.v` and `Renaming.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6 (p. 441) |
| `CartesianPaths_SNe/NormalForms.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 6 (p. 9), Fig. 12 (p. 22) |
| `CartesianPaths_SNe/Reduction.v` | written | Huber, arXiv 1607.04156v2, §2 (pp. 2–4), its path types dependent over the dimension, where Huber's `Path` is not; C1b's `Reduction.v` |
| `CartesianPaths_SNe/SubjectReduction.v` | written | Huber, arXiv 1607.04156v2, §2 (p. 2); C1b's `SubjectReduction.v` |
| `CartesianPaths_SNe/Inversion.v` | written | The rules of `Typing.v` |
| `CartesianPaths_SNe/Computability.v` | written | C1b's `Computability.v`; Huber, arXiv 1607.04156v2, §3 (pp. 5–13), Lemmas 3.8 (1)(a) and 3.11 (pp. 10, 13), under judgmental equality of types |
| `CartesianPaths_SNe/Reflection.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Warning 17 and Definition 18 (p. 8), Fig. 6 (p. 9) |
| `CartesianPaths_SNe/Normalization.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Construction 39, Theorems 41 and 42 (p. 12), the existence of an equal normal form only; Huber, Theorem 4.3 (p. 17) |
| `CartesianPaths_SNe/Evaluation.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §5 (pp. 17–23); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 6 (p. 9) |
| `CartesianPaths_SNe/EvalLaws.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §5.3 (p. 21) |
| `CartesianPaths_SNe/EvalSubst.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §5.3 (p. 21) |
| `CartesianPaths_SNe/Model.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §§6.1–6.2 (pp. 23–27) |
| `CartesianPaths_SNe/ModelRules.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §6.4 (p. 28); the rules of `Typing.v` |
| `CartesianPaths_SNe/WellShaped.v` | written | The rules of `Typing.v` |
| `CartesianPaths_SNe/Completeness.v` | written | Hu, Jang and Pientka, JFP 33 (2023), Theorems 6.7 and 6.8 (p. 29) |
| `CartesianPaths_SNe/Idempotence.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Lemma 44 (p. 12) |
| `CartesianPaths_SNe/Decision.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Theorem 42 and Corollary 47 (p. 12); Hu, Jang and Pientka, JFP 33 (2023), Theorem 7.5 (p. 36) |
| `CartesianPaths_SNe/Canonicity.v` | written | Huber, arXiv 1607.04156v2, Corollaries 4.21 and 4.22 (p. 29), with `bool` for `N`; C1b's `Canonicity.v` |
| `CartesianPaths_SNe/Checker.v` | written | The rules of `Typing.v`; C1b's `Checker.v` |
| `CartesianPaths_SNe/CheckerSound.v` | written | The rules of `Typing.v`; C1b's `CheckerSound.v` |
| `CartesianPaths_SNe/CheckerComplete.v` | written | The rules of `Typing.v`; C1b's `CheckerComplete.v` |
| `CartesianPaths_SNe/CheckerDecision.v` | written | The rules of `Typing.v`; C1b's `CheckerDecision.v` |

1. `if` is non-dependent, so that no judgment binds a term variable;
   congruence of path application asks for the same dimension term.
