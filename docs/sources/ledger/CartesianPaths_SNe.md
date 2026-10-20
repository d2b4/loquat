# Source ledger: CartesianPaths_SNe

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianPaths_SNe

C1b-SNe, the variant of C1b that runs the experiment "Cubical
normalization" of map section 7: the fragment of C1b without Kan
composition, systems or cofibration hypotheses, over C1b's syntax and
C1a's cofibrations, normalized with the stabilized neutrals of Sterling
and Angiuli, "Normalization for Cubical Type Theory" (LICS 2021, arXiv
2101.11479v2). Written here; no code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianPaths_SNe/Typing.v` | written | The rules of C1b's `Typing.v` for booleans and path types, without cofibrations [1] |
| `CartesianPaths_SNe/Stability.v` | written | C1b's `DimStability.v` and `Renaming.v` |
| `CartesianPaths_SNe/NormalForms.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 6 (p. 9), Fig. 12 (p. 22) |
| `CartesianPaths_SNe/Inversion.v` | written | The rules of `Typing.v` |
| `CartesianPaths_SNe/DimLaws.v` | written | C1b's `Computability.v`; σ-calculus |
| `CartesianPaths_SNe/Computability.v` | written | C1b's `Computability.v`; Huber, arXiv 1607.04156v2, §3 (pp. 5–13) |
| `CartesianPaths_SNe/Reflection.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Warning 17 and Definition 18 (p. 8), Fig. 6 (p. 9) |
| `CartesianPaths_SNe/Normalization.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Construction 39, Theorems 41 and 42 (p. 12); Huber, Theorem 4.3 (p. 17) |

1. `if` is non-dependent, so that no judgment binds a term variable;
   congruence of path application asks for the same dimension term.
