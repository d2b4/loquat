# Source ledger: CartesianPiSigma

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianPiSigma

C1c, C1b with Π and Σ types, the third sub-row of C1 in map section 7
and the whole of C1. Written here, following Angiuli, Brunerie,
Coquand, Harper, Hou (Favonia) and Licata, "Syntax and models of
Cartesian cubical type theory" (MSCS 31, 2021, published version),
and C1b's files. No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianPiSigma/Syntax.v` | written | Angiuli et al., MSCS 2021, §2.4 (p. 440), §2.7 (pp. 442, 444), §§2.8–2.10 (pp. 445–446), §2.13 (p. 451); σ-calculus; C1b's `Syntax.v` |
| `CartesianPiSigma/Typing.v` | written | Angiuli et al., MSCS 2021, §§2.4–2.7 (pp. 440–442), §2.8 (p. 445), §2.9 (p. 446), §2.10 (pp. 446–447), §2.13 (p. 451); C1b's `Typing.v` [1] |
| `CartesianPiSigma/Examples.v` | written | Angiuli et al., MSCS 2021, §§2.7–2.10 |
| `CartesianPiSigma/SyntaxLaws.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436); σ-calculus; C1b's `SyntaxLaws.v` |
| `CartesianPiSigma/SubstLaws.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus; C1b's `SubstLaws.v` |
| `CartesianPiSigma/ContextLaws.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6 (p. 441); C1b's `SyntaxDimLaws.v`, the part on contexts |
| `CartesianPiSigma/Induction.v` | written | The judgments of `Typing.v`; Angiuli et al., MSCS 2021, §2.7 (p. 442), §2.8 (p. 445), §2.9 (p. 446), §2.10 (p. 447); C1b's `Induction.v` |
| `CartesianPiSigma/CofStability.v` | written | Angiuli et al., MSCS 2021, §2.4 (p. 439); C1b's `CofStability.v` |
| `CartesianPiSigma/DimStability.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436); C1b's `DimStability.v` |
| `CartesianPiSigma/Renaming.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); C1b's `Renaming.v` |
| `CartesianPiSigma/Substitution.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); C1b's `Substitution.v` |
| `CartesianPiSigma/Reduction.v` | written | Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §2 (pp. 2–4; Π and Σ, p. 3); C1b's `Reduction.v` [2] |
| `CartesianPiSigma/SubjectReduction.v` | written | Huber, arXiv 1607.04156v2, §2 (p. 2); C1b's `SubjectReduction.v` |

1. C1b's departures; and a rule with a premise in a context extended
   by `A` also asks that `A` be a type, and pairing that the family of
   the Σ type be one, as LogRel-Coq's rules do, which the paper
   presupposes.
2. C1b's departures from Huber's reduction, and a β-rule of the second
   projection that also takes the typing of its redex.
