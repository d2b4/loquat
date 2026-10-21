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

1. C1b's departures; and a rule with a premise in a context extended
   by `A` also asks that `A` be a type, and pairing that the family of
   the Σ type be one, as LogRel-Coq's rules do, which the paper
   presupposes.
