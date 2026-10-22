# Source ledger: CartesianUniverses

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianUniverses

C4, C3 with a cumulative hierarchy of Tarski universes with lifts, the
fourth row of map section 7. Written here, following C3's files, which
follow Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
"Syntax and models of Cartesian cubical type theory" (MSCS 31, 2021,
published version), §2.12 for the universes, with D3's codes and lifts
(`MLTTUniverses/`). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianUniverses/Syntax.v` | written | C3's `Syntax.v`; Angiuli et al., MSCS 2021, §2.12 (pp. 449–450); D3's `DeclarativeTyping.v` |
| `CartesianUniverses/Equivalences.v` | written | C3's `Equivalences.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4) |
| `CartesianUniverses/ComGlue.v` | written | C3's `ComGlue.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (pp. 448–449) |
| `CartesianUniverses/KanEquations.v` | written | C3's `Typing.v`, its right sides of the Kan equations; Angiuli et al., MSCS 2021, §2.8 (p. 445), §2.9 (p. 446), §2.10 (p. 447); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianUniverses/SyntaxLaws.v` | written | C3's `SyntaxLaws.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436); σ-calculus |
| `CartesianUniverses/SubstLaws.v` | written | C3's `SubstLaws.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus |
| `CartesianUniverses/ContextLaws.v` | written | C3's `ContextLaws.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6 (p. 441) |
| `CartesianUniverses/ComLaws.v` | written | C3's `Induction.v`, without its induction over the judgments; Angiuli et al., MSCS 2021, §2.7 (p. 442), §2.8 (p. 445), §2.9 (p. 446), §2.10 (p. 447); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianUniverses/ComGlueLaws.v` | written | C3's `ComGlueLaws.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6 (p. 441), §2.11 (pp. 448–449) |
| `CartesianUniverses/IdentityEquiv.v` | written | Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.12 (p. 450); C3's `IdentityFibers.v` |
| `CartesianUniverses/ComU.v` | written | Angiuli et al., MSCS 2021, §2.12 (p. 450) |
| `CartesianUniverses/Typing.v` | written | C3's `Typing.v`; Angiuli et al., MSCS 2021, §2.12 (pp. 449–450); D3's `DeclarativeTyping.v` |
| `CartesianUniverses/Examples.v` | written | Angiuli et al., MSCS 2021, §2.12 (pp. 449–450); D3's `DeclarativeTyping.v` |
| `CartesianUniverses/Induction.v` | written | C3's `Induction.v`, its combined induction |
| `CartesianUniverses/CofStability.v` | written | C3's `CofStability.v`; Angiuli et al., MSCS 2021, §2.4 (p. 439) |
| `CartesianUniverses/DimStability.v` | written | C3's `DimStability.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `CartesianUniverses/Renaming.v` | written | C3's `Renaming.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441) |
| `CartesianUniverses/Substitution.v` | written | C3's `Substitution.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441) |
| `CartesianUniverses/DimConv.v` | written | C3's `DimConv.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.5 (pp. 440–441); Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23) |
| `CartesianUniverses/Reduction.v` | written | C3's `Reduction.v`; Huber, arXiv 1607.04156v2, §2 (pp. 2–4); Angiuli et al., MSCS 2021, §2.12 (pp. 449–450) |
| `CartesianUniverses/SubjectReduction.v` | written | C3's `SubjectReduction.v`; Huber, arXiv 1607.04156v2, §2 (p. 2) |
| `CartesianUniverses/CtxConv.v` | written | C3's `CtxConv.v`; Angiuli et al., MSCS 2021, §2.5 (pp. 440–441) |
| `CartesianUniverses/EquivTyping.v` | written | C3's `EquivTyping.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443) |
| `CartesianUniverses/IdentitySquare.v` | written | Angiuli et al., MSCS 2021, §2.7 (pp. 442–443); C3's `IdentityFibers.v` |
| `CartesianUniverses/IdentityTyping.v` | written | Angiuli et al., MSCS 2021, §2.7 (pp. 442–443); C3's `IdentityFibers.v` and `IdentityEquiv.v` |
