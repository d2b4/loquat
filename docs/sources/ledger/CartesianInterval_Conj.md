# Source ledger: CartesianInterval_Conj

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianInterval_Conj

C1a-Conj, the variant that runs the experiment "Swan's identity type in
Cartesian cubical type theory" of map section 7: C1a's cofibrations
with conjunction, its rules, and the equality of interprovable
cofibrations, over C1a's dimension terms and their laws. Written here,
following C1a, whose rules follow Angiuli, Brunerie, Coquand, Harper,
Hou (Favonia) and Licata, "Syntax and models of Cartesian cubical type
theory" (MSCS 31, 2021, published version), with the four rules for
cofibrations of its §2.16 (p. 454). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianInterval_Conj/Syntax.v` | written | C1a's `Syntax.v`, its cofibrations with conjunction; Angiuli et al., MSCS 2021, §2.4 (p. 438), §2.16 (p. 454) |
| `CartesianInterval_Conj/Entailment.v` | written | C1a's `Entailment.v`, with the rules for conjunction and the equality of cofibrations; Angiuli et al., MSCS 2021, §2.16 (p. 454) |
| `CartesianInterval_Conj/Stability.v` | written | C1a's `Stability.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
| `CartesianInterval_Conj/CofEquality.v` | written | the laws of the equality of cofibrations; Angiuli et al., MSCS 2021, §2.16, its rule of "propositional univalence" (p. 454) and its use (p. 455) |
| `CartesianInterval_Conj/Semantics.v` | written | C1a's `Semantics.v`, conjunction read as the intersection of sieves; Angiuli et al., MSCS 2021, §2.4 (pp. 437–439) |
| `CartesianInterval_Conj/Normal.v` | written | C1a's `Normal.v`, its normal forms disjunctions of conjunctions of equations; Angiuli et al., MSCS 2021, §2.16 (p. 454) |
| `CartesianInterval_Conj/NormalEquiv.v` | written | C1a's `NormalEquiv.v`, for conjunctions of equations |
| `CartesianInterval_Conj/Decision.v` | written | C1a's `Decision.v`, a conjunction of the goal's normal form checked under the unifier, and C1a's `Unify.v`'s lemmas that equations entail their unifier, restated; Angiuli et al., MSCS 2021, §2.4 (p. 439), §2.16 (p. 454) |
| `CartesianInterval_Conj/Examples.v` | written | Angiuli et al., MSCS 2021, §2.4 (p. 438) for two equations, §2.16 (p. 455) for the boundary of the Kan operation of identity types |
| `CartesianInterval_Conj/Unifiers.v` | written | C1a's `Unifiers.v`, with its faces' unifiers (`face_unifier`); Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4, equality reflection (p. 439) |
| `CartesianInterval_Conj/Clauses.v` | written | C1a's `Faces.v`, its orientation of equations; for the conjunctions of Angiuli et al., MSCS 2021, §2.16 (p. 454) |
| `CartesianInterval_Conj/ClauseOrder.v` | written | for `Faces.v`, over C1a's `EqnSort.v` |
| `CartesianInterval_Conj/Faces.v` | written | C1a's `Faces.v` and `FacesCanon.v`; Huber, arXiv 1607.04156v2, p. 23 (irreducible cofibrations, before Remark 4.18); Angiuli et al., MSCS 2021, §2.16 (p. 454) |
| `CartesianInterval_Conj/FacesStages.v` | written | C1a's `FacesCanon.v`, its laws along stages, over `Faces.v`'s clauses |
