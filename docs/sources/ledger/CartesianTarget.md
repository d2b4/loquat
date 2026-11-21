# Source ledger: CartesianTarget

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianTarget

C5, C4 with natural numbers, the empty type, unit, binary sums and an
identity type whose J computes judgmentally, the last row of map
section 7, over C1a-Conj's cofibrations. Written here, following C4's
files, which follow Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
and Licata, "Syntax and models of Cartesian cubical type theory" (MSCS
31, 2021, published version), §2.14 for the natural numbers and §2.16
for the identity type, with D5's empty type, unit and sums
(`MLTTTarget/`). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianTarget/Syntax.v` | written | C4's `Syntax.v`; Angiuli et al., MSCS 2021, §2.14 (pp. 451–452), §2.16 (pp. 453–455); D5's `DeclarativeTyping.v` |
| `CartesianTarget/SyntaxLaws.v` | written | C4's `SyntaxLaws.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); the laws derived from its inductions are `LibCubical/DimSubst.v`'s |
| `CartesianTarget/SubstLaws.v` | written | C4's `SubstLaws.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); the laws derived from its inductions are `LibCubical/TermSubst.v`'s; holds `ty_subst1_shift`, from `LibCubical/TermSubst.v`, since 2026-11-13 |
| `CartesianTarget/ContextLaws.v` | written | `LibCubical/ContextLaws.v` at C5's row of contexts, since 2026-11-13; C4's `ContextLaws.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6, weakening and exchange (p. 441), whose renamings between contexts its laws serve |
| `CartesianTarget/KanEquations.v` | written | C4's `KanEquations.v`; Angiuli et al., MSCS 2021, §2.8 (p. 445), §2.9 (p. 446), §2.10 (p. 447), §2.16 (pp. 454–455); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21), the equation of `ind_S1` on `hcom_S1` being the one Fig. 11 implements on the model's `fhcom`, its one family on `i = r ∨ φ` a tube and a base here; at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it |
| `CartesianTarget/ComLaws.v` | written | C4's `ComLaws.v`; Angiuli et al., MSCS 2021, §2.7 (p. 442), §2.8 (p. 445), §2.9 (p. 446), §2.10 (p. 447); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21), the equation of `ind_S1` on `hcom_S1` being the one Fig. 11 implements on the model's `fhcom`, its one family on `i = r ∨ φ` a tube and a base here |
| `CartesianTarget/IdentityLaws.v` | written | Angiuli et al., MSCS 2021, §2.16 (pp. 454–455); C4's `ComLaws.v`, its form of laws |
| `CartesianTarget/Row.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C5's names for the module types of `LibCubical`; holds `coe` since 2026-11-13, moved from `RowLaws.v` |
| `CartesianTarget/RowContexts.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C5's operations, membership of contexts, computations and laws for `LibCubical/ContextLaws.v` |
| `CartesianTarget/RowTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C1a-Conj's entailment and order, C5's judgments, its well-formed contexts and the rules for `LibCubical/KanSystemsRow.v`; the row of `RowLaws.v` since 2026-11-13 |
| `CartesianTarget/RowGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C5's row of equal types of equivalences with its Glue types, and the rules and laws for `LibCubical/GlueTypingRow.v`; the row of `RowFillTyping.v` since 2026-11-13 |
| `CartesianTarget/RowLaws.v` | written | The reuse pilot's rows of laws (`docs/experiments/cubical-reuse.md`, "`ComGlueLaws.v` whole, with `ComGlue.v`"): C5's substitutions, computation rules and laws for `LibCubical/ComGlueLaws.v`, `LibCubical/IdentityEquiv.v`, `LibCubical/IdentityFiber.v` (since 2026-11-13) and `LibCubical/ComU.v` |
| `CartesianTarget/Equivalences.v` | written | `LibCubical/Equivalences.v` at C5's row, since 2026-11-13; the definitions were written for C2 following Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), and Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4) |
| `CartesianTarget/ComGlue.v` | written | `LibCubical/ComGlue.v` at C5's row, since 2026-11-13; the definitions were written for C2 following Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (pp. 448–449) |
| `CartesianTarget/ComGlueLaws.v` | written | `LibCubical/ComGlueLaws.v` at C5's row of laws, since 2026-11-13; the lemmas were written for C2 following Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6 (p. 441), §2.11 (pp. 448–449) |
| `CartesianTarget/IdentityEquiv.v` | written | `LibCubical/IdentityEquiv.v` at C5's row of laws, since 2026-11-13; the definitions and lemmas were written for C4 following Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.12 (p. 450), which names `isEquiv` for p. 443's condition |
| `CartesianTarget/IdentityFiber.v` | written | `LibCubical/IdentityFiber.v` at C5's row of laws, since 2026-11-13; the definitions and lemmas were `IdentitySquare.v`'s, and before 2026-11-13 `IdentityTyping.v`'s and `IdentityEquivTyping.v`'s; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443) |
| `CartesianTarget/ComU.v` | written | `LibCubical/ComU.v` at C5's row of laws, since 2026-11-13; the definitions and lemmas were written for C4 following Angiuli et al., MSCS 2021, §2.12 (p. 450) |
| `CartesianTarget/Typing.v` | written | C4's `Typing.v`; Angiuli et al., MSCS 2021, §2.14 (pp. 451–452), §2.16 (pp. 453–455); Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §4.5 (p. 11); D5's `DeclarativeTyping.v` |
| `CartesianTarget/Induction.v` | written | C4's `Induction.v` |
| `CartesianTarget/Examples.v` | written | C4's `Examples.v`; Angiuli et al., MSCS 2021, §2.14 (pp. 451–452), §2.16 (pp. 453–455) |
| `CartesianTarget/TypingLaws.v` | written | `Typing.v`'s premises; composition laws of `SubstLaws.v` and `SyntaxLaws.v`, rule Clos of the σ-calculus (Abadi et al., JFP 1991, authors' version, §3.1, p. 11) |
| `CartesianTarget/CofStability.v` | written | C4's `CofStability.v`; Angiuli et al., MSCS 2021, §2.4 (p. 439) |
| `CartesianTarget/DimStability.v` | written | C4's `DimStability.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `CartesianTarget/Renaming.v` | written | C4's `Renaming.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441); holds `EquivTyping.v`'s context presupposed (C1c's `Presupposition.v`) and two weakenings of equal types since 2026-11-13; holds `CtxConv.v`'s `in_ctx_wf` since 2026-11-13 |
| `CartesianTarget/Substitution.v` | written | C4's `Substitution.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441) |
| `CartesianTarget/DimConv.v` | written | C4's `DimConv.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4, equality reflection (pp. 439–440); Huber, arXiv 1607.04156v2, the observation before Remark 4.18 (p. 23) |
| `CartesianTarget/Inversion.v` | written | C4's `Inversion.v` |
| `CartesianTarget/EquivTyping.v` | written | `LibCubical/EquivTypingRow.v` at C5's row of equal types of equivalences, since 2026-11-13, which proves its lemmas; its context presupposed and weakenings moved to `Renaming.v`; C4's `EquivTyping.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443) |
| `CartesianTarget/RowEquivTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C5's single substitution, contractible types, homotopy fibers and equivalences, and the rules and lemmas for `LibCubical/EquivTypingRow.v` |
| `CartesianTarget/KanSystems.v` | written | `LibCubical/KanSystemsRow.v` at C5's row of typing, since 2026-11-13, whose lemmas are `LibCubical/KanSystems.v`'s; C4's `KanSystems.v`; at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it |
| `CartesianTarget/KanTyping.v` | written | `LibCubical/KanTypingRow.v` at C5's row of the typing of compositions, since 2026-11-13, whose lemmas are `LibCubical/KanTyping.v`'s; C4's `KanTyping.v`; the paper's convention (§2.5, p. 441) types both sides of the equation, `Typing.v`'s rule its left side only |
| `CartesianTarget/RowKanTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowCtxConv.v` with C1a-Conj's substitutions of cofibrations and entailed unifiers, C5's substitutions of dimensions, and the rules and lemmas for `LibCubical/KanTypingRow.v` |
| `CartesianTarget/CtxConv.v` | written | `LibCubical/CtxConvRow.v`'s `Make` and `MakeLe` at C5's row of the instances of judgments by a unifier, since 2026-11-13, whose lemmas are `LibCubical/UnifierInst.v`'s; its lemma `in_ctx_wf` moved to `Renaming.v`; C4's `CtxConv.v`; Angiuli et al., MSCS 2021, §2.4 (p. 439) |
| `CartesianTarget/RowCtxConv.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C1a-Conj's entailed unifiers and least cofibrations, C5's substitutions of term variables, and the rules and lemmas for `LibCubical/CtxConvRow.v`; the row of `RowEquivTyping.v` since 2026-11-13 |
| `CartesianTarget/TypingInversion.v` | written | C4's `TypingInversion.v` |
| `CartesianTarget/FillTyping.v` | written | `LibCubical/FillTypingRow.v`'s `Make` at C5's row of filling and coercion, since 2026-11-13, whose proofs were `LibCubical/FillTyping.v`'s from 2026-11-02; C4's `FillTyping.v` |
| `CartesianTarget/RowFillTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowKanTyping.v` with C1a's shift of a dimension, C5's filling, coercion and premises of `com`, and the rules and lemmas for `LibCubical/FillTypingRow.v` |
| `CartesianTarget/Functionality.v` | written | C4's `Functionality.v`, with the cases of C5's new rules; Angiuli et al., MSCS 2021, §2.5, the functionality principles (p. 441), for every variable at once, and §2.6 (p. 441) |
| `CartesianTarget/ComPathTyping.v` | written | C4's `ComPathTyping.v`; its proofs are LibCubical's, by the functor of `LibCubical/ComPathTypingRow.v` at `RowComPathTyping.v` since 2026-11-13 (`LibCubical/ComPathTyping.v`'s before) |
| `CartesianTarget/ComPiSigmaSteps.v` | written | C4's `ComPiSigmaSteps.v`; its proofs are LibCubical's, by the functor of `LibCubical/ComPiSigmaStepsRow.v` at `RowComPiSigmaSteps.v` |
| `CartesianTarget/ComPiSigmaTyping.v` | written | C4's `ComPiSigmaTyping.v`; its proofs are LibCubical's, by the functor of `LibCubical/ComPiSigmaTypingRow.v` at `RowComPiSigmaTyping.v` since 2026-11-13 (`LibCubical/ComPiSigmaTyping.v`'s from 2026-11-02) |
| `CartesianTarget/FiberTyping.v` | written | C4's `FiberTyping.v`; its proofs are LibCubical's, by the functor of `LibCubical/FiberTypingRow.v` at `RowFiberTyping.v` since 2026-11-13, which also proves the laws of syntax the file proved before |
| `CartesianTarget/RowFiberTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowIsEquivTyping.v` with C5's `contr_extend` and `glue_to_fiber`, their definitions, computations of substitution and dimension shift, and the laws, rules and lemmas of C5's judgments, for `LibCubical/FiberTypingRow.v` |
| `CartesianTarget/WeakGlueTyping.v` | written | C4's `WeakGlueTyping.v`; its proofs are LibCubical's, by the functor of `LibCubical/WeakGlueTypingRow.v` at `RowWeakGlueTyping.v` since 2026-11-13, which also proves the two laws of syntax the file proved before (`papp_shift_plam` in C4's form, with a premise C2's and C3's lacked) |
| `CartesianTarget/RowWeakGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowFiberTyping.v` with C5's `wglue`, its definition, computations of dimension substitution and shift, and the laws, rules and lemmas of C5's judgments, for `LibCubical/WeakGlueTypingRow.v` |
| `CartesianTarget/IdentitySquare.v` | written | C4's `IdentitySquare.v`; the proofs are `LibCubical/IdentitySquare.v`'s; holds `IsEquivTyping.v`'s three laws of `is_equiv` under single substitution since 2026-11-13; held `IdentityTyping.v`'s `fibX`, `fiberTy`, the laws its row takes and the four laws of the identity equivalence's types from 2026-11-13 until they moved to `LibCubical/IdentityFiber.v`, taken by `IdentityFiber.v`, the same day; its `ty_subst1_shift` moved to `LibCubical/TermSubst.v`, taken by `SubstLaws.v`, on 2026-11-13 |
| `CartesianTarget/GlueTyping.v` | written | `LibCubical/GlueTypingRow.v` at C5's row of the typing of Glue, since 2026-11-13, whose lemmas were `LibCubical/GlueTyping.v`'s, but `glue_inv`, until it was folded into the functor on 2026-11-13; C4's `GlueTyping.v` |
| `CartesianTarget/ComGlueTyping.v` | written | C4's `ComGlueTyping.v`; its proofs are LibCubical's, by the functor of `LibCubical/ComGlueTypingRow.v` at `RowComGlueTyping.v` since 2026-11-13 (`LibCubical/ComGlueTyping.v`'s from 2026-11-02) |
| `CartesianTarget/RowComGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowWeakGlueTyping.v` with C5's `icom_glue` and `com_glue`, their definitions, the computations of substitution of one dimension at Glue types and `unglue`, and the laws, rules and lemmas of C5's judgments, for `LibCubical/ComGlueTypingRow.v` |
| `CartesianTarget/RowComPiSigmaTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComGlueTyping.v` with C5's computations of substitution of one dimension at Π and Σ types and their terms, the definitions of `com_sigma` and `com_pi`, and the laws, rules and lemmas of C5's judgments, for `LibCubical/ComPiSigmaTypingRow.v` |
| `CartesianTarget/RowComPathTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPiSigmaTyping.v` with C5's `com_path` and its parts, their definitions and computations under substitution of dimensions, and the laws, rules and lemmas of C5's judgments, for `LibCubical/ComPathTypingRow.v` |
| `CartesianTarget/RowComPiSigmaSteps.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPathTyping.v` with C5's computations of substitution of terms through `com`, application, variables and `abort`, and the laws, rules and lemmas of C5's judgments, for `LibCubical/ComPiSigmaStepsRow.v` |
| `CartesianTarget/IdentityTyping.v` | written | C4's `IdentityTyping.v`; the proofs were `LibCubical/IdentityTyping.v`'s until 2026-11-13; since then `LibCubical/IdentityTypingRow.v` at C5's row of the typing of the fibers of the identity, which proves its lemmas, its `fibX`, `fiberTy`, the laws its row takes and `IdentityEquivTyping.v`'s four laws of the identity equivalence's types moved to `IdentitySquare.v` |
| `CartesianTarget/IdentityEquivTyping.v` | written | `LibCubical/IdentityEquivTypingRow.v` at C5's row of the typing of the identity equivalence, since 2026-11-13, which proves its lemmas; its four laws of the identity equivalence's types moved to `IdentityTyping.v`; C4's `IdentityEquivTyping.v`; the proofs are `LibCubical/IdentityEquivTyping.v`'s |
| `CartesianTarget/RowIdentityTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C5's row of the typing of the fibers of the identity, with the identity function, the centre and the contraction, and the rules, laws and lemmas for `LibCubical/IdentityTypingRow.v` |
| `CartesianTarget/RowIdentityEquivTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C5's row of the typing of Glue with its identity equivalence and `is_equiv`, and the rules and lemmas for `LibCubical/IdentityEquivTypingRow.v` |
| `CartesianTarget/IsEquivTyping.v` | written | `LibCubical/IsEquivTypingRow.v` at C5's row of the typing of `is_equiv`, since 2026-11-13, which proves its lemmas; its three laws of `is_equiv` under single substitution moved to `IdentitySquare.v`; C4's `IsEquivTyping.v`; the proofs are `LibCubical/IsEquivTyping.v`'s |
| `CartesianTarget/RowIsEquivTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C5's row of the typing of the identity equivalence with its universes, and the rules and lemmas for `LibCubical/IsEquivTypingRow.v` |
| `CartesianTarget/CircleTyping.v` | written | C4's `CircleTyping.v`; the proofs of the right sides are `LibCubical/CircleTyping.v`'s |
| `CartesianTarget/ComUTyping.v` | written | C4's `ComUTyping.v`; the proofs are `LibCubical/ComUTyping.v`'s |
| `CartesianTarget/CodeInversion.v` | written | C4's `CodeInversion.v` |
| `CartesianTarget/NatrecTyping.v` | written | written for C5's rule `E_natrec_succ`; the form of the inversions is C3's `TypingInversion.v` |
| `CartesianTarget/SumTyping.v` | written | written for C5's rules `E_sumrec_inl` and `E_sumrec_inr`; the form follows `NatrecTyping.v` |
| `CartesianTarget/ScontrData.v` | written | Angiuli et al., MSCS 2021, §2.16 (p. 454) |
| `CartesianTarget/ScontrLine.v` | written | Angiuli et al., MSCS 2021, §2.16 (p. 454) |
| `CartesianTarget/ScontrIdentity.v` | written | Angiuli et al., MSCS 2021, §2.16 (p. 454) |
| `CartesianTarget/ScontrTyping.v` | written | Angiuli et al., MSCS 2021, §2.16 (p. 454) |
| `CartesianTarget/TransportTyping.v` | written | Angiuli et al., MSCS 2021, §2.16 (p. 454) |
| `CartesianTarget/ElimEqTyping.v` | written | C5's rules `E_natrec`, `E_sumrec` and `E_idJ`; the form follows C4's `Presupposition.v` |
| `CartesianTarget/Presupposition.v` | written | C4's `Presupposition.v` |
| `CartesianTarget/Reduction.v` | written | C4's `Reduction.v`; Huber, arXiv 1607.04156v2, §2 (pp. 2–4), its path types dependent over the dimension, where Huber's `Path` is not; Angiuli et al., MSCS 2021, §§2.12, 2.14, 2.16 |
| `CartesianTarget/SubjectReduction.v` | written | C4's `SubjectReduction.v`; Huber, arXiv 1607.04156v2, §2 (p. 2) |
| `CartesianTarget/Determinism.v` | written | C4's `SubjectReduction.v`; Huber, arXiv 1607.04156v2, §2 (p. 2) |
| `CartesianTarget/Shapes.v` | written | C4's `Shapes.v` |
| `CartesianTarget/ConstSystems.v` | written | C4's `ConstSystems.v` |
| `CartesianTarget/NormalForms.v` | written | C4's `NormalForms.v` |
| `CartesianTarget/NormalExamples.v` | written | C4's `NormalForms.v` |
| `CartesianTarget/Domain.v` | written | C4's `Domain.v`; readings of sums and identity types |
| `CartesianTarget/FuelOrder.v` | written | C4's `FuelOrder.v`; the order on readings, with sums and identity types, and over clauses |
| `CartesianTarget/Fuel.v` | written | C4's `Fuel.v`; monotonicity in the fuel, with the new types |
| `CartesianTarget/FuelLaws.v` | written | C4's `Fuel.v`; its components, the environment of a context, the normalization function and the search |
| `CartesianTarget/ReadingReq.v` | written | C4's `ReadingReq.v`; the readings of sums and identity types |
| `CartesianTarget/ReadingLaws.v` | written | C4's `ReadingLaws.v`; the readings of sums and identity types; since 2026-11-13 `vunglue_at_env`, moved from `Computations.v` |
| `CartesianTarget/RenLaws.v` | written | C4's `RenLaws.v`; the compositions over clauses and the readings of sums and identity types |
| `CartesianTarget/EvalRen.v` | written | C4's `EvalRen.v`; Abel, habilitation thesis, §3.2 (p. 21), which renames nothing; the new types and eliminators |
| `CartesianTarget/StageLaws.v` | written | C4's `StageLaws.v`; the readings of injections and of elements of identity types, the stuck compositions over clauses |
| `CartesianTarget/EvalStageExt.v` | written | C4's `EvalStageExt.v`; the new types and eliminators |
| `CartesianTarget/EvalStage.v` | written | C4's `EvalStage.v`; the new types and eliminators |
| `CartesianTarget/Similarity.v` | written | C4's `Similarity.v`; the readings of injections and of elements of identity types |
| `CartesianTarget/EvalSimilar.v` | written | C4's `EvalSimilar.v`; the new types and eliminators |
| `CartesianTarget/SubstOrder.v` | written | C4's `SubstOrder.v`; the readings of injections and of elements of identity types |
| `CartesianTarget/SubstOrderLaws.v` | written | C4's `SubstOrderLaws.v`; stuck compositions over clauses and the new components |
| `CartesianTarget/EvalSubstOrder.v` | written | C4's `EvalSubstOrder.v`; the new types and eliminators |
| `CartesianTarget/SubstOrderSup.v` | written | C4's `SubstOrderSup.v`; the readings of injections and of elements of identity types, stuck compositions over clauses and the new components |
| `CartesianTarget/EvalSubstSup.v` | written | C4's `EvalSubstSup.v`; the new types and eliminators, as in `EvalSubstOrder.v` |
| `CartesianTarget/LiftOrder.v` | written | C4's `LiftOrder.v`; the readings of injections and of elements of identity types, stuck compositions over clauses and the new components |
| `CartesianTarget/LiftFuel.v` | written | C4's `LiftFuel.v`; the new types and eliminators from C5's `Fuel.v`, with a neutral's type the same or its lift |
| `CartesianTarget/LiftReadback.v` | written | C4's `LiftReadback.v`; the new codes |
| `CartesianTarget/ReadingOrder.v` | written | no source: the laws of an order on C5's readings, stated once; `clauses_forall_le`, `clauses_forall_gap` and `vidcof_le` moved from `FuelOrder.v` |
| `CartesianTarget/Computations.v` | written | C4's `Computations.v`, kept over C5's readings; since 2026-11-13 `LibCubical/ComputationsRow.v` at C5's row of the computations, which gives its definitions and lemmas, its `vunglue_at_env` moved to `ReadingLaws.v` |
| `CartesianTarget/RowComputations.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C5's row of the computations of normalization by evaluation, with C1a's stages, C5's readings, evaluation and readback, and the laws for `LibCubical/ComputationsRow.v` |
| `CartesianTarget/NbePerS1.v` | written | C4's `NbePerS1.v`; C1a-Conj's cofibrations |
| `CartesianTarget/NbeKanClause.v` | written | C4's `NbeKanClause.v`; C1a-Conj's cofibrations |
| `CartesianTarget/NbePer.v` | written | C4's `NbePer.v`; clauses at nat, empty, unit, sums and identity types (decisions.md, 2026-11-08) |
| `CartesianTarget/NbeRelations.v` | written | split from C5's `NbePer.v`, whose row gives its sources |
| `CartesianTarget/NbePerLevels.v` | written | C4's `NbePerLevels.v` |
| `CartesianTarget/NbePerHead.v` | written | C4's `NbePerIrrel.v`, its first sections |
| `CartesianTarget/NbePerIrrel.v` | written | C4's `NbePerIrrel.v`, and through it McTT `per_univ_elem_right_irrel` at `2643df3` (MIT); the new types' cases |
| `CartesianTarget/NbeRegular.v` | written | C4's `NbeRegular.v`; the new eliminators' clauses of `fuel_mono` and `eval_vrel` |
| `CartesianTarget/NbeS1Laws.v` | written | C4's `NbeS1Laws.v`; C1a-Conj's cofibrations |
| `CartesianTarget/NbePerUnfold.v` | written | C4's `NbePerUnfold.v` |
| `CartesianTarget/NbeRegularRead.v` | written | C4's `NbeRegularRead.v` |
| `CartesianTarget/NbeExtReadings.v` | written | C4's `NbeExtReadings.v`; the relations at the new types |
| `CartesianTarget/NbeExtSumId.v` | written | no source for the clauses at sums and identity types; `cresp`, `cext` from C4's `NbePerExt.v` |
| `CartesianTarget/NbeSimClo.v` | written | C4's `NbeSimClo.v`; the parts of sums and identity types |
| `CartesianTarget/NbeSumIdLaws.v` | written | no source for the clauses at sums and identity types; `per`, `per_releq` from C4's `NbePerSym.v` |
| `CartesianTarget/NbePerExt.v` | written | C4's `NbePerExt.v`; the new types' cases |
| `CartesianTarget/NbePerSym.v` | written | C4's `NbePerSym.v`, and through it McTT `per_univ_elem_sym` at `2643df3` (MIT); the new types' cases |
| `CartesianTarget/NbePerTrans.v` | written | C4's `NbePerTrans.v` |
| `CartesianTarget/NbePerTransitivity.v` | written | C4's `NbePerTransitivity.v`, and through it McTT `per_univ_elem_trans` at `2643df3` (MIT); the new types' cases |
| `CartesianTarget/NbePerLaws.v` | written | C4's `NbePerLaws.v` |
| `CartesianTarget/NbeCofReadings.v` | written | C4's `NbeCofReadings.v` |
| `CartesianTarget/NbeCofS1.v` | written | C4's `NbeCofS1.v` |
| `CartesianTarget/NbeSimNe.v` | written | C4's `NbeSimNe.v` |
| `CartesianTarget/NbeSbComp.v` | written | C4's `NbeSbComp.v` |
| `CartesianTarget/NbeSbClo.v` | written | C4's `NbeSbClo.v` |
| `CartesianTarget/NbeAgree.v` | written | C4's `NbeAgree.v` |
| `CartesianTarget/NbeBeta.v` | written | C4's `NbeBeta.v` |
| `CartesianTarget/NbeLiftReadings.v` | written | C4's `NbeLiftReadings.v` |
| `CartesianTarget/NbeSimDir.v` | written | C4's `NbeSimDir.v` |
| `CartesianTarget/NbeSimS1.v` | written | C4's `NbeSimS1.v` |
| `CartesianTarget/NbeReflect.v` | written | C4's `NbeReflect.v` |
| `CartesianTarget/NbeSbRead.v` | written | C4's `NbeSbRead.v`; the new readings' cases |
| `CartesianTarget/NbeCtx.v` | written | C4's `NbeCtx.v` |
| `CartesianTarget/NbeShiftLaws.v` | written | C4's `NbeShiftLaws.v` |
| `CartesianTarget/NbeS1Agree.v` | written | C4's `NbeS1Agree.v` |
| `CartesianTarget/NbeSbS1.v` | written | C4's `NbeSbS1.v` |
| `CartesianTarget/NbeRbPath.v` | written | C4's `NbeRbPath.v` |
| `CartesianTarget/NbeRbS1.v` | written | C4's `NbeRbS1.v` |
| `CartesianTarget/NbeNePath.v` | written | C4's `NbeNePath.v` |
| `CartesianTarget/NbeRenLaws.v` | written | C4's `NbeRenLaws.v` |
| `CartesianTarget/NbeCofSumId.v` | written | C5's `NbeExtSumId.v` and `NbeExtReadings.v`, with cofinal equivalence |
| `CartesianTarget/NbePerCof.v` | written | C4's `NbePerCof.v`; the cases of C5's new types after C5's `NbePerExt.v` |
| `CartesianTarget/NbeCofLevels.v` | written | C4's `NbeCofLevels.v` |
| `CartesianTarget/NbeKanStages.v` | written | C4's `NbeKanStages.v` |
| `CartesianTarget/NbeShiftNat.v` | written | C4's `NbeShiftNat.v` |
| `CartesianTarget/NbeShiftSumId.v` | written | C4's `NbeShiftLaws.v`; C1a's `StageDecisions.v`, over C1a-Conj's cofibrations |
| `CartesianTarget/NbePerShift.v` | written | C4's `NbePerShift.v`, with the cases of C5's new types |
| `CartesianTarget/NbeElUniv.v` | written | C4's `NbeElUniv.v` |
| `CartesianTarget/NbeRenSumId.v` | written | C4's `NbeRenLaws.v` |
| `CartesianTarget/NbePerRen.v` | written | C4's `NbePerRen.v`, with the cases of C5's new types |
| `CartesianTarget/NbeSubst.v` | written | C4's `NbeSubst.v` |
| `CartesianTarget/NbeNePair.v` | written | C4's `NbeNePair.v` |
| `CartesianTarget/NbeNeApp.v` | written | C4's `NbeNeApp.v` |
| `CartesianTarget/NbeShiftCodes.v` | written | C4's `NbeShiftCodes.v` |
| `CartesianTarget/NbeReflectBool.v` | written | C4's `NbeReflectBool.v` |
| `CartesianTarget/NbeReflectS1.v` | written | C4's `NbeReflectS1.v` |
| `CartesianTarget/DomainCom.v` | written | C4's `Domain.v`; compositions read as normal forms, with systems over the clauses of C5's `NormalForms.v` |
| `CartesianTarget/Abstraction.v` | written | C4's `Abstraction.v`, with the parts of sums and identity types |
| `CartesianTarget/Evaluation.v` | written | C4's `Evaluation.v`; the equations of C5's `Typing.v` for the new types; Angiuli et al., MSCS 2021, §2.14 (pp. 451–452), §2.16 (pp. 453–455) |
| `CartesianTarget/EvalExamples.v` | written | C4's `EvalExamples.v`, at C5's new types |
| `CartesianTarget/NbePerMove.v` | written | C4's `NbePerMove.v`; the cases of the natural numbers, the empty and unit types, sums and identity types |
| `CartesianTarget/NbeSimSumId.v` | written | C4's `NbeSimS1.v` and `NbeSimDir.v` at `bool`; the heads and parts of sums and identity types |
| `CartesianTarget/NbePerSim.v` | written | C4's `NbePerSim.v` |
| `CartesianTarget/NbeSimLevels.v` | written | C4's `NbeSimLevels.v` |
| `CartesianTarget/NbeSubstWk.v` | written | C4's `NbeSubstWk.v` |
| `CartesianTarget/NbeUnatStages.v` | written | C4's `NbeUnatStages.v` |
| `CartesianTarget/NbeReflectU.v` | written | C4's `NbeReflectU.v` |
| `CartesianTarget/NbeReflectUnfold.v` | written | C4's `NbeReflectUnfold.v` |
| `CartesianTarget/NbeRbPi.v` | written | C4's `NbeRbPi.v`; C5's `nterm` |
| `CartesianTarget/NbeRbEl.v` | written | C4's `NbeRbEl.v` |
| `CartesianTarget/NbeRbGlue.v` | written | C4's `NbeRbGlue.v`, over C1a-Conj's clauses |
| `CartesianTarget/NbeSigmaRel.v` | written | C4's `NbeSigmaRel.v` |
| `CartesianTarget/NbePerSelf.v` | written | C4's `NbePerSelf.v` |
| `CartesianTarget/NbeCanon.v` | written | C4's `NbeCanon.v` |
| `CartesianTarget/NbeElCof.v` | written | C4's `NbeElCof.v` |
| `CartesianTarget/NbeRbSigma.v` | written | C4's `NbeRbSigma.v` |
| `CartesianTarget/NbeReflectPi.v` | written | C4's `NbeReflectPi.v`; C5's `nterm` |
| `CartesianTarget/NbeReflectPath.v` | written | C4's `NbeReflectPath.v`; C5's `nterm` |
| `CartesianTarget/NbeReflectNe.v` | written | C4's `NbeReflectNe.v` |
| `CartesianTarget/NbePerLower.v` | written | C4's `NbePerLower.v`; with cases at C5's new types |
| `CartesianTarget/NbePathEnds.v` | written | C4's `NbePathEnds.v` |
| `CartesianTarget/NbeStat.v` | written | C4's `NbeStat.v` |
| `CartesianTarget/NbeSigmaClause.v` | written | C4's `NbeSigmaClause.v`; C5's `nterm` |
| `CartesianTarget/NbeDecode.v` | written | C4's `NbeDecode.v` |
| `CartesianTarget/NbeNeUnglue.v` | written | C4's `NbeNeUnglue.v`; over C1a-Conj's clauses |
| `CartesianTarget/NbeS1indBeta.v` | written | C4's `NbeS1indBeta.v`; deeper projections of C5's evaluation laws |
| `CartesianTarget/NbeGluePath.v` | written | C4's `NbeGluePath.v` |
| `CartesianTarget/NbeReflectGlue.v` | written | C4's `NbeReflectGlue.v`; C5's `nterm`, over C1a-Conj's clauses |
| `CartesianTarget/NbeSigmaSndAt.v` | written | C4's `NbeSigmaSndAt.v` |
| `CartesianTarget/NbeGlueGlue.v` | written | C4's `NbeGlueGlue.v` |
| `CartesianTarget/NbeReflectSigma.v` | written | C4's `NbeReflectSigma.v` |
| `CartesianTarget/NbeSigmaRen.v` | written | C4's `NbeSigmaRen.v` |
| `CartesianTarget/NbeSigmaGlueSnd.v` | written | C4's `NbeSigmaGlueSnd.v` |
| `CartesianTarget/NbeStatGlue.v` | written | C4's `NbeStatGlue.v`; C5's constructors of `teq_` |
| `CartesianTarget/NbeSigmaGlue.v` | written | C4's `NbeSigmaGlue.v` |
| `CartesianTarget/NbeStatPi.v` | written | C4's `NbeStatPi.v`; C5's constructors of `teq_` |
| `CartesianTarget/NbeReflectNat.v` | written | C4's `NbeReflectBool.v`, its statements at `bool`, at C5's `nat`, empty type and unit |
| `CartesianTarget/NbeStatNat.v` | written | C4's `NbeReflectBool.v` and `NbeStat.v`, at C5's `nat`, empty type and unit |
| `CartesianTarget/NbeSumRel.v` | written | C4's `NbeSigmaRel.v` and `NbeSigmaClause.v`, their inversions and clause at `Σ`, at C5's sums |
| `CartesianTarget/NbeReflectSum.v` | written | C4's `NbeReflectSigma.v`, its reflection at `Σ`, at C5's sums |
| `CartesianTarget/NbeRbSum.v` | written | C4's `NbeRbSigma.v`, its readback, definedness and type readback at `Σ`, at C5's sums |
| `CartesianTarget/NbeSumHead.v` | written | C4's `NbeSigmaGlue.v`, its gluing at `Σ`: the heads a computation glued at C5's sums reads |
| `CartesianTarget/NbeSumGlue.v` | written | C4's `NbeSigmaGlue.v`, its gluing at `Σ`, at C5's sums |
| `CartesianTarget/NbeStatSum.v` | written | C4's `NbeStatPi.v`, its motive at `Σ`, at C5's sums |
| `CartesianTarget/NbeIdRel.v` | written | this system's `NbeSumRel.v`, its inversions at sums, at C5's identity types |
| `CartesianTarget/NbeIdClause.v` | written | this system's `NbeSumRel.v`, its neutral clause at sums, at C5's identity types |
| `CartesianTarget/NbeReflectId.v` | written | this system's `NbeReflectSum.v`, its reflection at sums, at C5's identity types |
| `CartesianTarget/NbeRbId.v` | written | this system's `NbeRbSum.v`, its readback, definedness and type readback at sums, at C5's identity types |
| `CartesianTarget/NbeIdHead.v` | written | this system's `NbeSumHead.v`, the heads of a computation glued at a sum, at C5's identity types |
| `CartesianTarget/NbeIdGluePath.v` | written | this system's `NbeSumGlue.v`, its payloads of a computation glued at a sum, as the paths at C5's identity types |
| `CartesianTarget/NbeIdGlue.v` | written | this system's `NbeSumGlue.v`, gluing at a sum, at C5's identity types, with the clause of a pair's cofibration by gluing at the underlying type |
| `CartesianTarget/NbeStatId.v` | written | this system's `NbeStatSum.v`, the motive at sums, at C5's identity types |
| `CartesianTarget/NbeStatTeq.v` | written | C4's `NbeStatTeq.v`; C5's constructors of `teq_` |
| `CartesianTarget/NbeComStage.v` | written | C4's `NbeComStage.v`; C5's stuck compositions over clauses (`DomainCom.v`) |
| `CartesianTarget/NbeSemJudg.v` | written | C4's `NbeSemJudg.v`; hypotheses satisfied in C1a-Conj's semantics (`Semantics.v`) |
| `CartesianTarget/NbePerLeft.v` | written | C4's `NbePerLeft.v` |
| `CartesianTarget/NbeSbSumId.v` | written | this system's `NbeSimSumId.v`, at NbeSbClo.v's relation; C4's `NbeSbRead.v` at `bool` |
| `CartesianTarget/NbePerSb.v` | written | C4's `NbePerSb.v`; the laws at C5's new types from `NbeSbSumId.v` |
| `CartesianTarget/NbeSemForm.v` | written | C4's `NbeSemForm.v`; split hypotheses by C1a-Conj's semantics of a disjunction (`Semantics.v`) |
| `CartesianTarget/NbeSemEl.v` | written | C4's `NbeSemEl.v` |
| `CartesianTarget/NbeSbLevels.v` | written | C4's `NbeSbLevels.v`; C5's conjuncts of `eval_sub` and `eval_sup` |
| `CartesianTarget/NbeSat.v` | written | C1a's `InstanceLaws.v` (`sat`); C1a-Conj's `Semantics.v`, satisfaction and the soundness of entailment; C1a's `split_stage`; C1a's `Valuations.v` (`sat_dec`) |
| `CartesianTarget/NbeSbDir.v` | written | C4's `NbePerSb.v`, its laws in a direction, split as this system's `NbeSimDir.v` |
| `CartesianTarget/NbePerLiftLaws.v` | written | C4's `NbePerLift.v`, its laws and its case of `Σ`, at C5's new types |
| `CartesianTarget/NbePerLift.v` | written | C4's `NbePerLift.v`; C5's cases of `teq_` |
| `CartesianTarget/NbeSemMotive.v` | written | C4's `NbeSemMotive.v` |
| `CartesianTarget/NbeSemDsubst.v` | written | C4's `NbeSemDsubst.v` |
| `CartesianTarget/NbeCperStat.v` | written | C4's `NbeCperStat.v` |
| `CartesianTarget/NbeSemPi.v` | written | C4's `NbeSemPi.v`; hypotheses satisfied in C1a-Conj's semantics |
| `CartesianTarget/NbeSemPath.v` | written | C4's `NbeSemPath.v`; hypotheses satisfied in C1a-Conj's semantics |
| `CartesianTarget/NbeSemElLift.v` | written | C4's `NbeSemElLift.v` |
| `CartesianTarget/NbeAbsCong.v` | written | C4's `NbeAbsCong.v`, at C4's type formers |
| `CartesianTarget/NbeSemSigmaRel.v` | written | C4's `NbeSemSigmaRel.v` |
| `CartesianTarget/NbePlam.v` | written | C4's `NbePlam.v` |
| `CartesianTarget/NbeSemClift.v` | written | C4's `NbeSemClift.v` |
| `CartesianTarget/NbeNeIf.v` | written | C4's `NbeNeIf.v` |
| `CartesianTarget/NbeNeS1ind.v` | written | C4's `NbeNeS1ind.v` |
| `CartesianTarget/NbeSemSigma.v` | written | C4's `NbeSemSigma.v` |
| `CartesianTarget/NbeSemPathLam.v` | written | C4's `NbeSemPathLam.v`; hypotheses satisfied in C1a-Conj's semantics |
| `CartesianTarget/NbeNeIfStuck.v` | written | C4's `NbeNeIfStuck.v` |
| `CartesianTarget/NbeNeS1indStuck.v` | written | C4's `NbeNeS1indStuck.v` |
| `CartesianTarget/NbeSplit.v` | written | C4's `NbeSplit.v`; C1a-Conj's decision of entailment |
| `CartesianTarget/NbeUnglueCross.v` | written | C4's `NbeUnglueCross.v`; C1a-Conj's decision of entailment |
| `CartesianTarget/NbeSemComplete.v` | written | C4's `NbeSemComplete.v`; hypotheses satisfied in C1a-Conj's semantics |
| `CartesianTarget/NbeSemSplit.v` | written | C4's `NbeSemSplit.v`; hypotheses satisfied in C1a-Conj's semantics |
| `CartesianTarget/NbeSplitFun.v` | written | C4's `NbeSplitFun.v` |
| `CartesianTarget/NbeSemIfStage.v` | written | C4's `NbeSemIfStage.v` |
| `CartesianTarget/NbeGlueStages.v` | written | C4's `NbeGlueStages.v`; C1a-Conj's decision of entailment |
| `CartesianTarget/NbeSemS1.v` | written | C4's `NbeSemS1.v`; hypotheses satisfied in C1a-Conj's semantics |
| `CartesianTarget/CodeOrder.v` | written | C4's `ReadingOrder.v` |
| `CartesianTarget/NbeSemIf.v` | written | C4's `NbeSemIf.v` |
| `CartesianTarget/NbeSemS1indStage.v` | written | C4's `NbeSemS1indStage.v`; hypotheses satisfied in C1a-Conj's semantics |
| `CartesianTarget/NbeHcomS1ind.v` | written | C4's `NbeHcomS1ind.v` |
| `CartesianTarget/NbeSemCodes.v` | written | C4's `NbeSemCodes.v`; C1a-Conj's decision of entailment |
| `CartesianTarget/NbeComEl.v` | written | C4's `NbeComEl.v` |
| `CartesianTarget/NbeSemS1indNe.v` | written | C4's `NbeSemS1indNe.v`; hypotheses satisfied in C1a-Conj's semantics |
| `CartesianTarget/NbeS1indGlue.v` | written | C4's `NbeS1indGlue.v`; satisfaction decided by C1a-Conj's decision of entailment |
| `CartesianTarget/NbeSemElCodes.v` | written | C4's `NbeSemElCodes.v` |
| `CartesianTarget/NbeSemLiftCon.v` | written | C4's `NbeSemLiftCon.v` |
| `CartesianTarget/NbeSlotCof.v` | written | C4's `NbeSlotCof.v` |
| `CartesianTarget/NbeUrbCodes.v` | written | C4's `NbeUrbCodes.v` |
| `CartesianTarget/NbeStageCases.v` | written | C1a's `StageCases.v` |
| `CartesianTarget/NbeComRead.v` | written | C4's `NbeComRead.v` |
| `CartesianTarget/NbeGlueReadings.v` | written | C4's `NbeGlueReadings.v` |
| `CartesianTarget/NbeSemCodesPi.v` | written | C4's `NbeSemCodesPi.v` |
| `CartesianTarget/NbeSemS1indLoop.v` | written | C4's `NbeSemS1indLoop.v` |
| `CartesianTarget/NbeComBool.v` | written | C4's `NbeComBool.v` |
| `CartesianTarget/NbeGlueCodes.v` | written | C4's `NbeGlueCodes.v` |
| `CartesianTarget/NbeSemCodesPath.v` | written | C4's `NbeSemCodesPath.v` |
| `CartesianTarget/NbeSemS1ind.v` | written | C4's `NbeSemS1ind.v` |
| `CartesianTarget/NbeAbsKripke.v` | written | C4's `NbeAbsKripke.v` |
| `CartesianTarget/NbeSemComPrem.v` | written | C4's `NbeSemComPrem.v` |
| `CartesianTarget/NbeSemLiftCodes.v` | written | C4's `NbeSemLiftCodes.v` |
| `CartesianTarget/NbeAbsEquiv.v` | written | C4's `NbeAbsEquiv.v` |
| `CartesianTarget/NbeModelInstance.v` | written | LibCubical's `NbeModel.v`, `NbeKan.v`, `NbeKanBool.v`, `NbeKanU.v`, `NbeKanExt.v` and `NbeKanMove.v`, at C5's definitions and lemmas; the moves of `cper` and `cteq` to cofinally equivalent environments from C5's `NbeKanCof.v` |
| `CartesianTarget/NbeLower.v` | written | C4's `NbeLower.v` |
| `CartesianTarget/NbeSemComBool.v` | written | C4's `NbeSemComBool.v` |
| `CartesianTarget/NbeEquivLower.v` | written | C4's `NbeEquivLower.v` |
| `CartesianTarget/NbeKanGlueOn.v` | written | C4's `NbeKanGlueOn.v` |
| `CartesianTarget/NbeKanS1Read.v` | written | C4's `NbeKanS1Read.v` |
| `CartesianTarget/NbeKanFill.v` | written | C4's `NbeKanFill.v` |
| `CartesianTarget/NbeKanS1Coh.v` | written | C4's `NbeKanS1Coh.v` |
| `CartesianTarget/NbeSemGlueTy.v` | written | C4's `NbeSemGlueTy.v` |
| `CartesianTarget/NbeAbsCongSumId.v` | written | C5's `NbeAbsCong.v` |
| `CartesianTarget/NbeAbsMove.v` | written | C4's `NbeAbsMove.v` |
| `CartesianTarget/NbeCsemSubst.v` | written | C4's `NbeCsemSubst.v` |
| `CartesianTarget/NbeElPoints.v` | written | C4's `NbeElPoints.v` |
| `CartesianTarget/NbeGlueEval.v` | written | C4's `NbeGlueEval.v` |
| `CartesianTarget/NbeHeadAt.v` | written | C4's `NbeHeadAt.v` |
| `CartesianTarget/NbeKanPathLaws.v` | written | C4's `NbeKanPathLaws.v` |
| `CartesianTarget/NbeKanS1.v` | written | C4's `NbeKanS1.v` |
| `CartesianTarget/NbeKanSelf.v` | written | C4's `NbeKanSelf.v` |
| `CartesianTarget/NbeKanSigmaLaws.v` | written | C4's `NbeKanSigmaLaws.v` |
| `CartesianTarget/NbeAbsSlots.v` | written | C4's `NbeAbsSlots.v` |
| `CartesianTarget/NbeElAbs.v` | written | C4's `NbeElAbs.v` |
| `CartesianTarget/NbeEquivParts.v` | written | C4's `NbeEquivParts.v` |
| `CartesianTarget/NbeFillS1.v` | written | C4's `NbeFillS1.v` |
| `CartesianTarget/NbeFillS1End.v` | written | C4's `NbeFillS1End.v` |
| `CartesianTarget/NbeKanInst.v` | written | C4's `NbeKanInst.v` |
| `CartesianTarget/NbeKanPath.v` | written | C4's `NbeKanPath.v` |
| `CartesianTarget/NbeKanPiBody.v` | written | C4's `NbeKanPiBody.v` |
| `CartesianTarget/NbeKanPiLaws.v` | written | C4's `NbeKanPiLaws.v` |
| `CartesianTarget/NbeKanValid.v` | written | C4's `NbeKanValid.v` |
| `CartesianTarget/NbeKanValidDsubst.v` | written | C4's `NbeKanValidDsubst.v` |
| `CartesianTarget/NbeLineInstance.v` | written | C4's `NbeLineInstance.v`; LibCubical's `NbeKanRel.v`, at C5's instances and derivations |
| `CartesianTarget/NbeNeLayers.v` | written | C4's `NbeNeLayers.v` |
| `CartesianTarget/NbeSemCodesGlue.v` | written | C4's `NbeSemCodesGlue.v` |
| `CartesianTarget/NbeSemGlue.v` | written | C4's `NbeSemGlue.v` |
| `CartesianTarget/NbeSemUnglue.v` | written | C4's `NbeSemUnglue.v` |
| `CartesianTarget/NbeContrEq.v` | written | C4's `NbeContrEq.v` |
| `CartesianTarget/NbeFiberEq.v` | written | C4's `NbeFiberEq.v` |
| `CartesianTarget/NbeKanContr.v` | written | C4's `NbeKanContr.v` |
| `CartesianTarget/NbeKanFiber.v` | written | C4's `NbeKanFiber.v` |
| `CartesianTarget/NbeKanLine.v` | written | C4's `NbeKanLine.v` |
| `CartesianTarget/NbeKanLineGlue.v` | written | C4's `NbeKanLineGlue.v` |
| `CartesianTarget/NbeKanLinePi.v` | written | C4's `NbeKanLinePi.v` |
| `CartesianTarget/NbeKanPi.v` | written | C4's `NbeKanPi.v` |
| `CartesianTarget/NbeKanSigma.v` | written | C4's `NbeKanSigma.v` |
| `CartesianTarget/NbeKanUFun.v` | written | C4's `NbeKanUFun.v` |
| `CartesianTarget/NbeKanWglue.v` | written | C4's `NbeKanWglue.v` |
| `CartesianTarget/NbeKanWtube.v` | written | C4's `NbeKanWtube.v` |
| `CartesianTarget/NbeLineStage.v` | written | C4's `NbeLineStage.v` |
| `CartesianTarget/NbeReach.v` | written | C4's `NbeReach.v` |
| `CartesianTarget/NbeSemEquiv.v` | written | C4's `NbeSemEquiv.v` |
| `CartesianTarget/NbeValidSubst.v` | written | C4's `NbeValidSubst.v` |
| `CartesianTarget/NbeElPrem.v` | written | C4's `NbeElPrem.v` |
| `CartesianTarget/NbeEquivContr.v` | written | C4's `NbeEquivContr.v` |
| `CartesianTarget/NbeIsEquivEq.v` | written | C4's `NbeIsEquivEq.v` |
| `CartesianTarget/NbeKanGlueUng.v` | written | C4's `NbeKanGlueUng.v` |
| `CartesianTarget/NbeKanIcomAlign.v` | written | C4's `NbeKanIcomAlign.v` |
| `CartesianTarget/NbeKanIcomB.v` | written | C4's `NbeKanIcomB.v` |
| `CartesianTarget/NbeKanIcomPrem.v` | written | C4's `NbeKanIcomPrem.v` |
| `CartesianTarget/NbeKanWeak.v` | written | C4's `NbeKanWeak.v` |
| `CartesianTarget/NbeKanWhcom.v` | written | C4's `NbeKanWhcom.v` |
| `CartesianTarget/NbeKanAlignTube.v` | written | C4's `NbeKanAlignTube.v` |
| `CartesianTarget/NbeKanCof.v` | written | C4's `NbeKanCof.v` |
| `CartesianTarget/NbeKanEl.v` | written | C4's `NbeKanEl.v` |
| `CartesianTarget/NbeKanIcomContr.v` | written | C4's `NbeKanIcomContr.v` |
| `CartesianTarget/NbeKanIcomTube.v` | written | C4's `NbeKanIcomTube.v` |
| `CartesianTarget/NbeKanRightLayers.v` | written | C4's `NbeKanRightLayers.v` |
| `CartesianTarget/NbeKanUHyps.v` | written | C4's `NbeKanUHyps.v` |
| `CartesianTarget/NbeKanElLeft.v` | written | C4's `NbeKanElLeft.v` |
| `CartesianTarget/NbeKanIcomFib.v` | written | C4's `NbeKanIcomFib.v` |
| `CartesianTarget/NbeKanUCong.v` | written | C4's `NbeKanUCong.v` |
| `CartesianTarget/NbeKanIcomW.v` | written | C4's `NbeKanIcomW.v` |
| `CartesianTarget/NbeKanSb.v` | written | C4's `NbeKanSb.v` |
| `CartesianTarget/NbeKanSim.v` | written | C4's `NbeKanSim.v` |
| `CartesianTarget/NbeKanUniv.v` | written | C4's `NbeKanUniv.v` |
| `CartesianTarget/NbeKanIcomX.v` | written | C4's `NbeKanIcomX.v` |
| `CartesianTarget/NbeKanLineUniv.v` | written | C4's `NbeKanLineUniv.v` |
| `CartesianTarget/NbeKanSame.v` | written | C4's `NbeKanSame.v` |
| `CartesianTarget/NbeKanIcom.v` | written | C4's `NbeKanIcom.v` |
| `CartesianTarget/NbeKanAlign.v` | written | C4's `NbeKanAlign.v` |
| `CartesianTarget/NbeKanGlue.v` | written | C4's `NbeKanGlue.v` |
| `CartesianTarget/NbeKanIcomKan.v` | written | C4's `NbeKanIcomKan.v` |
| `CartesianTarget/NbeKanLineGlueOff.v` | written | C4's `NbeKanLineGlueOff.v` |
| `CartesianTarget/NbeKanLineConst.v` | written | C4's `NbeKanLineConst.v` |
| `CartesianTarget/NbeKanLineGlueAll.v` | written | C4's `NbeKanLineGlueAll.v` |
| `CartesianTarget/NbeComElNe.v` | written | C4's `NbeComElNe.v` |
| `CartesianTarget/NbeKanLeftSubst.v` | written | C4's `NbeKanLeftSubst.v` |
| `CartesianTarget/NbeKanRightRead.v` | written | C4's `NbeKanRightRead.v` |
| `CartesianTarget/NbeKanRightStages.v` | written | C4's `NbeKanRightStages.v` |
| `CartesianTarget/NbeKanElNeRR.v` | written | C4's `NbeKanElNeRR.v` |
| `CartesianTarget/NbeKanElNe.v` | written | C4's `NbeKanElNe.v` |
| `CartesianTarget/NbeKanLineEl.v` | written | C4's `NbeKanLineEl.v` |
| `CartesianTarget/NbeKanGlueClauses.v` | written | C4's `NbeKanGlueClauses.v` |
| `CartesianTarget/NbeKanUReduce.v` | written | C4's `NbeKanUReduce.v` |
| `CartesianTarget/NbeKanGlueParts.v` | written | C4's `NbeKanGlueParts.v` |
| `CartesianTarget/NbeKanGlueAny.v` | written | C4's `NbeKanGlueAny.v` |
| `CartesianTarget/NbeKanPiAny.v` | written | C4's `NbeKanPiAny.v` |
| `CartesianTarget/NbeKanValidParts.v` | written | C4's `NbeKanValidParts.v` |
| `CartesianTarget/NbeKanPathAny.v` | written | C4's `NbeKanPathAny.v` |
| `CartesianTarget/NbeKanSigmaAny.v` | written | C4's `NbeKanSigmaAny.v` |
| `CartesianTarget/NbeKanUnit.v` | written | C5's `NbeKanBool.v` and `NbeKanLine.v` |
| `CartesianTarget/NbeKanEmpty.v` | written | C5's `NbeComRead.v`, `NbeComBool.v`, `NbeSemComPrem.v` and `NbeKanBool.v` |
| `CartesianTarget/NbeComNat.v` | written | C5's `NbeComRead.v` |
| `CartesianTarget/NbeComNatWf.v` | written | C5's `NbeComNat.v`, whose stages it reads; the well-founded predecessors `nwf` are `NbeNwf.v`'s, new |
| `CartesianTarget/NbeNwf.v` | written | For C5's `NbeRelations.v`, whose relation at `nat` asks well-founded predecessors; C4 has no natural numbers, new |
| `CartesianTarget/NbeKanNat.v` | written | C5's `NbeComBool.v`, `NbeKanBool.v` and `NbeKanEmpty.v` |
| `CartesianTarget/NbeRcomNat.v` | written | C5's `NbeComStage.v` and `NbeComRead.v` |
| `CartesianTarget/NbeComSum.v` | written | C5's `NbeComEl.v` |
| `CartesianTarget/NbeKanPremRb.v` | written | C5's `NbeComElNe.v`, and its `NbeComElNeAgree.v`, whose lemmas move here |
| `CartesianTarget/NbeComSumNe.v` | written | C5's `NbeComElNe.v` |
| `CartesianTarget/NbeKanSumLaws.v` | written | C5's `NbeSemSigmaRel.v`, `NbeKanSigmaLaws.v` and `NbeComRead.v` |
| `CartesianTarget/NbeSumPart.v` | written | C5's `NbeElPrem.v` |
| `CartesianTarget/NbeSumPrem.v` | written | C5's `NbeElPrem.v` |
| `CartesianTarget/NbeSumPartLater.v` | written | C5's `NbeElPrem.v` |
| `CartesianTarget/NbeSumOut.v` | written | C5's `NbeKanElLeft.v` |
| `CartesianTarget/NbeSumOutPart.v` | written | C5's `NbeKanEl.v` |
| `CartesianTarget/NbeSumStab.v` | written | C5's `NbeKanSumLaws.v` |
| `CartesianTarget/NbeKanSumEnds.v` | written | C5's `NbeSumOut.v` and `NbeKanSelf.v` |
| `CartesianTarget/NbeKanSumInj.v` | written | C5's `NbeSumOutPart.v` and `NbeSumGlue.v` |
| `CartesianTarget/NbeKanSumNe.v` | written | C5's `NbeComSumNe.v`, `NbeKanPremRb.v` and `NbeKanSumEnds.v` |
| `CartesianTarget/NbeKanSum.v` | written | C5's `NbeKanLine.v` and `NbeKanSumNe.v` |
| `CartesianTarget/NbeKanSumAny.v` | written | C5's `NbeKanSigmaAny.v` |
| `CartesianTarget/NbeComId.v` | written | C5's `NbeComSum.v` |
| `CartesianTarget/NbeComIdNe.v` | written | C5's `NbeComSumNe.v` |
| `CartesianTarget/NbeKanIdLaws.v` | written | C5's `NbeKanSumLaws.v` |
| `CartesianTarget/NbeIdPart.v` | written | C5's `NbeSumPart.v` |
| `CartesianTarget/NbeIdPrem.v` | written | C5's `NbeSumPrem.v` |
| `CartesianTarget/NbeIdPartLater.v` | written | C5's `NbeSumPartLater.v` |
| `CartesianTarget/NbeIdOut.v` | written | C5's `NbeSumOut.v` |
| `CartesianTarget/NbeIdOutPart.v` | written | C5's `NbeSumOutPart.v` |
| `CartesianTarget/NbeIdLeft.v` | written | C5's `NbeSumStab.v` |
| `CartesianTarget/NbeIdLeftPath.v` | written | C5's `NbeIdGlue.v` |
| `CartesianTarget/NbeIdLeftBack.v` | written | C5's `NbeIdLeft.v` |
| `CartesianTarget/NbeIdStab.v` | written | C5's `NbeSumStab.v` |
| `CartesianTarget/NbeKanIdEnds.v` | written | C5's `NbeKanSumEnds.v` |
| `CartesianTarget/NbeKanIdPair.v` | written | C5's `NbeKanSumInj.v` |
| `CartesianTarget/NbeKanIdNe.v` | written | C5's `NbeKanSumNe.v` |
| `CartesianTarget/NbeKanId.v` | written | C5's `NbeKanSum.v` |
| `CartesianTarget/NbeKanIdAny.v` | written | C5's `NbeKanSumAny.v` |
| `CartesianTarget/NbeKanLineAll.v` | written | C4's `NbeKanLineAll.v` (CartesianUniverses), with the cases at unit, the empty type, `nat`, sums and identity types, new |
| `CartesianTarget/NbeKanLineEq.v` | written | C4's `NbeKanLineEq.v` (CartesianUniverses), with `line_split` over C1a-Conj's cofibrations, new |
| `CartesianTarget/NbeSemCom.v` | written | C4's `NbeSemCom.v` (CartesianUniverses), with NbeSat.v's `csat` for C1a's satisfaction |
| `CartesianTarget/NbeKanLineCong.v` | written | C4's `NbeKanLineCong.v` (CartesianUniverses), with the cases at C5's new types (`ckanv_nat`, `ckanv_empty`, `ckanv_unit`, `ckanv_sum`, `ckanv_id`) and the circle's, new |
| `CartesianTarget/NbeSemComTypes.v` | written | C4's `NbeSemComTypes.v` (CartesianUniverses) |
| `CartesianTarget/NbeSemComGlue.v` | written | C4's `NbeSemComGlue.v` (CartesianUniverses), with the hypothesis of `ckan_line_ckv` a premise |
| `CartesianTarget/NbeSemNat.v` | written | C5's `NbeSemForm.v`, `NbeSemCodes.v` and `NbeSemLiftCon.v` for `bool`; C4 has no natural numbers, empty type or unit, new |
| `CartesianTarget/NbeSemSum.v` | written | C5's `NbeSemForm.v` for `Σ` types and `bool`; C4 has no sums, new |
| `CartesianTarget/NbeSemCodesSum.v` | written | C5's `NbeUrbCodes.v`, `NbeSemCodesPi.v` and `NbeSemLiftCodes.v` for the codes of `Σ` types; C4 has no sums, new |
| `CartesianTarget/NbeSemId.v` | written | C5's `NbeSemPath.v` for path types, `NbeSemSum.v` for sums and `NbeKanIdPair.v` for pairs related at an identity type; C4 has no identity types, new |
| `CartesianTarget/NbeSemCodesId.v` | written | C5's `NbeSemCodesPath.v` for the codes of path types and `NbeSemCodesSum.v` for codes read under no binder; C4 has no identity types, new |
| `CartesianTarget/NbeSemEmptyrec.v` | written | C5's `NbeNeIfStuck.v`, `NbeSemIfStage.v` and `NbeSemIf.v` for `if` at a neutral scrutinee, with no branches; C4 has no empty type, new |
| `CartesianTarget/NbeSemSumrecInj.v` | written | C5's `NbeNeIf.v` for `if` at a constant scrutinee and `NbeBeta.v` and `NbeSemPi.v` for β; C4 has no sums, new |
| `CartesianTarget/NbeNeSumrec.v` | written | C5's `NbeNeIfStuck.v` for `if` at a neutral scrutinee and `NbeNePair.v` for the projections of a neutral at a type former; C4 has no sums, new |
| `CartesianTarget/NbeSemSumrecBranch.v` | written | C5's `NbeNeIf.v` (`cper_if_branch`) and `NbeSemIfStage.v` (`if_stage_const`) for `if` at a constant scrutinee; C4 has no sums, new |
| `CartesianTarget/NbeSumVar.v` | written | C5's `NbeSumRel.v`, its neutral clause at sums read at a reflection, and `NbeRbPi.v` (`creflect_rel`) for a reflection related to itself; C4 has no sums, new |
| `CartesianTarget/NbeSemSumrecNe.v` | written | C5's `NbeSemIfStage.v` (`if_branch_rb`, `if_stage_ne`) for `if` at a neutral scrutinee; C4 has no sums, new |
| `CartesianTarget/NbeSemSumrec.v` | written | C5's `NbeSemIf.v` (`csem_if`), the congruence of `if`; C4 has no sums, new |
| `CartesianTarget/NbeNeNatrec.v` | written | C5's `NbeSemEmptyrec.v`, the empty type's eliminator at a normal form, and `NbeNeSumrec.v` for branches read back under reflected variables; C4 has no natural numbers, new |
| `CartesianTarget/NbeNatrecStep.v` | written | C5's `NbeSemSumrecInj.v`, `rcof_sumrec_inj`, whose branch binds the payload where the step binds the predecessor and the recursive call; C4 has no natural numbers, new |
| `CartesianTarget/NbeSemNatrecNe.v` | written | C5's `NbeSemIfStage.v`, `if_branch_rb` and `if_stage_ne`, and `NbeSemSumrecNe.v`, `sumrec_branch_rb`, whose branches bind no variable or one where the step binds two; C4 has no natural numbers, new |
| `CartesianTarget/NbeSemNatrecStage.v` | written | C5's `NbeSemSumrecBranch.v`, `cper_sumrec_branch`, whose scrutinee reads an injection at every stage where `natrec`'s reads zero or a successor; C4 has no natural numbers, new |
| `CartesianTarget/NbeSemNatrec.v` | written | C5's `NbeSemSumrec.v` (`csem_sumrec`), the congruence of `sumrec`, whose scrutinee reads an injection or a neutral at each stage where `natrec`'s reads zero, a successor or a neutral; C4 has no natural numbers, new |
| `CartesianTarget/NbeSemNatrecComp.v` | written | C5's `NbeSemSumrecInj.v` (`csem_sumrec_inj`), the computation rules of `sumrec`, whose branch is related under the payload where `natrec`'s step is related under the predecessor and the recursive call; C4 has no natural numbers, new |
| `CartesianTarget/NbeNeIdJ.v` | written | C5's `NbeNeSumrec.v`, `sumrec` at a neutral scrutinee, whose branches read back under reflected variables where `idJ`'s motive reads back under the singleton's variable and its base case under the reflexive pair; C4 has no `idJ`, new |
| `CartesianTarget/NbeIdJPair.v` | written | C5's `NbeSemSumrecInj.v` (`rcof_sumrec_inj`), `sumrec` at a scrutinee reading an injection, whose branch binds the payload where `idJ_pair` binds the pair's path; C4 has no identity types, new |
| `CartesianTarget/NbeSemComNat.v` | written | C5's `NbeSemComBool.v` (`csem_com_bool_canon`), the equations of composition at `true` and `false`, whose readings at `nat` are `NbeKanNat.v`'s (`nat_rel_com`), with `rcom_nat` at successors the successor of `rcom_nat` at the predecessors; C4 has no natural numbers, new |
| `CartesianTarget/NbeSemComSum.v` | written | C5's `NbeSemComNat.v`, the equations of composition at `zero` and `succ`, and `NbeSemCom.v` (`csem_com_at`), the premises of composition at related substitutions; C4 has no sums, new |
| `CartesianTarget/NbeSumComInj.v` | written | C5's `NbeKanSumInj.v` (`sum_kan_inj`), two compositions at sums related through the composition at the part, and `NbeSumPrem.v`, the premises at the part; C4 has no sums, new |
| `CartesianTarget/NbeSemComId.v` | written | C5's `NbeSemComSum.v`, the equations of composition at injections; C4 has no identity types, new |
| `CartesianTarget/NbeIdComPair.v` | written | C5's `NbeSumComInj.v` (`lit_sum`), a composition at a sum against injections, with a pair's path for an injection's payload, and `NbeKanIdPair.v` (`id_kan_pair`) for the pairs' cofibrations; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuard.v` | written | C5's `NbeSemJudg.v`, the judgments, over substitutions whose head is guarded by a cofibration; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardEquiv.v` | written | C5's `NbeSemJudg.v`, the judgments' rules of equivalence, conversion and stronger hypotheses, over guarded substitutions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardPath.v` | written | C5's `NbeSemPath.v` and `NbeSemPathLam.v`, the rules of path types with path beta, abstraction's congruence and η, over guarded substitutions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardId.v` | written | C5's `NbeSemForm.v` (`csem_kripke`) and `NbeSemId.v`, the formation of identity types and identity pairs, over guarded substitutions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardSplit.v` | written | C5's `NbeSemSplit.v`, `NbeSemForm.v` and `CofStability.v`, the typing of a split and its readings, absurd hypotheses and a disjunction of hypotheses, over guarded substitutions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardSigma.v` | written | C5's `NbeSemSigma.v` (`csem_pair`), `NbeSemPi.v` (`csem_family_at`) and `NbeValidSubst.v` (`csem_ty_subst1_eq`), a family's instance at a guarded term and pairs at Σ types and the singleton, over guarded substitutions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardLine.v` | written | C5's `NbeKanLine.v` (`ckan_line`) and `NbeSemJudg.v` (`csem_ty_lvl`), lines Kan and equal at guarded substitutions, among them a family's instance at a guarded term, following `NbeSemGuardSigma.v`'s `cgsem_family_at`; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardCom.v` | written | C5's `NbeSemComPrem.v` (`com_tube_rel`, `com_adj_rel`) and `NbeSemCom.v` (`csem_com_prem`, `csem_com_at` and the rules of composition), with tube and base guarded, at a line Kan at guarded substitutions and, as corollaries, at one judged at the guarded context; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardTransport.v` | written | C5's `TransportTyping.v` (`has_ty_transport`), the typing of `transport` at a guarded path, over guarded substitutions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardDc.v` | written | C4's `NbeFundMotive.v` (`cv_eq`), guarded judgments at every substitution of dimensions, and C5's `TransportTyping.v` (`has_ty_idJ_pair`), the premises of its compositions over guarded substitutions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardSdata.v` | written | C5's `ScontrData.v`, the data of a pair, over guarded substitutions at every substitution of dimensions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardSgen.v` | written | C5's `ScontrLine.v`, `sgen_line`'s typing and equations, over guarded substitutions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardScontr.v` | written | C5's `ScontrIdentity.v`, `ScontrTyping.v` and `TransportTyping.v` (`scontr_path_at_cof`), `scontr_path`'s typing and constancy, over guarded substitutions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardIdJ.v` | written | C5's `TransportTyping.v` (`has_ty_idJ_pair`), `idJ_pair`'s typing, with `scontr_path` at every substitution of dimensions between two pairs' data, over guarded substitutions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardScontrCong.v` | written | C5's `NbeSemGuardSgen.v` and `NbeSemGuardScontr.v`, `sgen_line` and `scontr_path` congruent between two pairs' data, the tubes related by their readings case by case; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardUp.v` | written | C5's `NbeSemMotive.v` (`csub_per_up_l`), the lifted substitution under a computation, over guarded substitutions; C4 has no identity types, new |
| `CartesianTarget/NbeSemGuardWk.v` | written | C5's `NbeSemGuardDc.v` (`ckv_wk`), weakening under the guarded head, extended from Kan validity to judgments, and `cgsdata` of a pair's data with the head as its path; C4 has no identity types, new |
| `CartesianTarget/NbeSemIdJPair.v` | written | C5's `NbeSemSumrecInj.v` (`csem_sumrec_inj`), an eliminator's computation rule, and `NbeSemNatrecStage.v` (`cper_cnatrec_succ`), gluing at each stage; C4 has no identity types, new |
| `CartesianTarget/NbeIdPairRead.v` | written | C5's `NbeSemId.v` (`csem_idpair`), the identity type's clauses read off a related computation, and `NbeSemSumrecBranch.v` (`cper_sum_eta`), η at a reading; C4 has no identity types, new |
| `CartesianTarget/NbeSemIdJRead.v` | written | C5's `NbeSemIdJPair.v` (`idJ_pair_stage`), the guarded judgment taken at a stage, and `NbeSemSumrecBranch.v` (`sumrec_inj`), the motive's instance through η; C4 has no identity types, new |
| `CartesianTarget/NbeSemIdJStage.v` | written | C5's `NbeSemIdJPair.v` (`idJ_pair_stage`, `csem_idJ_pair`), gluing `J` at each stage, and `NbeSemSumrecBranch.v` (`sumrec_inj`), the case of an injection; C4 has no identity types, new |
| `CartesianTarget/NbeSemIdJRefl.v` | written | C5's `NbeSemId.v` (`csem_idpair`) and `NbeSemPathLam.v` (`csem_plam`), reflexivity, and `NbeSemGuardSigma.v` (`csem_singleton_fam`, `csem_wf_singleton`), the singleton; C4 has no identity types, new |
| `CartesianTarget/NbeIdJVar.v` | written | C5's `NbeSumVar.v` (`sum_var_part0`, `cper_sum_var`), the variables `vsumrec` reflects, and `NbeSemIdJRead.v` (`csem_motive_curry`), the pair of the identity type's components; C4 has no identity types, new |
| `CartesianTarget/NbeSemIdJNe.v` | written | C5's `NbeSemSumrecNe.v` (`sumrec_stage_ne`), the case of a neutral of `sumrec`'s congruence; C4 has no identity types, new |
| `CartesianTarget/NbeSemIdJ.v` | written | C5's `NbeSemSumrec.v` (`csem_sumrec`), the congruence of `sumrec`, whose scrutinee reads an injection or a neutral at each stage where `idJ`'s reads a pair or a neutral; C4 has no identity types, new |
| `CartesianTarget/NbeFundMotive.v` | written | C4's `NbeFundMotive.v`, with `ccode_coh`'s clauses at the codes of sums and identity types new |
| `CartesianTarget/NbeKanCoeEquivPair.v` | written | C4's `NbeKanCoeEquivPair.v` |
| `CartesianTarget/NbeKanCoeEquivRefl.v` | written | C4's `NbeKanCoeEquivRefl.v` |
| `CartesianTarget/NbeKanCoeEquivSnd.v` | written | C4's `NbeKanCoeEquivSnd.v` |
| `CartesianTarget/NbeKanCoeFun.v` | written | C4's `NbeKanCoeFun.v` |
| `CartesianTarget/NbeKanCoeIsEquiv.v` | written | C4's `NbeKanCoeIsEquiv.v` |
| `CartesianTarget/NbeKanCon.v` | written | C4's `NbeKanCon.v`, with the clauses at the codes of `nat`, the empty type and unit, and their predicates against every right side |
| `CartesianTarget/NbeKanIsEquiv.v` | written | C4's `NbeKanIsEquiv.v` |
| `CartesianTarget/NbeKanIsEquivFun.v` | written | C4's `NbeKanIsEquivFun.v` |
| `CartesianTarget/NbeKanIsEquivLine.v` | written | C4's `NbeKanIsEquivLine.v` |
| `CartesianTarget/NbeKanUEquiv.v` | written | C4's `NbeKanUEquiv.v` |
| `CartesianTarget/NbeKanUGlueOff.v` | written | C4's `NbeKanUGlueOff.v` |
| `CartesianTarget/NbeKanValidEquiv.v` | written | C4's `NbeKanValidEquiv.v` |
| `CartesianTarget/NbeSemIdEquiv.v` | written | C4's `NbeSemIdEquiv.v` |
| `CartesianTarget/NbeSemIdFiber.v` | written | C4's `NbeSemIdFiber.v` |
| `CartesianTarget/NbeSemIdSquare.v` | written | C4's `NbeSemIdSquare.v` |
| `CartesianTarget/NbeValidDeep.v` | written | C4's `NbeValidDeep.v`, with `cvt`'s clauses at sums and identity types |
| `CartesianTarget/NbeValidForm.v` | written | C4's `NbeValidForm.v` |
| `CartesianTarget/NbeKanValidAny.v` | written | C4's `NbeKanValidAny.v`, with the cases at sums and identity types |
| `CartesianTarget/NbeKanElAny.v` | written | C4's `NbeKanElAny.v`, with sums and identity types of decodings |
| `CartesianTarget/NbeKanCodePi.v` | written | C4's `NbeKanCodePi.v` |
| `CartesianTarget/NbeKanCodePath.v` | written | C4's `NbeKanCodePath.v` |
| `CartesianTarget/NbeKanCodeLift.v` | written | C4's `NbeKanCodeLift.v` |
| `CartesianTarget/NbeKanCodeGlue.v` | written | C4's `NbeKanCodeGlue.v` |
| `CartesianTarget/NbeKanCodeSumId.v` | written | C4's `NbeKanCodePi.v` and `NbeKanCodePath.v`; C4 has no sums or identity types, new |
| `CartesianTarget/NbeFundCodes.v` | written | C4's `NbeFundCodes.v` |
| `CartesianTarget/NbeFundEl.v` | written | C4's `NbeFundEl.v` |
| `CartesianTarget/NbeFundLift.v` | written | C4's `NbeFundLift.v` |
| `CartesianTarget/NbeFundGlue.v` | written | C4's `NbeFundGlue.v`, with the Kan clauses of `com_u`'s codes (`cuhyps_kan_all`) |
| `CartesianTarget/NbeFundTyEq.v` | written | C4's `NbeFundTyEq.v` |
| `CartesianTarget/NbeFundSumId.v` | written | C4's `NbeFundCodes.v`, `NbeFundEl.v`, `NbeFundLift.v` and `NbeFundTyEq.v` at booleans and Π types; C4 has no natural numbers, empty type, unit, sums or identity types, new |
| `CartesianTarget/NbeFundS1.v` | written | C4's `NbeFundS1.v` |
| `CartesianTarget/NbeFundNat.v` | written | C4's `NbeFundamental.v` at booleans and `NbeFundS1.v` at an eliminator's motive; C4 has no natural numbers, empty type or unit, new |
| `CartesianTarget/NbeFundSum.v` | written | C4's `NbeFundamental.v` at Σ types and composition at a Π type; C4 has no sums, new |
| `CartesianTarget/NbeFundId.v` | written | C4's `NbeFundamental.v` at path types and C5's `NbeSemS1indRhs.v`; C4 has no identity types, new |
| `CartesianTarget/NbeKanPair.v` | written | C5's `ckv` laws (`NbeKanValid.v`, `NbeKanValidDsubst.v`, `NbeValidSubst.v`, `NbeSemGuardDc.v`) and `ckanv` laws (`NbeKanLineCong.v`); new |
| `CartesianTarget/NbeFundamental.v` | written | C4's `NbeFundamental.v` |
| `CartesianTarget/NbeFundamentalEnv.v` | written | C4's `NbeFundamentalEnv.v` |
| `CartesianTarget/NbeCompleteness.v` | written | C4's `NbeCompleteness.v`, `nbe_complete`, `nbe_norm`, `nbe_complete_ty` and `nbe_norm_ty` |
| `CartesianTarget/NbeDistinct.v` | written | C4's `NbeDistinct.v`, at C5's five new type formers |
| `CartesianTarget/NfOf.v` | written | C4's `NfOf.v`, over C5's clauses, with the clauses of C5's new types after C5's `Evaluation.v` |
| `CartesianTarget/NfOfInvNe.v` | written | The neutral half of C4's `NfOfInv.v`, with the heads of C5's new types |
| `CartesianTarget/NfOfInv.v` | written | C4's `NfOfInv.v` but its neutral half, with the heads of C5's new types |
| `CartesianTarget/NfOfNbe.v` | written | C4's `NfOfNbe.v` |
| `CartesianTarget/NfOfCtx.v` | written | C4's `NfOfCtx.v`, its relation's cases by one tactic, with C5's new clauses |
| `CartesianTarget/NfOfRen.v` | written | C4's `NfOfRen.v`, its relation's cases by one tactic, with C5's new clauses |
| `CartesianTarget/NfOfClauses.v` | written | LibCubical's `SysFacesRow.v`, over C1a-Conj's clauses |
| `CartesianTarget/NfOfUniqueLaws.v` | written | C4's lemmas of `NfOfUnique.v` and `SysLaws.v`, with C5's identity types |
| `CartesianTarget/NfOfUnique.v` | written | C4's `NfOfUnique.v`, over C5's clauses, with the cases of C5's new clauses |
| `CartesianTarget/NbeS1indCom.v` | written | C4's `NbeS1indCom.v` |
| `CartesianTarget/NbeS1indComEnd.v` | written | C4's `NbeS1indComEnd.v` |
| `CartesianTarget/NbeS1indComTy.v` | written | C4's `NbeS1indComTy.v` |
| `CartesianTarget/NbeS1indCtx.v` | written | C4's `NbeS1indCtx.v` |
| `CartesianTarget/NbeS1indInst.v` | written | C4's `NbeS1indInst.v` |
| `CartesianTarget/NbeS1indLine.v` | written | C4's `NbeS1indLine.v` |
| `CartesianTarget/NbeS1indMove.v` | written | C4's `NbeS1indMove.v` |
| `CartesianTarget/NbeS1indRule.v` | written | C4's `NbeS1indRule.v` |
| `CartesianTarget/NbeS1indSelf.v` | written | C4's `NbeS1indSelf.v` |
| `CartesianTarget/NbeS1indSelfOn.v` | written | C4's `NbeS1indSelfOn.v` |
| `CartesianTarget/NbeS1indSelfSub.v` | written | C4's `NbeS1indSelfSub.v` |
| `CartesianTarget/NbeS1indSelfTube.v` | written | C4's `NbeS1indSelfTube.v` |
| `CartesianTarget/NbeS1indSide.v` | written | C4's `NbeS1indSide.v` |
| `CartesianTarget/NbeS1indSideTerm.v` | written | C4's `NbeS1indSideTerm.v` |
| `CartesianTarget/NbeS1indSides.v` | written | C4's `NbeS1indSides.v` |
| `CartesianTarget/NbeS1indStuck.v` | written | C4's `NbeS1indStuck.v` |
| `CartesianTarget/NbeS1indStuckInst.v` | written | C4's `NbeS1indStuckInst.v` |
| `CartesianTarget/NbeS1indStuckSrc.v` | written | C4's `NbeS1indStuckSrc.v` |
| `CartesianTarget/NbeS1indSub.v` | written | C4's `NbeS1indSub.v` |
| `CartesianTarget/NbeS1indTermCom.v` | written | C4's `NbeS1indTermCom.v` |
| `CartesianTarget/NbeS1indTermInst.v` | written | C4's `NbeS1indTermInst.v` |
| `CartesianTarget/NbeS1indTermLine.v` | written | C4's `NbeS1indTermLine.v` |
| `CartesianTarget/NbeS1indTermStuck.v` | written | C4's `NbeS1indTermStuck.v` |
| `CartesianTarget/NbeS1indTermSyntax.v` | written | C4's `NbeS1indTermSyntax.v` |
| `CartesianTarget/NbeS1indVar.v` | written | C4's `NbeS1indVar.v` |
| `CartesianTarget/NbeS1indVarRule.v` | written | C4's `NbeS1indVarRule.v` |
| `CartesianTarget/NbeSemFill.v` | written | C4's `NbeSemFill.v` |
| `CartesianTarget/NbeSemS1indComRule.v` | written | C4's `NbeSemS1indComRule.v` |
| `CartesianTarget/NbeSemS1indCong.v` | written | C4's `NbeSemS1indCong.v` |
| `CartesianTarget/NbeSemS1indNf.v` | written | C4's `NbeSemS1indNf.v` |
| `CartesianTarget/NbeSemS1indRhs.v` | written | C4's `NbeSemS1indRhs.v` |
| `CartesianTarget/GluingS1.v` | written | C4's `GluingS1.v` |
| `CartesianTarget/GluingS1Per.v` | written | C4's `GluingS1Per.v`, with `decide_agree` over C1a-Conj's cofibrations |
| `CartesianTarget/GluingReifyS1.v` | written | C4's `GluingReifyS1.v`, over the clauses of the canonical cofibration |
| `CartesianTarget/GluingTie.v` | written | C4's `GluingTie.v` |
| `CartesianTarget/GluingTieLaws.v` | written | C4's `GluingTieLaws.v` |
| `CartesianTarget/GluingTyRel.v` | written | C4's `GluingTyRel.v` |
| `CartesianTarget/GluingEquivNf.v` | written | C4's `GluingEquivNf.v` |
| `CartesianTarget/Gluing.v` | written | C4's `Gluing.v`, with clauses at C5's new types |
| `CartesianTarget/GluingClauses.v` | written | C4's `GluingClauses.v`, with the clauses at sums and identity types |
| `CartesianTarget/GluingInversion.v` | written | C4's `GluingInversion.v`, with the inversions at C5's new clauses |
| `CartesianTarget/GluingEnvStage.v` | written | C4's `GluingEnvStage.v` |
| `CartesianTarget/GluingTieEval.v` | written | C4's `GluingTieEval.v` |
| `CartesianTarget/GluingRenaming.v` | written | C4's `GluingRenaming.v` |
| `CartesianTarget/GluingConvParts.v` | written | C4's `GluingConvParts.v`, with C5's new clauses |
| `CartesianTarget/GluingClausesRen.v` | written | C4's `GluingClausesRen.v` |
| `CartesianTarget/GluingMove.v` | written | C4's `GluingMove.v` |
| `CartesianTarget/GluingComBase.v` | written | C4's `GluingComBase.v`, over C1a-Conj's cofibrations |
| `CartesianTarget/GluingReflectBase.v` | written | C4's `GluingReflectBase.v`, with the natural numbers, the empty type and unit |
| `CartesianTarget/GluingAgree.v` | written | C4's `GluingAgree.v` |
| `CartesianTarget/GluingAgreeGlue.v` | written | C4's `GluingAgreeGlue.v`, over C1a-Conj's cofibrations |
| `CartesianTarget/GluingAgreePair.v` | written | C4's `GluingAgreePair.v` |
| `CartesianTarget/GluingParts.v` | written | C4's `GluingParts.v`, with C5's new clauses |
| `CartesianTarget/GluingPairExt.v` | written | C4's `GluingPairExt.v` |
| `CartesianTarget/GluingPartsGlue.v` | written | C4's `GluingPartsGlue.v`, over the clauses of a cofibration's faces |
| `CartesianTarget/GluingPathGlueExt.v` | written | C4's `GluingPathGlueExt.v` |
| `CartesianTarget/GluingSumIdExt.v` | written | C4's `GluingPairExt.v`, for sums and identity types |
| `CartesianTarget/GluingExt.v` | written | C4's `GluingExt.v`, with C5's new clauses |
| `CartesianTarget/GluingFamilyMove.v` | written | C4's `GluingFamilyMove.v`, with C5's new clauses |
| `CartesianTarget/GluingTotal.v` | written | C4's `GluingTotal.v`, with C5's new clauses |
| `CartesianTarget/GluingLevels.v` | written | C4's `GluingLevels.v` |
| `CartesianTarget/GluingConv.v` | written | C4's `GluingConv.v`, with C5's new clauses |
| `CartesianTarget/GluingPartsStage.v` | written | C4's `GluingPartsStage.v` |
| `CartesianTarget/GluingAgreeParts.v` | written | C4's `GluingAgreeParts.v` |
| `CartesianTarget/GluingTieMove.v` | written | C4's `GluingTieMove.v` |
| `CartesianTarget/GluingAgreeSigma.v` | written | C4's `GluingAgreeSigma.v` |
| `CartesianTarget/GluingPairRen.v` | written | C4's `GluingPairRen.v` |
| `CartesianTarget/GluingSumIdRen.v` | written | C4's `GluingPairRen.v`, for sums and identity types |
| `CartesianTarget/GluingFamilyRen.v` | written | C4's `GluingFamilyRen.v`, with C5's new clauses |
| `CartesianTarget/GluingTeq.v` | written | C4's `GluingTeq.v`, with C5's new clauses |
| `CartesianTarget/GluingAgreeSum.v` | written | the case at Π of C4's `GluingAgreeFamily.v`, for sums |
| `CartesianTarget/GluingAgreeId.v` | written | the case at Π of C4's `GluingAgreeFamily.v`, for identity types |
| `CartesianTarget/GluingAgreeFamily.v` | written | C4's `GluingAgreeFamily.v`, with C5's new clauses |
| `CartesianTarget/GluingPartsElim.v` | written | C4's `GluingPartsElim.v` |
| `CartesianTarget/GluingEquivFun.v` | written | C4's `GluingEquivFun.v` |
| `CartesianTarget/GluingGlueStage.v` | written | C4's `GluingGlueStage.v`, over C1a-Conj's cofibrations |
| `CartesianTarget/GluingUnglue.v` | written | C4's `GluingUnglue.v`, over C1a-Conj's cofibrations |
| `CartesianTarget/GluingReflectEl.v` | written | C4's `GluingReflectEl.v` |
| `CartesianTarget/GluingReflectVar.v` | written | C4's `GluingReflectVar.v` |
| `CartesianTarget/GluingReflectPath.v` | written | C4's `GluingReflectPath.v` |
| `CartesianTarget/GluingTieGlue.v` | written | C4's `GluingTieGlue.v`, over C1a-Conj's cofibrations |
| `CartesianTarget/GluingReflectGlue.v` | written | C4's `GluingReflectGlue.v`, over C1a-Conj's cofibrations |
| `CartesianTarget/GluingReflectPi.v` | written | C4's `GluingReflectPi.v` |
| `CartesianTarget/GluingReflectSigma.v` | written | C4's `GluingReflectSigma.v` |
| `CartesianTarget/GluingReflectSum.v` | written | the case at Σ of C4's `GluingReflectSigma.v`, for sums |
| `CartesianTarget/GluingReflectId.v` | written | the case at Σ of C4's `GluingReflectSigma.v`, for identity types |
| `CartesianTarget/GluingReflect.v` | written | C4's `GluingReflect.v`, with the natural numbers, the empty type, unit, sums and identity types |
| `CartesianTarget/GluingEnvModel.v` | written | C4's `GluingEnvModel.v`, with `csat_le` and `csat_up` for C1a's `Instances.sat_le` and `sat_up` |
| `CartesianTarget/GluingEnv.v` | written | C4's `GluingEnv.v` |
| `CartesianTarget/GluingEnvExtend.v` | written | C4's `GluingEnvExtend.v` |
| `CartesianTarget/GluingSemantic.v` | written | C4's `GluingSemantic.v` |
| `CartesianTarget/GluingPiParts.v` | written | C4's `GluingPiParts.v` |
| `CartesianTarget/GluingBindAt.v` | written | C4's `GluingBindAt.v` |
| `CartesianTarget/GluingPiSigma.v` | written | C4's `GluingPiSigma.v` |
| `CartesianTarget/GluingS1Rules.v` | written | C4's `GluingS1Rules.v` |
| `CartesianTarget/GluingUniv.v` | written | C4's `GluingUniv.v` |
| `CartesianTarget/GluingCodeBind.v` | written | C4's `GluingCodeBind.v` |
| `CartesianTarget/GluingPathParts.v` | written | C4's `GluingPathParts.v` |
| `CartesianTarget/GluingPathRules.v` | written | C4's `GluingPathRules.v` |
| `CartesianTarget/GluingPiRules.v` | written | C4's `GluingPiRules.v` |
| `CartesianTarget/GluingWeaken.v` | written | C4's `GluingWeaken.v` |
| `CartesianTarget/GluingEquivTy.v` | written | C4's `GluingEquivTy.v` |
| `CartesianTarget/GluingGlueAt.v` | written | C4's `GluingGlueAt.v` |
| `CartesianTarget/GluingBranch.v` | written | C4's `GluingBranch.v` |
| `CartesianTarget/GluingBoolParts.v` | written | C4's `GluingBoolParts.v` |
| `CartesianTarget/GluingCof.v` | written | C4's `GluingCof.v`, with NbeSat.v's `csat_absurd` and `csat_split_stage` for C1a's stage lemmas |
| `CartesianTarget/GluingIf.v` | written | C4's `GluingIf.v` |
| `CartesianTarget/GluingSigmaRules.v` | written | C4's `GluingSigmaRules.v` |
| `CartesianTarget/GluingGlueGenv.v` | written | C4's `GluingGlueGenv.v` |
| `CartesianTarget/GluingComBool.v` | written | C4's `GluingComBool.v`, its stuck composition over the clauses of C1a-Conj's normal form for C4's faces |
| `CartesianTarget/GluingKan.v` | written | C4's `GluingKan.v` |
| `CartesianTarget/GluingGlueClosure.v` | written | C4's `GluingGlueClosure.v` |
| `CartesianTarget/GluingGlueForm.v` | written | C4's `GluingGlueForm.v` |
| `CartesianTarget/GluingGlueRules.v` | written | C4's `GluingGlueRules.v` |
| `CartesianTarget/GluingCodePath.v` | written | C4's `GluingCodePath.v` |
| `CartesianTarget/NfOfLift.v` | written | C4's `NfOfLift.v`, with the codes of C5's new types and systems over clauses |
| `CartesianTarget/GluingCodeLift.v` | written | C4's `GluingCodeLift.v` |
| `CartesianTarget/GluingCodeGlueGiven.v` | written | C4's `GluingCodeGlueGiven.v`, with C1a-Conj's faces and `ccanon_entails` |
| `CartesianTarget/GluingCodeGlue.v` | written | C4's `GluingCodeGlue.v` |
| `CartesianTarget/GluingKanBound.v` | written | C4's `GluingKanBound.v` |
| `CartesianTarget/GluingKanFill.v` | written | C4's `GluingKanFill.v` |
| `CartesianTarget/GluingKanLeaves.v` | written | C4's `GluingKanLeaves.v` |
| `CartesianTarget/GluingKanStage.v` | written | C4's `GluingKanStage.v` |
| `CartesianTarget/GluingKanAt.v` | written | C4's `GluingKanAt.v` |
| `CartesianTarget/GluingFormTy.v` | written | C4's `GluingFormTy.v` |
| `CartesianTarget/GluingKanPiApp.v` | written | C4's `GluingKanPiApp.v`, with `eval_sim`'s application six conjuncts deeper |
| `CartesianTarget/GluingPathConst.v` | written | C4's `GluingPathConst.v` |
| `CartesianTarget/GluingFiberRel.v` | written | C4's `GluingFiberRel.v` |
| `CartesianTarget/GluingKanTie.v` | written | C4's `GluingKanTie.v`, with C1a-Conj's `cof_le_cut` and NbeStageCases.v's `sat_csubst_dcomp` |
| `CartesianTarget/NbeKanValidWf.v` | written | C4's `NbeKanValidWf.v`, with `cvalid_wf`'s cases at C5's new types |
| `CartesianTarget/GluingFiberTy.v` | written | C4's `GluingFiberTy.v` |
| `CartesianTarget/GluingContrTy.v` | written | C4's `GluingContrTy.v` |
| `CartesianTarget/GluingKanTieValid.v` | written | C4's `GluingKanTieValid.v` |
| `CartesianTarget/GluingKanPiLine.v` | written | C4's `GluingKanPiLine.v` |
| `CartesianTarget/GluingKanPiPoint.v` | written | C4's `GluingKanPiPoint.v` |
| `CartesianTarget/GluingKanPiModel.v` | written | C4's `GluingKanPiModel.v` |
| `CartesianTarget/GluingKanPiFam.v` | written | C4's `GluingKanPiFam.v` |
| `CartesianTarget/GluingKanPi.v` | written | C4's `GluingKanPi.v` |
| `CartesianTarget/GluingKanSigmaFst.v` | written | C4's `GluingKanSigmaFst.v` |
| `CartesianTarget/GluingKanSigmaFill.v` | written | C4's `GluingKanSigmaFill.v` |
| `CartesianTarget/GluingKanSigmaSnd.v` | written | C4's `GluingKanSigmaSnd.v` |
| `CartesianTarget/GluingKanSigma.v` | written | C4's `GluingKanSigma.v` |
| `CartesianTarget/GluingKanPathLine.v` | written | C4's `GluingKanPathLine.v` |
| `CartesianTarget/GluingKanPathTie.v` | written | C4's `GluingKanPathTie.v` |
| `CartesianTarget/GluingKanPathEnd.v` | written | C4's `GluingKanPathEnd.v`, with C1a-Conj's cofibrations and NbeStageCases.v's `sat_cshift` |
| `CartesianTarget/GluingKanPathTube.v` | written | C4's `GluingKanPathTube.v`, with NbeStageCases.v's `decide_csat` and NbeSat.v's `sat_stage_dec` |
| `CartesianTarget/GluingKanPath.v` | written | C4's `GluingKanPath.v` |
| `CartesianTarget/GluingKanMotive.v` | written | C4's `GluingKanMotive.v` |
| `CartesianTarget/GluingKanGlueLine.v` | written | C4's `GluingKanGlueLine.v` |
| `CartesianTarget/GluingKanGlueUnglue.v` | written | C4's `GluingKanGlueUnglue.v` |
| `CartesianTarget/GluingTieUnglue.v` | written | C4's `GluingTieUnglue.v` |
| `CartesianTarget/GluingIcomTubeAt.v` | written | C4's `GluingIcomTubeAt.v` |
| `CartesianTarget/GluingContrParts.v` | written | C4's `GluingContrParts.v` |
| `CartesianTarget/GluingEquivPoint.v` | written | C4's `GluingEquivPoint.v` |
| `CartesianTarget/GluingIcomFiberPoint.v` | written | C4's `GluingIcomFiberPoint.v` |
| `CartesianTarget/GluingElParts.v` | written | C4's `GluingElParts.v` |
| `CartesianTarget/GluingGlueToFiber.v` | written | C4's `GluingGlueToFiber.v` |
| `CartesianTarget/GluingEquivContr.v` | written | C4's `GluingEquivContr.v` |
| `CartesianTarget/GluingContrExtend.v` | written | C4's `GluingContrExtend.v` |
| `CartesianTarget/GluingKanFiber.v` | written | C4's `GluingKanFiber.v` |
| `CartesianTarget/GluingKanGlueOn.v` | written | C4's `GluingKanGlueOn.v` |
| `CartesianTarget/GluingIcomFiberAt.v` | written | C4's `GluingIcomFiberAt.v` |
| `CartesianTarget/GluingWglueHcom.v` | written | C4's `GluingWglueHcom.v` |
| `CartesianTarget/GluingWglueAt.v` | written | C4's `GluingWglueAt.v` |
| `CartesianTarget/GluingIcomAt.v` | written | C4's `GluingIcomAt.v` |
| `CartesianTarget/GluingFillAt.v` | written | C4's `GluingFillAt.v` |
| `CartesianTarget/GluingComGlueAt.v` | written | C4's `GluingComGlueAt.v` |
| `CartesianTarget/GluingComGlueAligned.v` | written | C4's `GluingComGlueAligned.v` |
| `CartesianTarget/GluingKanGlueOff.v` | written | C4's `GluingKanGlueOff.v` |
| `CartesianTarget/GluingKanMotiveGlue.v` | written | C4's `GluingKanMotiveGlue.v` |
| `CartesianTarget/GluingKanMotiveHeads.v` | written | C4's `GluingKanMotiveHeads.v` |
| `CartesianTarget/GluingKanOff.v` | written | C4's `GluingKanOff.v` |
| `CartesianTarget/GluingKanEl.v` | written | C4's `GluingKanEl.v`, its tube read at the clauses of the cofibration's canonical form, as GluingComBool.v reads it |
| `CartesianTarget/NbeElAbsRen.v` | written | C4's `NbeElAbsRen.v` |
| `CartesianTarget/GluingKanCode.v` | written | C4's `GluingKanCode.v` |
| `CartesianTarget/GluingKanMotiveEl.v` | written | C4's `GluingKanMotiveEl.v` |
| `CartesianTarget/GluingKanMotiveLeaves.v` | written | C4's `GluingKanMotiveLeaves.v` |
| `CartesianTarget/GluingCodeLine.v` | written | C4's `GluingCodeLine.v` |
| `CartesianTarget/GluingCoeFunTy.v` | written | C4's `GluingCoeFunTy.v` |
| `CartesianTarget/GluingCoeFun.v` | written | C4's `GluingCoeFun.v` |
| `CartesianTarget/GluingComRule.v` | written | C4's `GluingComRule.v` |
| `CartesianTarget/GluingIdSquare.v` | written | C4's `GluingIdSquare.v` |
| `CartesianTarget/GluingIdEquiv.v` | written | C4's `GluingIdEquiv.v` |
| `CartesianTarget/GluingEquivCodes.v` | written | C4's `GluingEquivCodes.v` |
| `CartesianTarget/GluingEquivPair.v` | written | C4's `GluingEquivPair.v` |
| `CartesianTarget/GluingIsEquivPoint.v` | written | C4's `GluingIsEquivPoint.v` |
| `CartesianTarget/GluingIsEquivLine.v` | written | C4's `GluingIsEquivLine.v` |
| `CartesianTarget/GluingCoeIsEquiv.v` | written | C4's `GluingCoeIsEquiv.v` |
| `CartesianTarget/GluingCoeEquiv.v` | written | C4's `GluingCoeEquiv.v` |
| `CartesianTarget/GluingComUParts.v` | written | C4's `GluingComUParts.v` |
| `CartesianTarget/GluingComUGiven.v` | written | C4's `GluingComUGiven.v` |
| `CartesianTarget/GluingKanUniv.v` | written | C4's `GluingKanUniv.v` |
| `CartesianTarget/GluingComNat.v` | written | C5's `GluingComBool.v` (`rstuck_nf_of`) |
| `CartesianTarget/GluingComGnf.v` | written | C5's `GluingComBool.v` |
| `CartesianTarget/GluingKanGnf.v` | written | C5's `GluingKanLeaves.v` |
| `CartesianTarget/GluingComSumEq.v` | written | C5's `GluingComNat.v` |
| `CartesianTarget/GluingComSumNe.v` | written | C5's `GluingKanEl.v` (`gcom_el_ne`) |
| `CartesianTarget/GluingSumPart.v` | written | C5's `GluingKanSigmaFst.v` and `NbeSumPrem.v` |
| `CartesianTarget/GluingSumPrem.v` | written | C5's `GluingKanSigmaFst.v` (`gsig_fst_prem`) and `NbeSumPrem.v` |
| `CartesianTarget/GluingSumOut.v` | written | C5's `NbeSumOutPart.v` and `GluingKanSigma.v` |
| `CartesianTarget/GluingKanSum.v` | written | C5's `NbeKanSumNe.v` (`sum_kan_com`) and `GluingKanSigma.v` (`gkan_sigma`) |
| `CartesianTarget/GluingComIdNe.v` | written | C5's `GluingComSumNe.v` (`gcom_sum_ne`) and `NbeComIdNe.v` |
| `CartesianTarget/GluingClauseSys.v` | written | C5's `Evaluation.v` (`rbsys`), `Domain.v` (`vidcof`) and `NfOfClauses.v` (`tm_eq_clauses`) |
| `CartesianTarget/GluingIdJoin.v` | written | C5's `GluingComSumEq.v` (`tm_eq_inj_proj`) |
| `CartesianTarget/GluingComIdEq.v` | written | C5's `GluingComSumEq.v` (`com_sum_inj`) and `KanEquations.v` (`com_id`), after Angiuli et al., MSCS 2021, §2.16 |
| `CartesianTarget/GluingComIdClauses.v` | written | C5's `NfOfClauses.v` (`tm_eq_clauses`) and `GluingComIdEq.v` |
| `CartesianTarget/GluingIdPart.v` | written | C5's `GluingSumPart.v` (`gl_sum_part`, `gsp_part`, `gsp_tube`, `gsp_base`) |
| `CartesianTarget/GluingIdClausePairs.v` | written | C5's `GluingIdPart.v` and `GluingComIdClauses.v` |
| `CartesianTarget/GluingIdOverlap.v` | written | C5's `GluingComIdNe.v` and `GluingComIdClauses.v` (`entails_overlap`) |
| `CartesianTarget/GluingIdSource.v` | written | C5's `GluingIdOverlap.v` (`gio_overlap`) |
| `CartesianTarget/GluingIdEnv.v` | written | C5's `GluingSumPart.v` (`gsp_to_part`, `gsp_tube`, `gsp_base`) |
| `CartesianTarget/GluingIdPrem.v` | written | C5's `GluingSumPrem.v` (`gsum_part_prem`) |
| `CartesianTarget/GluingIdOut.v` | written | C5's `GluingSumOut.v` (`gsum_out`) |
| `CartesianTarget/GluingIdCof.v` | written | C5's `NbeIdLeft.v` (`sat_vidcof`) and `NbeKanIdLaws.v` (`tube_clause_ridpair`) |
| `CartesianTarget/GluingKanId.v` | written | C5's `NbeKanIdNe.v` (`id_kan_com`) and `GluingKanSum.v` (`gkan_sum`) |
| `CartesianTarget/NbeUnatOfTeq.v` | written | C4's `NbeUnatOfTeq.v` |
| `CartesianTarget/GluingKanMotiveValid.v` | written | C4's `GluingKanMotiveValid.v`; the leaves at `nat`, the empty type and unit new |
| `CartesianTarget/GluingKanMotiveValidPi.v` | written | C4's `GluingKanMotiveValidPi.v` |
| `CartesianTarget/GluingKanMotiveValidSigma.v` | written | C4's `GluingKanMotiveValidSigma.v` |
| `CartesianTarget/GluingKanMotiveValidGlue.v` | written | C4's `GluingKanMotiveValidGlue.v` |
| `CartesianTarget/GluingKanMotiveValidSumId.v` | written | C5's `GluingKanMotiveValidSigma.v` (`gkan_motv_path_parts`) |
| `CartesianTarget/GluingKanMotiveInd.v` | written | C4's `GluingKanMotiveInd.v`; the cases at sums and identity types new |
| `CartesianTarget/GluingKanAll.v` | written | C4's `GluingKanAll.v` |
| `CartesianTarget/GluingS1indParts.v` | written | C4's `GluingS1indParts.v` |
| `CartesianTarget/GluingS1indBranch.v` | written | C4's `GluingS1indBranch.v` |
| `CartesianTarget/GluingS1indNf.v` | written | C4's `GluingS1indNf.v` |
| `CartesianTarget/GluingS1indIh.v` | written | C4's `GluingS1indIh.v` |
| `CartesianTarget/GluingS1Stuck.v` | written | C4's `GluingS1Stuck.v` |
| `CartesianTarget/GluingS1indExt.v` | written | C4's `GluingS1indExt.v` |
| `CartesianTarget/GluingS1indFill.v` | written | C4's `GluingS1indFill.v` |
| `CartesianTarget/GluingS1indLine.v` | written | C4's `GluingS1indLine.v` |
| `CartesianTarget/NbeS1indComPrem.v` | written | C4's `NbeS1indComPrem.v` |
| `CartesianTarget/GluingS1indCom.v` | written | C4's `GluingS1indCom.v` |
| `CartesianTarget/NbeS1indBaseVar.v` | written | C4's `NbeS1indBaseVar.v` |
| `CartesianTarget/GluingS1indBase.v` | written | C4's `GluingS1indBase.v` |
| `CartesianTarget/NbeS1indTubeVar.v` | written | C4's `NbeS1indTubeVar.v` |
| `CartesianTarget/GluingS1indTube.v` | written | C4's `GluingS1indTube.v` |
| `CartesianTarget/GluingS1indEnd.v` | written | C4's `GluingS1indEnd.v` |
| `CartesianTarget/GluingS1indStuckRel.v` | written | C4's `GluingS1indStuckRel.v` |
| `CartesianTarget/GluingS1indStuckIh.v` | written | C4's `GluingS1indStuckIh.v` |
| `CartesianTarget/GluingS1indInd.v` | written | C4's `GluingS1indInd.v` |
| `CartesianTarget/GluingS1indRule.v` | written | C4's `GluingS1indRule.v` |
| `CartesianTarget/GluingBaseRules.v` | written | new: C5's `GluingSemantic.v` (`gsem_W_bool`, `gsem_bool_const`) and `GluingUniv.v` (`gsem_T_cbool`), at the natural numbers, the empty type and unit |
| `CartesianTarget/GluingEmptyrec.v` | written | new: C5's `GluingIf.v` (`gif_ne`) and `GluingBoolParts.v` (`nf_of_bool_ne`, `genv_motive`), at the empty type |
| `CartesianTarget/GluingNatPred.v` | written | new: C5's `NbeSemNatrecStage.v` (`nat_rel_pred`) and `GluingS1indExt.v` (`genv_s1_ext`), at the predecessor of a scrutinee of the natural numbers |
| `CartesianTarget/GluingNatrecZero.v` | written | new: C5's `GluingS1indNf.v` (`gs1ind_sel`, `gs1ind_base`) and `GluingIf.v` (`gif_const`), at `natrec` over a scrutinee reading zero |
| `CartesianTarget/GluingNatVar.v` | written | new: C5's `GluingEmptyrec.v` (`gl_var0_empty`, `genv_motive_empty`) and `GluingReflectVar.v` (`gout_var`), at a variable reflected at a glued type and at the natural numbers' variable |
| `CartesianTarget/GluingNatrecStep.v` | written | new: C5's `GluingS1indBranch.v` (`gl_loop_branch`) and `NbeSemNatrecNe.v` (`natrec_step_rb`), at the step of a neutral `natrec` |
| `CartesianTarget/GluingNatrecNe.v` | written | new: C5's `GluingIf.v` (`gif_scrut`, `gif_branch`, `gif_ne`) and `GluingBoolParts.v` (`nf_of_bool_ne`), at a `natrec` whose scrutinee reads a neutral |
| `CartesianTarget/GluingNatrecWk.v` | written | new: C5's `GluingS1indIh.v` (`genv_drop1`, `gsem_ty_up_wk`) and `GluingWeaken.v` (`gsem_tm_wk`), at the natural numbers and at `natrec`'s step; `genv_drop1_nat` and `gsem_ty_up_wk_nat` from C5's `GluingWeakenUp.v` |
| `CartesianTarget/GluingNatrecIh.v` | written | new: C5's `GluingS1indIh.v` (`s1ind_ih`, `s1ind_ih_nf`), at `natrec` |
| `CartesianTarget/GluingNatrecRec.v` | written | new: C5's `GluingSemantic.v` (`gsem_tm_intro`) and `GluingS1indExt.v` (`genv_stuck_base`), at `natrec`'s recursive call |
| `CartesianTarget/GluingNatrecSucc.v` | written | new: C5's `GluingNatrecZero.v` (`gnatrec_zero`, `gnatrec_sel`) and `NbeSemNatrecComp.v` (`csem_natrec_succ`), at `natrec` over a scrutinee reading a successor |
| `CartesianTarget/GluingNatrecInd.v` | written | new: C5's `NbeSemNatrec.v` (`natrec_nwf`) and `GluingS1indInd.v` (`s1ind_ih_gs1`), at `natrec` |
| `CartesianTarget/GluingNatrecRule.v` | written | new: C5's `GluingS1indRule.v` (`gsem_T_s1ind`), at `natrec` |
| `CartesianTarget/GluingSumRules.v` | written | new: C5's `GluingBindAt.v` (`gbind_at_intro`), `GluingSigmaRules.v` (`gsem_T_pair`) and `GluingCodePath.v` (`gsem_T_cpath`), at sums' formation, injections and code; `gout_ccof`, of which the injections' `gout_sinj` is an instance, serves pairs of identity types too |
| `CartesianTarget/GluingIdRules.v` | written | new: C5's `GluingSumRules.v` (`gsum_at_intro`, `gsem_W_sum`, `gsem_T_csum`) and `GluingPathParts.v` (`gpath_at_intro`, an endpoint's readback), at identity types: formation and the code |
| `CartesianTarget/GluingIdPairRule.v` | written | new: C5's `GluingSumRules.v` (`gsem_T_sinj`, with `gout_ccof`, its payload's move along the model made general there) and `GluingIdRules.v` (`gsem_W_id`), at identity types: pairs |
| `CartesianTarget/GluingSumrecHead.v` | written | new: C5's `GluingNatrecInd.v` (`natrec_ih_head`), `GluingNatPred.v` (`genv_pred`) and `GluingWeaken.v` (`genv_tail`), at a glued substitution's head at a sum |
| `CartesianTarget/GluingSumrecInj.v` | written | new: C5's `GluingNatrecSucc.v` (`natrec_succ_model`, `natrec_ih_succ`), at `sumrec` over a head reading an injection |
| `CartesianTarget/GluingSumrecMotive.v` | written | new: C5's `GluingNatrecStep.v` (`genv_step`) and `GluingNatrecNe.v` (the motive's normal type in `gnatrec_ne`), at a glued substitution under a reflected variable and `sumrec`'s motive at a neutral scrutinee |
| `CartesianTarget/GluingSumrecBranch.v` | written | new: C5's `GluingNatrecStep.v` (`gl_natrec_step`), `GluingSumrecInj.v` (`sumrec_inj_model`) and `NbeSemSumrecNe.v` (`sumrec_branch_rb`), at `sumrec`'s branches at a neutral scrutinee |
| `CartesianTarget/GluingSumrecNe.v` | written | new: C5's `GluingNatrecNe.v` (`gnatrec_ne`), at `sumrec` whose scrutinee reads a neutral |
| `CartesianTarget/GluingWeakenUp.v` | written | new: C5's `GluingNatrecWk.v` (`genv_drop1_nat`, `gsem_ty_up_wk_nat`, `genv_step_drop`, `gsem_step_wk`), at any type under one binder |
| `CartesianTarget/GluingSumrecNeVar.v` | written | new: C5's `GluingNatrecIh.v` (`natrec_ih_ne`, `natrec_ih_inst`, `cnf_var0`), at `sumrec` of the variable over a head reading a neutral |
| `CartesianTarget/GluingSumrecRule.v` | written | new: C5's `GluingNatrecRule.v` (`gsem_T_natrec`, `cper_natrec_var0`), at `sumrec`, by the cases of the head (`gsum_head`) |
| `CartesianTarget/GluingIdJHead.v` | written | new: C5's `GluingSumrecHead.v` (`gsum_head`) and `GluingIdPart.v` (`gip_part`), at a glued substitution's head at an identity type |
| `CartesianTarget/GluingGuard.v` | written | new: C5's `GluingSemantic.v` and `GluingEnv.v` (`genv_later`), over glued substitutions guarded as `NbeSemGuard.v`'s (`cguard`) |
| `CartesianTarget/GluingGuardCons.v` | written | new: C5's `GluingEnvExtend.v` (`genv_cons`) and `NbeSemGuard.v` (`cguard_scons`), at guarded glued substitutions |
| `CartesianTarget/GluingGuardEnv.v` | written | new: C5's `GluingEnv.v` (`genv_cteq`, `genv_tm_cper`, `genv_ty_rel`, `genv_tm_tie`) and `GluingSemantic.v` (`gsem_tm_inst`), at guarded glued substitutions |
| `CartesianTarget/GluingGuardPath.v` | written | new: C5's `GluingPathRules.v` (`gsem_W_path`, `gsem_T_plam`, `gsem_T_papp`), at guarded glued substitutions |
| `CartesianTarget/GluingGuardPathParts.v` | written | new: C5's `GluingPathParts.v` (`gpath_at`, `gpath_at_intro`) and `GluingPathRules.v` (`gl_line_of`), at guarded glued substitutions |
| `CartesianTarget/GluingGuardSigma.v` | written | new: C5's `GluingSigmaRules.v` (`gsem_T_pair`) and `NbeSemGuardSigma.v` (`cgsem_family_at`, `cgsem_pair_singleton`), at guarded glued substitutions |
| `CartesianTarget/GluingGuardId.v` | written | new: C5's `GluingIdRules.v` (`gid_at`, `gid_at_intro`, `gsem_W_id`) at guarded glued substitutions, the path type by `GluingGuardPath.v`'s `ggsem_W_path` |
| `CartesianTarget/GluingGuardIdPair.v` | written | new: C5's `GluingIdPairRule.v` (`gsem_T_idpair`) at guarded glued substitutions, the identity type's parts by `GluingGuardId.v`'s `ggid_at_intro`, the path's equation under the pair's cofibration asked at each guarded substitution |
| `CartesianTarget/GluingGuardSplit.v` | written | new: C5's `GluingCof.v` (`gsem_T_split`) at guarded glued substitutions, the split's instance typed at each of them (`ggtm_eq`) and its model judgment by `NbeSemGuardSplit.v`'s `cgsem_split`; absurd hypotheses and disjunctions |
| `CartesianTarget/GluingGuardCom.v` | written | new: C5's `GluingComRule.v` (`gsem_com_prem`, `gsem_com_at`) at guarded glued substitutions, the composition's instance typed at each of them (`ggtm_eq`), its tube, base and model by guarded judgments (`NbeSemGuardCom.v`'s `cgsem_com_prem`), the line's gluing, validity and Kan predicate at guarded instances hypotheses; part (n5d5e4c3f1) of `docs/plans/c5-norm.md` |
| `CartesianTarget/GluingGuardComLine.v` | written | new: C5's `GluingComRule.v` (`genv_kvalid`, `gsem_com_of_kan`) at guarded glued substitutions: the line valid at each of them from its `cgline_lvl` (`ggenv_kvalid`), the composition glued where its line is glued at guarded instances, its model judgment by `NbeSemGuardCom.v`'s `cgsem_com_line` and its Kan predicate by `GluingKanAll.v`'s `gkan_all` (`ggsem_com_line`), and along a family's instance under the binder (`ggsem_com_subst1`); part (n5d5e4c3f2) of `docs/plans/c5-norm.md` |
| `CartesianTarget/GluingGuardDsubst.v` | written | new: C5's `GluingWeaken.v` (`genv_dshift`, `gsem_tm_dshift`) at guarded glued substitutions and every substitution of dimensions: such a substitution at an instance of the guard is one at the guard, at the composed stage (`ggenv_dsubst`, with `GluingGuardEnv.v`'s `csub_per_dctx` conversely), and the guarded judgments of types and terms and the equations at every guarded instance carried along it (`ggsem_ty_dsubst`, `ggsem_tm_dsubst`, `ggtm_eq_dsubst`) and under a dimension binder; part (n5d5e4c3g1) of `docs/plans/c5-norm.md` |
| `CartesianTarget/GluingGuardSdata.v` | written | new: C5's `NbeSemGuardSdata.v` at guarded glued substitutions: the data of a pair with the type and ends judged at `P :: Γ`, the path's guarded gluing judgment and its constancy under the pair's cofibration at each guarded instance (`ggsdata`), `ScontrData.v`'s `sdata` at each guarded instance, the path's instances and the data under a dimension binder; part (n5d5e4c3g2) of `docs/plans/c5-norm.md` |
| `CartesianTarget/GluingGuardSgen.v` | written | new: C5's `NbeSemGuardSgen.v` at guarded glued substitutions: the tube of `scontr` by `GluingGuardSplit.v`'s `ggsem_T_split`, its instances typed by `ScontrLine.v`, and `sgen_line` by `GluingGuardComLine.v`'s `ggsem_com_line`; part (n5d5e4c3g2) of `docs/plans/c5-norm.md` |
| `CartesianTarget/GluingGuardScontr.v` | written | new: C5's `NbeSemGuardScontr.v` at guarded glued substitutions: the path of `sgen_line` at a dimension by `GluingGuardPath.v`'s `ggsem_T_plam`, the pair at it in the singleton type by `GluingGuardIdPair.v`'s `ggsem_T_idpair` and `GluingGuardSigma.v`'s `ggsem_T_pair_singleton`, and `scontr_path` by `ggsem_T_plam`, its ends at each guarded instance by `ScontrTyping.v`'s `sgen_pair_end0` and `sgen_pair_end1`; part (n5d5e4c3g3) of `docs/plans/c5-norm.md` |
| `CartesianTarget/GluingGuardTransport.v` | written | new: C5's `NbeSemGuardTransport.v` at guarded glued substitutions: conversion of the guarded gluing judgment along types equal in the guarded model, after `GluingSemantic.v`'s `gsem_conv`; a guarded path's ends and its application under the binder; `transport` along a guarded path by `GluingGuardComLine.v`'s `ggsem_com_subst1`, its instance typed by `TransportTyping.v`'s `has_ty_transport`, and moved to the path's end by `cgsem_transport_cong`; part (n5d5e4c3g4) of `docs/plans/c5-norm.md` |
| `CartesianTarget/GluingGuardIdJ.v` | written | new: C5's `NbeSemGuardIdJ.v` at guarded glued substitutions: `idJ_pair` glued as `transport` along `scontr_path` by `GluingGuardTransport.v`'s `ggsem_transport`, its start `(a1, refl a1)` glued by the unguarded rules, its end by the guarded rule of pairs, its tube by the path's constancy under the pair's cofibration at each guarded instance (after `TransportTyping.v`'s `has_ty_idJ_pair`) and at every substitution of dimensions; part (n5d5e4c4a) of `docs/plans/c5-norm.md` |
| `CartesianTarget/GluingGuardIdJUnder.v` | written | new: C5's `NbeSemGuardWk.v` at guarded glued substitutions: a pair's data weakened past its path's type guarded by its cofibration, the head as the path (`ggsdata_wk`), and `idJ_under` glued by `GluingGuardIdJ.v`'s `ggsem_idJ_pair` at that data, the motive weakened under its binder by `GluingWeakenUp.v`; part (n5d5e4c4b) of `docs/plans/c5-norm.md` |
| `CartesianTarget/GluingStageCtx.v` | written | new: C5's `GluingGuardDsubst.v`'s `genv_dsubst` run backwards: a glued substitution at a stage is one at the stage's instance of its context and cofibrations at the identity stage (`genv_dctx`), each variable's gluing moved to the type's instance (`gl_dctx`); part (n5d5e4c4c1) of `docs/plans/c5-norm.md` |
| `CartesianTarget/GluingGuardRead.v` | written | new: C5's `NbeSemIdJRead.v`'s `cguard_read` over glued substitutions: a glued substitution whose head reads a pair gives, at the stage's instance of the context, the tail extended by the pair's path guarded by the read cofibration at the constant path (`ggenv_read`, by `GluingGuardCons.v`'s `ggenv_cons`), and with `GluingIdJHead.v`'s `gid_head` the head a pair so guarded or a neutral (`gid_head_guard`); part (n5d5e4c4c2a) of `docs/plans/c5-norm.md` |
| `CartesianTarget/NbeSemIdJGuard.v` | written | new: C5's `NbeSemIdJStage.v` (`cper_idJ_stage`) and `GluingSumrecInj.v` (`sumrec_inj_model`): at the identity substitution, the guarded instance of `idJ_under` at a scrutinee's read path typed at the motive's instance at the scrutinee and related to `idJ` there (`idJ_guard_model`); C4 has no identity types |
| `CartesianTarget/GluingIdJPair.v` | written | new: C5's `GluingSumrecInj.v` (`sumrec_ih_inj`) for `idJ` at a scrutinee reading a pair, glued through `GluingGuardIdJUnder.v`'s `ggsem_idJ_under` at the stage's instance and `J`'s computation at the read pair (`gidJ_pair`), and `GluingGuardDsubst.v` for the unguarded judgments at a stage's instance (`gsem_ty_dsubst`, `gsem_tm_dsubst`); C4 has no identity types |
| `CartesianTarget/GluingIdJMotive.v` | written | new: C5's `GluingSumrecMotive.v` (`gsumrec_motive`) and `GluingSumrecBranch.v` (`gsumrec_branch`) for `idJ` at a scrutinee reading a neutral: the motive read back under the variable `vsing` reflects at the neutral's closure (`gidJ_motive`, by `NbeIdJVar.v`'s `cper_sing_reflect` and `NbeSemIdJNe.v`'s `crbty_vsing`), and the base case at the motive under the pair of the neutral's right end and its reflexivity (`gidJ_base`, by `cper_pair_refl_end`), each with the normal form it is related to; C4 has no identity types |
| `CartesianTarget/GluingIdJNe.v` | written | new: C5's `GluingSumrecNe.v` (`gsumrec_ne`) for `idJ` at a scrutinee reading a neutral: the endpoints' type's and endpoints' normal forms (`gid_inst_nf`), the glued substitution extended by the pair of the neutral's left end and the scrutinee, related to the pair of the identity type's left end and the scrutinee (`genv_idJ_pair`, by `NbeIdJVar.v`'s `cper_cjpair`), and the neutral `idJ` reflected there and crossed to the type's instance (`gidJ_ne`, by `NbeNeIdJ.v`'s `rcof_idJ_ne`); C4 has no identity types |
| `CartesianTarget/GluingIdJRule.v` | written | new: C5's `GluingSumrecRule.v` (`gsem_T_sumrec`) at `idJ`, by the cases of the head (`gid_head_guard`): at a pair `gidJ_pair`, its model premises from NbE's `cfundamental`; at a neutral `gidJ_ne` |
| `CartesianTarget/GluingFundamental.v` | written | here, after C4's `GluingFundamental.v`: the fundamental lemma of the gluing family, each case by its rule's semantic lemma, the motive at a Glue type holding its parts' judgments and at an identity type its endpoints', with the cases of C5's new types |
| `CartesianTarget/Soundness.v` | written | C4's `Soundness.v`, `genv_vars`, `nf_of_norm`, `nfty_of_normty`, `tm_eq_norm` and `ty_eq_normty`, a variable's gluing by C5's `GluingNatVar.v` (`gl_var`) |
| `CartesianTarget/FaceNormalization.v` | written | C4's `FaceNormalization.v`, its faces the choices of C1a-Conj's `Decision.v` and their unifiers C1a-Conj's `face_unifier` (`Unifiers.v`), satisfying the hypotheses by C5's `csat` |
| `CartesianTarget/UaTyping.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Example 8 (p. 14), the path of an equivalence by Glue, at C5's codes with its two faces one disjunction |
| `CartesianTarget/UaWeakGlue.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, the proof of Theorem 9 (p. 16), its element as a weak glue with a path tube and its path as the filling of its composition, the fiber element a premise and the paths ending at the base; proofs after `LibCubical/WeakGlueTypingRow.v`'s for `wglue` and `LibCubical/FillTypingRow.v`; part (u1) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaUnglue.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, the proof of Theorem 9 (p. 16) at ψ false, with Lemmas 5 and 7 (pp. 12–13): `unglue` as a function from a Glue type to its base, and the centre of its fiber, the weak glue of `UaWeakGlue.v` at the centre of the equivalence's fiber; the first half of part (u2) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaFiberExtend.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, the proof of Theorem 9 (p. 16) with Lemma 7 (p. 13) at any cofibration: a partial element of `unglue`'s fiber extended to a total one, by `UaWeakGlue.v`'s weak glue with the contraction of the equivalence's fiber extended as LibCubical's `contr_extend`, or at any element of that fiber extending it; part (u2b), its `fib_glue` part (u3a) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaUnglueEquiv.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Theorem 9 (p. 16) by the converse of Lemma 7 (p. 13) and the proof of Lemma 5 (p. 12): `unglue` an equivalence, its contraction the line of `UaFiberExtend.v`'s extension at `(i = 0) ∨ (i = 1)`, split as `UaTyping.v`'s line; the centre that of `UaUnglue.v`; part (u2b) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaUnglueFace.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Section 7.2 (p. 16), `unglue` extending the equivalence where the Glue type's cofibration holds, and footnote 11 (p. 32): the faces there of `unglue`, its fiber, `UaWeakGlue.v`'s pair and `UaUnglue.v`'s centre; part (u3a) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaContrExt.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, footnote 11 (p. 32), Theorem 9 (p. 16) and Lemma 5 (p. 12): the contraction of `unglue`'s fiber that is the equivalence's own where the cofibration holds, `UaFiberExtend.v`'s `fib_glue` at the equivalence's contraction path; part (u3a) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaUnglueEquivExt.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Theorem 9 (p. 16) as footnote 11 (p. 32) gives it, extending `f.2`: `unglue` an equivalence by `UaUnglueEquiv.v`'s proof at `UaContrExt.v`'s contraction, equal to the given equivalence where the cofibration holds, by Π's and Σ's η; part (u3b) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaEquivSig.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, the proof of Corollary 10 (p. 16) with footnote 11 (p. 32): a partial element of `Σ (X : U l), Equiv (El X) (El b)` extended by the Glue code and `UaUnglueEquivExt.v`'s equivalence, equal to it on its cofibration; part (u3c) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaEquivSigContr.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Corollary 10 (p. 16) by the proof of Lemma 5 (p. 12): `Σ (X : U l), Equiv (El X) (El b)` contractible, its contraction the line of `UaEquivSig.v`'s extension at `(i = 0) ∨ (i = 1)`, split as `UaTyping.v`'s line; part (u3c) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaContrProp.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §5.1 (p. 12): the operation `contr p [φ ↦ u]` and the proof of Lemma 5, applied to a proof of contractibility with a partial one's parts added to its cofibration, so that the result extends the partial proof; pointwise at `is_equiv`; part (u4a) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaFunLine.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, the term `glue [φ ↦ t] u` of §6.1 (p. 13) in the Glue type of Example 8 (p. 14): at `ua`'s dimension, the function `x ↦ glue [(i = 0) ↦ x, (i = 1) ↦ e x] (e x)`, the identity at `i = 0` and `e`'s function at `i = 1`; part (u4b1) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaEquivLine.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §5.1 (p. 12), the extension `contr p [φ ↦ u]` of a partial proof of contractibility, and Example 8 (p. 14): at `ua`'s dimension, the proof that `UaFunLine.v`'s function is an equivalence, the coercion from `i = 0` of the identity's corrected at `(i = 0) ∨ (i = 1)`, and the line of equivalences from the identity to `e`; part (u4b2) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaEquivSigLeft.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, the proof of Corollary 11 (p. 16), that `(X : U) × Equiv A X` is contractible, and Example 8 (p. 14): `Σ (X : U l), Equiv (El b) (El X)` contractible, its contraction to `y` the line of pairs of `ua b (fst y) (snd y)`'s code and `UaEquivLine.v`'s line of equivalences; part (u4c) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaPathId.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §9.1 (p. 24), the identity type's elements `(ω, φ)` and its remark that contractibility by paths and by identity types agree: a path `p` as `idpair ⊥ p`, an element of an identity type as a path by J, and contractibility by paths as by identity types; part (u5a) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaIdRound.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §9.1 (p. 24), the identity type's elements `(ω, φ)`, a path marked constant where `φ` holds, and J's equation at `refl` (Angiuli et al., MSCS 31, 2021, §2.16, p. 454): an element `q` of an identity type joined to `path_to_id (id_to_path q)` by J, from the line `i ↦ (refl, i = 1)`; part (u5b1) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaFiberContr.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §3.2 (p. 7), singletons contractible, here the fibre of the identity over a point contracted by C5's composition (`IdentityEquiv.v`'s contraction) rather than by a connection; for part (u5b2) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaPathRound.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §3.2 (pp. 6-7), a function applied along a path, and §4.6 (p. 12), path elimination from transport and contractible singletons: a path `p` joined to `id_to_path (path_to_id p)` by transport along the fibre's contraction, from `id_to_path` applied along `UaIdRound.v`'s line; part (u5b2) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaRetract.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Appendix B, the second proof of Corollary 26 (p. 33), a retract of a contractible type contractible, here by paths, with paths composed by C5's transport; for part (u5b3) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaFiberId.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §9.1 (p. 24), identity types and path types equivalent: the fibre of a function by identity types, D5's with its ends kept, beside the fibre by paths; part (u5b3) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaFiberMaps.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §9.1 (p. 24): the maps between the fibres by paths and by identity types, pointwise `path_to_id` and `id_to_path`, with their renaming and computation; part (u5b3) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaFiberRound.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §9.1 (p. 24): each map between the fibres after the other joined to the identity, by `UaIdRound.v`'s and `UaPathRound.v`'s round trips in the second component; part (u5b3) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaEquivId.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §9.1 (p. 24), a type contractible by paths if, and only if, by identity types: here for the fibres, each a retract of the other, giving maps both ways between C5's `is_equiv` and D5's `isEquiv` with its ends kept; part (u5b3) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaIdExt.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §5.1 (p. 12), the operation `contr p [φ ↦ u]` as `UaContrProp.v` follows it, and §9.1 (p. 24), identity and path types equivalent: a partial proof of contractibility by identity types extended, in `Id A x y` by a composition along `UaIdRound.v`'s round trip, then at Σ, pointwise and at D5's `isEquiv` with its ends kept; part (u5b4) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaEquivIdSig.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §9.1 (p. 24), the identity types: D5's `Equiv` with its ends kept, with its fibres and contractibility by identity types, and `Σ (X : U l)` of it, their substitution, renaming, dimension shift and well-formedness; part (u5b5) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaEquivIdEq.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, §9.1 (p. 24), the identity types: D5's `isEquiv`, its ends kept, at equal codes and functions, and the triples of a code, a function and a proof by identity types, typed and congruent; part (u5b5) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaEquivIdContr.v` | written | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, the proof of Corollary 11 (p. 16), `(X : U) × Equiv A X` contractible, and §9.1 (p. 24), the identity types: `UaEquivSigLeft.v`'s contraction mapped to D5's `Equiv` with its ends kept and corrected at its ends by `UaIdExt.v`, so D5's `UA l` with its ends kept has a closed term, `ua_id l`; the translation exchanges the ends; part (u5b5) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaIdSym.v` | written | The Univalent Foundations Program, Homotopy Type Theory, first edition, Lemma 2.1.1 (p. 62), the inverse of a path by induction, with `refl⁻¹ ≡ refl`: an element of an identity type reversed by C5's J over the singleton; part (t5a) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaIdSymSym.v` | written | The Univalent Foundations Program, Homotopy Type Theory, first edition, Lemma 2.1.4 (iii) (p. 66), `(p⁻¹)⁻¹ = p` by induction, here a path of C5's path type, and Lemma 2.2.1 (p. 71), a function applied along a path: `id_sym` after itself joined to the identity by J, and `id_sym` along a path; part (t5b) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaPathRid.v` | written | `UaPathId.v`, `UaIdRound.v`, `UaPathRound.v` and `UaEquivId.v`, whose headers give the sources, with each identity type reversed by `UaIdSym.v`'s `id_sym`: the maps between paths and reversed identity types, their renaming and substitution, their round trips, and contractibility both ways; part (t5b) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaFiberRid.v` | written | `UaFiberId.v` and `UaFiberMaps.v`, whose headers give the sources, with each identity type reversed by `UaPathRid.v`'s maps: the fibre by reversed identity types and its maps to and from the fibre by paths; part (t5c) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaFiberRidRound.v` | written | `UaFiberRound.v`, whose header gives the source, with each identity type reversed by `UaPathRid.v`'s maps: the round trips of the maps between the fibre by paths and the fibre by reversed identity types; part (t5c) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/UaEquivRid.v` | written | `UaEquivId.v`, whose header gives the source, with each identity type reversed by `UaPathRid.v`'s maps: the fibres contractible together, and maps both ways between `is_equiv` and its form by reversed identity types; part (t5c) of `docs/plans/d4-d5-cons.md` |
| `CartesianTarget/RowConsistency.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"), as C4's `RowConsistency.v`: the row of `RowTyping.v` with C5's booleans, its normalization function, completeness theorem and its computations, for `LibCubical/ConsistencyRow.v` |
| `CartesianTarget/Consistency.v` | written | here, following C4's `Consistency.v`: non-degeneracy from the completeness of normalization by evaluation, `LibCubical/ConsistencyRow.v`'s `Make` at C5's row of consistency; part (a) of C5's Cons |
| `CartesianTarget/ConsistencyWritten.v` | written | here, following C5's `DomainCom.v` and `Evaluation.v`, whose readback of stuck compositions it states: the shape `wr` of what readback writes at a neutral, a stuck composition's failed readback test (`stuck_ok`) over its entries (`sys_ents`); part (w1) of `docs/plans/c5-cons.md` |
| `CartesianTarget/ConsistencyCanon.v` | written | here, following C5's `Consistency.v` through LibCubical's `ConsistencyRow.v`, whose argument it repeats at the natural numbers and sums: canonical normal forms at the types of stuck compositions (`nf_canon`), and canonical forms of different heads not equal in the empty context (`canon_head_eq`); part (w1) of `docs/plans/c5-cons.md` |
| `CartesianTarget/ConsistencyFace.v` | written | here, following C1a-Conj's `Normal.v` and `Unify.v` and C5's `kan_ok`: the unifier of a clause of a shifted cofibration fixes the direction (`face_mgu_shift`), and a stuck composition's canonical entries agree in head with its canonical base (`com_face_head`); part (w1) of `docs/plans/c5-cons.md` |
| `CartesianTarget/ConsistencyClosed.v` | written | here, following C5's `NfOf.v` and `NfOfInv.v`: no neutral normal form in the empty context of the shape readback writes (`closed_ne_none`, `closed_empty_none`); part (w1) of `docs/plans/c5-cons.md` |
| `CartesianTarget/ConsistencyWrReadings.v` | written | here, following C5's `Domain.v`: readings whose terms readback writes (`rwr`), kept by Domain.v's constants and operations and lifts; part (w2a) of `docs/plans/c5-cons.md` |
| `CartesianTarget/ConsistencyWrStuck.v` | written | here, following C5's `DomainCom.v`: its stuck compositions at bool, the natural numbers and the empty type give written readings (`rwr_stuck`, `rwr_stuck_nat`, `rwr_stuck_empty`); part (w2a) of `docs/plans/c5-cons.md` |
| `CartesianTarget/ConsistencyWrStmt.v` | written | here, following C5's `Evaluation.v` and `EvalStageExt.v`: the evaluator's invariant on written terms at a fuel (`ws_at`, `ws_at_0`), and its steps at reflection, projections, application, paths, unglue and the eliminators; part (w2a) of `docs/plans/c5-cons.md` |
| `CartesianTarget/ConsistencyWrCom.v` | written | here, following C5's `Evaluation.v`: the steps of the evaluator's invariant on written terms at `vcom_el`, `vcom_sum` and `vcom_id`, a neutral composition's failed readback test by its base or by a clause of its tube (`stuck_of_base`, `stuck_of_clauses`); part (w2) of `docs/plans/c5-cons.md` |
| `CartesianTarget/ConsistencyWrEval.v` | written | here, following C5's `Evaluation.v`: the steps of the evaluator's invariant on written terms at `eval`, `readback` and `readback_code`, the invariant at every fuel (`ws_at_all`), and every term `norm` writes written (`wr_norm`); part (w2) of `docs/plans/c5-cons.md` |
| `CartesianTarget/ConsistencyEmpty.v` | written | here, following the route of `docs/process/decisions.md`'s entries of 2026-11-19 on C5's consistency: no closed term of the empty type (`consistency_empty`), from `Soundness.v`'s `nf_of_norm`, `wr_norm` and `ConsistencyClosed.v`'s `closed_empty_none`; part (w3) of `docs/plans/c5-cons.md` |
