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
| `CartesianUniverses/Row.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C4's names for the module types of `LibCubical`; holds `coe` since 2026-11-13, moved from `RowLaws.v` |
| `CartesianUniverses/RowContexts.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C4's operations, membership of contexts, computations and laws for `LibCubical/ContextLaws.v` |
| `CartesianUniverses/RowTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C1a's entailment and order, C4's judgments, its well-formed contexts and the rules for `LibCubical/KanSystemsRow.v`; the row of `RowLaws.v` since 2026-11-13; C4's booleans, moved from `RowConsistency.v` on 2026-11-13 |
| `CartesianUniverses/RowGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C4's row of equal types of equivalences with its Glue types, and the rules and laws for `LibCubical/GlueTypingRow.v`; the row of `RowFillTyping.v` since 2026-11-13 |
| `CartesianUniverses/RowLaws.v` | written | The reuse pilot's rows of laws (`docs/experiments/cubical-reuse.md`, "`ComGlueLaws.v` whole, with `ComGlue.v`"): C4's substitutions, computation rules and laws for `LibCubical/ComGlueLaws.v`, `LibCubical/IdentityEquiv.v`, `LibCubical/IdentityFiber.v` (since 2026-11-13) and `LibCubical/ComU.v` |
| `CartesianUniverses/Equivalences.v` | written | `LibCubical/Equivalences.v` at C4's row, since 2026-11-13; the definitions were written for C2 following Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), and Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4) |
| `CartesianUniverses/ComGlue.v` | written | `LibCubical/ComGlue.v` at C4's row, since 2026-11-13; the definitions were written for C2 following Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (pp. 448–449) |
| `CartesianUniverses/KanEquations.v` | written | C3's `Typing.v`, its right sides of the Kan equations; Angiuli et al., MSCS 2021, §2.8 (p. 445), §2.9 (p. 446), §2.10 (p. 447); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21), the equation of `ind_S1` on `hcom_S1` being the one Fig. 11 implements on the model's `fhcom`, its one family on `i = r ∨ φ` a tube and a base here; at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it |
| `CartesianUniverses/SyntaxLaws.v` | written | C3's `SyntaxLaws.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); the laws derived from its inductions are `LibCubical/DimSubst.v`'s since 2026-11-02 |
| `CartesianUniverses/SubstLaws.v` | written | C3's `SubstLaws.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); the laws derived from its inductions are `LibCubical/TermSubst.v`'s since 2026-11-02; holds `ty_subst1_shift`, from `LibCubical/TermSubst.v`, since 2026-11-13 |
| `CartesianUniverses/SyntaxDec.v` | written | C3's `SyntaxDec.v`, with the universes and their codes |
| `CartesianUniverses/ContextLaws.v` | written | `LibCubical/ContextLaws.v` at C4's row of contexts, since 2026-11-13; C3's `ContextLaws.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6, weakening and exchange (p. 441), whose renamings between contexts its laws serve |
| `CartesianUniverses/ComLaws.v` | written | C3's `Induction.v`, without its induction over the judgments; Angiuli et al., MSCS 2021, §2.7 (p. 442), §2.8 (p. 445), §2.9 (p. 446), §2.10 (p. 447); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21), the equation of `ind_S1` on `hcom_S1` being the one Fig. 11 implements on the model's `fhcom`, its one family on `i = r ∨ φ` a tube and a base here |
| `CartesianUniverses/ComGlueLaws.v` | written | `LibCubical/ComGlueLaws.v` at C4's row of laws, since 2026-11-13; the lemmas were written for C2 following Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6 (p. 441), §2.11 (pp. 448–449) |
| `CartesianUniverses/IdentityEquiv.v` | written | `LibCubical/IdentityEquiv.v` at C4's row of laws, since 2026-11-13; the definitions and lemmas were written here following Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.12 (p. 450), which names `isEquiv` for p. 443's condition; C3's `IdentityFibers.v` |
| `CartesianUniverses/IdentityFiber.v` | written | `LibCubical/IdentityFiber.v` at C4's row of laws, since 2026-11-13; the definitions and lemmas were `IdentitySquare.v`'s, and before 2026-11-13 `IdentityTyping.v`'s and `IdentityEquivTyping.v`'s; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443) |
| `CartesianUniverses/ComU.v` | written | `LibCubical/ComU.v` at C4's row of laws, since 2026-11-13; the definitions and lemmas were written here following Angiuli et al., MSCS 2021, §2.12 (p. 450) |
| `CartesianUniverses/Typing.v` | written | C3's `Typing.v`; Angiuli et al., MSCS 2021, §2.12 (pp. 449–450); D3's `DeclarativeTyping.v`; the rule `E_cglue_face` added on 2026-11-04 (owner decision of that date) |
| `CartesianUniverses/Examples.v` | written | Angiuli et al., MSCS 2021, §2.12 (pp. 449–450); D3's `DeclarativeTyping.v` |
| `CartesianUniverses/Induction.v` | written | C3's `Induction.v`, its combined induction |
| `CartesianUniverses/CofStability.v` | written | C3's `CofStability.v`; Angiuli et al., MSCS 2021, §2.4 (p. 439) |
| `CartesianUniverses/DimStability.v` | written | C3's `DimStability.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `CartesianUniverses/Renaming.v` | written | C3's `Renaming.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441); holds `EquivTyping.v`'s context presupposed (C1c's `Presupposition.v`) and two weakenings of equal types since 2026-11-13; holds `CtxConv.v`'s `in_ctx_wf` since 2026-11-13 |
| `CartesianUniverses/Substitution.v` | written | C3's `Substitution.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441) |
| `CartesianUniverses/DimConv.v` | written | C3's `DimConv.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4, equality reflection (pp. 439–440); Huber, arXiv 1607.04156v2, the observation before Remark 4.18 (p. 23) |
| `CartesianUniverses/Reduction.v` | written | C3's `Reduction.v`; Huber, arXiv 1607.04156v2, §2 (pp. 2–4; its one universe, pp. 4–5), its path types dependent over the dimension, where Huber's `Path` is not; Angiuli et al., MSCS 2021, §2.12 (pp. 449–450) |
| `CartesianUniverses/SubjectReduction.v` | written | C3's `SubjectReduction.v`; Huber, arXiv 1607.04156v2, §2 (p. 2) |
| `CartesianUniverses/CtxConv.v` | written | `LibCubical/CtxConvRow.v`'s `Make` and `MakeLe` at C4's row of the instances of judgments by a unifier, since 2026-11-13, whose lemmas are `LibCubical/UnifierInst.v`'s; its lemma `in_ctx_wf` moved to `Renaming.v`; C3's `CtxConv.v`; Angiuli et al., MSCS 2021, §2.4 (p. 439) |
| `CartesianUniverses/RowCtxConv.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C1a's entailed unifiers and least cofibrations, C4's substitutions of term variables, and the rules and lemmas for `LibCubical/CtxConvRow.v`; the row of `RowEquivTyping.v` since 2026-11-13 |
| `CartesianUniverses/EquivTyping.v` | written | `LibCubical/EquivTypingRow.v` at C4's row of equal types of equivalences, since 2026-11-13, which proves its lemmas; its context presupposed and weakenings moved to `Renaming.v`; C3's `EquivTyping.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443) |
| `CartesianUniverses/RowEquivTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C4's single substitution, contractible types, homotopy fibers and equivalences, and the rules and lemmas for `LibCubical/EquivTypingRow.v` |
| `CartesianUniverses/IdentitySquare.v` | written | Angiuli et al., MSCS 2021, §2.7 (pp. 442–443); C3's `IdentityFibers.v`; the proofs are `LibCubical/IdentitySquare.v`'s; holds `IsEquivTyping.v`'s three laws of `is_equiv` under single substitution since 2026-11-13; held `IdentityTyping.v`'s `fibX`, `fiberTy`, the laws its row takes and the four laws of the identity equivalence's types from 2026-11-13 until they moved to `LibCubical/IdentityFiber.v`, taken by `IdentityFiber.v`, the same day; its `ty_subst1_shift` moved to `LibCubical/TermSubst.v`, taken by `SubstLaws.v`, on 2026-11-13 |
| `CartesianUniverses/IdentityTyping.v` | written | Angiuli et al., MSCS 2021, §2.7 (pp. 442–443); C3's `IdentityFibers.v`; the proofs were `LibCubical/IdentityTyping.v`'s until 2026-11-13; since then `LibCubical/IdentityTypingRow.v` at C4's row of the typing of the fibers of the identity, which proves its lemmas, its `fibX`, `fiberTy`, the laws its row takes and `IdentityEquivTyping.v`'s four laws of the identity equivalence's types moved to `IdentitySquare.v` |
| `CartesianUniverses/IdentityEquivTyping.v` | written | `LibCubical/IdentityEquivTypingRow.v` at C4's row of the typing of the identity equivalence, since 2026-11-13, which proves its lemmas; its four laws of the identity equivalence's types moved to `IdentityTyping.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443); C3's `IdentityEquiv.v`; the proofs are `LibCubical/IdentityEquivTyping.v`'s |
| `CartesianUniverses/RowIdentityTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C4's row of the typing of the fibers of the identity, with the identity function, the centre and the contraction, and the rules, laws and lemmas for `LibCubical/IdentityTypingRow.v` |
| `CartesianUniverses/RowIdentityEquivTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C4's row of the typing of Glue with its identity equivalence and `is_equiv`, and the rules and lemmas for `LibCubical/IdentityEquivTypingRow.v` |
| `CartesianUniverses/Inversion.v` | written | C3's `Injectivity.v`, its first two sections |
| `CartesianUniverses/KanSystems.v` | written | `LibCubical/KanSystemsRow.v` at C4's row of typing, since 2026-11-13, whose lemmas are `LibCubical/KanSystems.v`'s; C3's `KanSystems.v`; Angiuli et al., MSCS 2021, §2.10 (p. 447); at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it |
| `CartesianUniverses/KanTyping.v` | written | `LibCubical/KanTypingRow.v` at C4's row of the typing of compositions, since 2026-11-13, whose lemmas are `LibCubical/KanTyping.v`'s; C3's `KanTyping.v`; Angiuli et al., MSCS 2021, §2.10 (p. 447); its proofs are `LibCubical/KanTyping.v`'s since 2026-11-02; the paper's convention (§2.5, p. 441) types both sides of the equation, `Typing.v`'s rule its left side only |
| `CartesianUniverses/RowKanTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowCtxConv.v` with C1a's substitutions of cofibrations and entailed unifiers, C4's substitutions of dimensions, and the rules and lemmas for `LibCubical/KanTypingRow.v` |
| `CartesianUniverses/FillTyping.v` | written | `LibCubical/FillTypingRow.v`'s `Make` at C4's row of filling and coercion, since 2026-11-13, whose proofs were `LibCubical/FillTyping.v`'s from 2026-11-02; C3's `FillTyping.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442 and 444) |
| `CartesianUniverses/RowFillTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowKanTyping.v` with C1a's shift of a dimension, C4's filling, coercion and premises of `com`, and the rules and lemmas for `LibCubical/FillTypingRow.v` |
| `CartesianUniverses/TypingInversion.v` | written | C3's `TypingInversion.v`; Angiuli et al., MSCS 2021, §§2.1–2.11, 2.13 (pp. 435–451), equality reflection §2.4 (p. 439) |
| `CartesianUniverses/Functionality.v` | written | C3's `Functionality.v`, with the rules of the universes and codes; Angiuli et al., MSCS 2021, §2.5, the functionality principles (p. 441), for every variable at once, and §2.6 (p. 441) |
| `CartesianUniverses/ComPathTyping.v` | written | C3's `ComPathTyping.v`; Angiuli et al., MSCS 2021, §2.10 (p. 447); its proofs are LibCubical's, by the functor of `LibCubical/ComPathTypingRow.v` at `RowComPathTyping.v` since 2026-11-13 (`LibCubical/ComPathTyping.v`'s from 2026-11-02) |
| `CartesianUniverses/ComPiSigmaTyping.v` | written | C3's `ComPiSigmaTyping.v`; Angiuli et al., MSCS 2021, §2.7 (p. 442), §2.8 (p. 445), §2.9 (p. 446); its proofs are LibCubical's, by the functor of `LibCubical/ComPiSigmaTypingRow.v` at `RowComPiSigmaTyping.v` since 2026-11-13 (`LibCubical/ComPiSigmaTyping.v`'s from 2026-11-02) |
| `CartesianUniverses/ComPiSigmaSteps.v` | written | C3's `ComPiSigmaSteps.v`; Angiuli et al., MSCS 2021, §2.8 (p. 445), §2.9 (p. 446); its proofs are LibCubical's, by the functor of `LibCubical/ComPiSigmaStepsRow.v` at `RowComPiSigmaSteps.v` since 2026-11-13 |
| `CartesianUniverses/FiberTyping.v` | written | C3's `FiberTyping.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (p. 448), which type `contr_extend_partial` and `glue_to_fiber` without a derivation; its proofs are LibCubical's since 2026-11-02, by the functor of `LibCubical/FiberTypingRow.v` at `RowFiberTyping.v` since 2026-11-13, which also proves the laws of syntax the file proved before |
| `CartesianUniverses/RowFiberTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowIsEquivTyping.v` with C4's `contr_extend` and `glue_to_fiber`, their definitions, computations of substitution and dimension shift, and the laws, rules and lemmas of C4's judgments, for `LibCubical/FiberTypingRow.v` |
| `CartesianUniverses/WeakGlueTyping.v` | written | C3's `WeakGlueTyping.v`; Angiuli et al., MSCS 2021, §2.11 (p. 448); its proofs are LibCubical's, by the functor of `LibCubical/WeakGlueTypingRow.v` at `RowWeakGlueTyping.v` since 2026-11-13, which also proves the two laws of syntax the file proved before (`papp_shift_plam` in C4's form, with a premise C2's and C3's lacked) |
| `CartesianUniverses/RowWeakGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowFiberTyping.v` with C4's `wglue`, its definition, computations of dimension substitution and shift, and the laws, rules and lemmas of C4's judgments, for `LibCubical/WeakGlueTypingRow.v` |
| `CartesianUniverses/ComGlueTyping.v` | written | C3's `ComGlueTyping.v`; Angiuli et al., MSCS 2021, §2.7 (p. 443), §2.11 (pp. 448–449), which derive no typing of the equation's right side; its proofs are LibCubical's, by the functor of `LibCubical/ComGlueTypingRow.v` at `RowComGlueTyping.v` since 2026-11-13 (`LibCubical/ComGlueTyping.v`'s from 2026-11-02) since 2026-11-02, and `entails_all_shift` is C1a's, in `CartesianInterval/NormalEquiv.v` |
| `CartesianUniverses/RowComGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowWeakGlueTyping.v` with C4's `icom_glue` and `com_glue`, their definitions, the computations of substitution of one dimension at Glue types and `unglue`, and the laws, rules and lemmas of C4's judgments, for `LibCubical/ComGlueTypingRow.v` |
| `CartesianUniverses/RowComPiSigmaTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComGlueTyping.v` with C4's computations of substitution of one dimension at Π and Σ types and their terms, the definitions of `com_sigma` and `com_pi`, and the laws, rules and lemmas of C4's judgments, for `LibCubical/ComPiSigmaTypingRow.v` |
| `CartesianUniverses/RowComPathTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPiSigmaTyping.v` with C4's `com_path` and its parts, their definitions and computations under substitution of dimensions, and the laws, rules and lemmas of C4's judgments, for `LibCubical/ComPathTypingRow.v`; `RowComPiSigmaSteps.v` extends it |
| `CartesianUniverses/RowComPiSigmaSteps.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPathTyping.v` with C4's computations of substitution of terms through `com`, application, variables and `abort`, and the laws, rules and lemmas of its syntax and judgments, for `LibCubical/ComPiSigmaStepsRow.v` |
| `CartesianUniverses/GlueTyping.v` | written | `LibCubical/GlueTypingRow.v` at C4's row of the typing of Glue, since 2026-11-13, whose lemmas were `LibCubical/GlueTyping.v`'s, but `glue_inv`, until it was folded into the functor on 2026-11-13; C3's `GlueTyping.v`, without its `ty_subst1_shift` (`SubstLaws.v`'s since 2026-11-13); Angiuli et al., MSCS 2021, §2.11, the rules of Glue types (p. 447) |
| `CartesianUniverses/CircleTyping.v` | written | C3's `CircleTyping.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4), Fig. 11 (p. 21), the model's equation on `fhcom`; the proofs of the right sides are `LibCubical/CircleTyping.v`'s |
| `CartesianUniverses/IsEquivTyping.v` | written | `LibCubical/IsEquivTypingRow.v` at C4's row of the typing of `is_equiv`, since 2026-11-13, which proves its lemmas; its three laws of `is_equiv` under single substitution moved to `IdentitySquare.v`; Angiuli et al., MSCS 2021, §2.7 (p. 443); the proofs are `LibCubical/IsEquivTyping.v`'s |
| `CartesianUniverses/RowIsEquivTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C4's row of the typing of the identity equivalence with its universes, and the rules and lemmas for `LibCubical/IsEquivTypingRow.v` |
| `CartesianUniverses/ComUTyping.v` | written | Angiuli et al., MSCS 2021, §2.12 (p. 450); the proofs are `LibCubical/ComUTyping.v`'s |
| `CartesianUniverses/CodeInversion.v` | written | C3's `TypingInversion.v`, the form of its inversions; Angiuli et al., MSCS 2021, §2.12 (pp. 449–450); D3's `DeclarativeTyping.v` |
| `CartesianUniverses/Presupposition.v` | written | C3's `Presupposition.v`, without its invariant on path abstractions; Angiuli et al., MSCS 2021, §§2.1–2.13 (pp. 435–451) |
| `CartesianUniverses/NormalForms.v` | written | C3's `NormalForms.v`, with normal codes and the decodings of neutral codes |
| `CartesianUniverses/Shapes.v` | written | C3's `Shapes.v`, with the shape of a decoding read off its code |
| `CartesianUniverses/ConstSystems.v` | written | C3's `ConstSystems.v` |
| `CartesianUniverses/Domain.v` | written | C3's `Domain.v`; C4-SNe's `Domain.v` for codes read as their decodings |
| `CartesianUniverses/Abstraction.v` | written | C4's `vcom_el` (`Evaluation.v`), whose substitution of term variables by paths it replaces; C3 has no universes |
| `CartesianUniverses/Evaluation.v` | written | C3's `Evaluation.v`; C4-SNe's `Evaluation.v` for codes; the universes' equations of C4's `Typing.v` (`TE_El_*`, `E_lift_*`, `E_com_U`), and `E_cglue_face` for the readback of Glue codes |
| `CartesianUniverses/EvalExamples.v` | written | C3's examples in its `Evaluation.v`; the universes' equations of C4's `Typing.v` |
| `CartesianUniverses/FuelOrder.v` | written | C3's `FuelOrder.v`; Abel, habilitation thesis, §3.2 (p. 21) |
| `CartesianUniverses/Fuel.v` | written | C3's `Fuel.v`; Abel, habilitation thesis, §3.2 (p. 21) |
| `CartesianUniverses/ReadingLaws.v` | written | C3's `ReadingLaws.v`; since 2026-11-13 `vunglue_at_env`, moved from `Computations.v` |
| `CartesianUniverses/ReadingReq.v` | written | C3's `ReadingReq.v`, with codes |
| `CartesianUniverses/RenLaws.v` | written | C3's `RenLaws.v`; Abel, habilitation thesis, §3.2 (p. 21), which renames nothing |
| `CartesianUniverses/EvalRen.v` | written | C3's `EvalRen.v`; Abel, habilitation thesis, §3.2 (p. 21), which renames nothing |
| `CartesianUniverses/StageLaws.v` | written | C3's `StageLaws.v` |
| `CartesianUniverses/EvalStageExt.v` | written | C3's `EvalStageExt.v` |
| `CartesianUniverses/EvalStage.v` | written | C3's `EvalStage.v` |
| `CartesianUniverses/Similarity.v` | written | C3's `Similarity.v`; Abel, habilitation thesis, §3.5 (p. 26, footnote 8) |
| `CartesianUniverses/EvalSimilar.v` | written | C3's `EvalSimilar.v` |
| `CartesianUniverses/Computations.v` | written | C3's `Computations.v`; Abel, habilitation thesis, §3.2 (p. 21); since 2026-11-13 `LibCubical/ComputationsRow.v` at C4's row of the computations, which gives its definitions and lemmas, its `vunglue_at_env` moved to `ReadingLaws.v` |
| `CartesianUniverses/RowComputations.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C4's row of the computations of normalization by evaluation, with C1a's stages, C4's readings, evaluation and readback, and the laws for `LibCubical/ComputationsRow.v` |
| `CartesianUniverses/NbePerS1.v` | written | C3's `NbePerS1.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) |
| `CartesianUniverses/NbePer.v` | written | C3's `NbePer.v`; McTT `theories/Core/Semantic/PER/Definitions.v` at `2643df3` (MIT), `per_univ_elem_core` and `per_univ_elem`; at Glue types the equivalences related at `equiv` (`Equivalences.v`) |
| `CartesianUniverses/NbeRelations.v` | written | split from C4's `NbePer.v`, whose row gives its sources |
| `CartesianUniverses/NbePerLevels.v` | written | McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3` (MIT), `per_univ_elem_cumu` and `per_univ_elem_cumu_ge` |
| `CartesianUniverses/NbePerIrrel.v` | written | McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3` (MIT), `per_univ_elem_right_irrel` |
| `CartesianUniverses/NbePerUnfold.v` | written | none: written here |
| `CartesianUniverses/NbeS1Laws.v` | written | C3's `NbeS1Laws.v` |
| `CartesianUniverses/NbePerSym.v` | written | McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3` (MIT), `per_univ_elem_sym`; C3's `NbePerLaws.v` |
| `CartesianUniverses/NbePerTrans.v` | written | McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3` (MIT), `per_univ_elem_left_irrel` and `per_univ_elem_cross_irrel` |
| `CartesianUniverses/NbePerTransitivity.v` | written | McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3` (MIT), `per_univ_elem_trans` |
| `CartesianUniverses/NbeRegular.v` | written | C3's `NbeRegular.v` |
| `CartesianUniverses/NbeRegularRead.v` | written | C3's `NbeRegular.v`; moved out of C4's `NbeRegular.v` |
| `CartesianUniverses/NbeExtReadings.v` | written | C3's `NbeSimS1.v` and `NbeSimGlue.v` |
| `CartesianUniverses/NbePerExt.v` | written | C3's `NbePerExt.v` |
| `CartesianUniverses/NbePerLaws.v` | written | McTT `theories/Core/Semantic/PER/Lemmas.v` at `2643df3` (MIT), `per_univ_elem_sym` and `per_univ_elem_trans` at a universe |
| `CartesianUniverses/NbeShiftLaws.v` | written | C3's `NbePerShift.v` |
| `CartesianUniverses/NbeShiftCodes.v` | written | C3's `NbePerShiftGlue.v` |
| `CartesianUniverses/NbeShiftNat.v` | written | C3's `NbePerShiftGlue.v` |
| `CartesianUniverses/NbePerShift.v` | written | C3's `NbePerShift.v` and `NbePerShiftGlue.v` |
| `CartesianUniverses/NbeRenLaws.v` | written | C3's `NbePerRen.v` and `NbeS1Order.v`, `cs1_ren` |
| `CartesianUniverses/NbePerRen.v` | written | C3's `NbePerRen.v` |
| `CartesianUniverses/NbeCofReadings.v` | written | C3's `NbeCofinalGlue.v` |
| `CartesianUniverses/NbeCofS1.v` | written | C3's `NbeS1Order.v`, `cs1_cle` |
| `CartesianUniverses/NbePerCof.v` | written | C3's `NbeCofinal.v`, `NbeCofinalGlue.v` |
| `CartesianUniverses/NbeCofLevels.v` | written | C3's `NbeCofinal.v` |
| `CartesianUniverses/NbeSimClo.v` | written | C3's `NbeSimClo.v` |
| `CartesianUniverses/NbeSimNe.v` | written | C3's `NbeSimNe.v` |
| `CartesianUniverses/NbeSimS1.v` | written | C3's `NbeSimS1.v`, and `NbeSimGlue.v`'s `cnf_sim` and `rnfs_sim` |
| `CartesianUniverses/NbeSimDir.v` | written | C3's `NbeSim.v` |
| `CartesianUniverses/NbePerSim.v` | written | C3's `NbeSim.v` and `NbeSimGlue.v` |
| `CartesianUniverses/NbeSimLevels.v` | written | C3's `NbeSim.v` |
| `CartesianUniverses/NbeAgree.v` | written | C3's `NbeGlue.v` |
| `CartesianUniverses/NbeReflect.v` | written | C3's `NbeGlue.v` |
| `CartesianUniverses/NbeReflectBool.v` | written | C3's `NbeGlueBool.v` |
| `CartesianUniverses/NbeS1Agree.v` | written | C3's `NbeS1Agree.v` |
| `CartesianUniverses/NbeReflectS1.v` | written | C3's `NbeGlueS1.v` |
| `CartesianUniverses/NbeRbS1.v` | written | C3's `NbeGlueS1.v` |
| `CartesianUniverses/NbeReflectU.v` | written | C4's `urel` (`NbePer.v`); C3 has no universes |
| `CartesianUniverses/NbeNeApp.v` | written | C3's `NbeNeApp.v` |
| `CartesianUniverses/NbeNePath.v` | written | C3's `NbeNePath.v` |
| `CartesianUniverses/NbeNePair.v` | written | C3's `NbeNePair.v` |
| `CartesianUniverses/NbeRbPi.v` | written | C3's `NbeGluePi.v` |
| `CartesianUniverses/NbeRbPath.v` | written | C3's `NbeGluePath.v` |
| `CartesianUniverses/NbeRbGlue.v` | written | C3's `NbeGlueGlue.v` |
| `CartesianUniverses/NbeRbEl.v` | written | C4's `teq_el_l`, `teq_el_r` and `teq_ne` (`NbePer.v`), and C3's `NbeGlueBool.v`; C3 has no decodings |
| `CartesianUniverses/NbeReflectUnfold.v` | written | C4's `crefl_at` and `cglue_at` (`NbeReflect.v`); C3's statements at a type need no such move |
| `CartesianUniverses/NbeReflectNe.v` | written | C4's `teq_ne` (`NbePer.v`); C3 has no codes |
| `CartesianUniverses/NbeRbSigma.v` | written | C3's `NbeNePair.v` and `NbeGlueSigma.v` |
| `CartesianUniverses/NbeReflectPath.v` | written | C3's `NbeGluePath.v` |
| `CartesianUniverses/NbePathEnds.v` | written | C3's `NbeNePath.v` |
| `CartesianUniverses/NbeGluePath.v` | written | C3's `NbeGluePath.v` |
| `CartesianUniverses/NbeReflectPi.v` | written | C3's `NbeGluePi.v` |
| `CartesianUniverses/NbeReflectSigma.v` | written | C3's `NbeGlueSigma.v` |
| `CartesianUniverses/NbeSigmaClause.v` | written | C3's `NbeNePair.v` |
| `CartesianUniverses/NbeSigmaSndAt.v` | written | C4's `NbeReflectPi.v` |
| `CartesianUniverses/NbeSigmaGlue.v` | written | C3's `NbeGlueSigma.v` |
| `CartesianUniverses/NbeSigmaGlueSnd.v` | written | C4's `NbeReflectPi.v` |
| `CartesianUniverses/NbeSigmaRen.v` | written | C4's `NbeReflectPi.v` |
| `CartesianUniverses/NbeSigmaRel.v` | written | C3's `NbeGlueSigma.v` |
| `CartesianUniverses/NbeNeUnglue.v` | written | C3's `NbeNeUnglue.v` |
| `CartesianUniverses/NbeReflectGlue.v` | written | C3's `NbeGlueGlueRefl.v` |
| `CartesianUniverses/NbeGlueGlue.v` | written | C3's `NbeGlueGlueRefl.v` |
| `CartesianUniverses/NbeStat.v` | written | C3's statements at a type (`NbeGlue.v`); C4's at every derivation from a closure |
| `CartesianUniverses/NbeStatPi.v` | written | `NbeStat.v`, at `Π` and `Σ` |
| `CartesianUniverses/NbeStatGlue.v` | written | `NbeStat.v`, at path types, Glue types and neutral codes |
| `CartesianUniverses/NbeStatTeq.v` | written | C3's statements at a type (`NbeGlue.v`); the induction on `teq_` |
| `CartesianUniverses/NbeCtx.v` | written | C3's `NbeCtx.v`; McTT `theories/Core/Semantic/PER/Definitions.v` at `2643df3` (MIT), `per_ctx_env` |
| `CartesianUniverses/NbeSubst.v` | written | C3's `NbeSubst.v`, related substitutions and their laws to the Kripke law |
| `CartesianUniverses/NbeSubstWk.v` | written | C3's `NbeSubst.v`, from weakening on, with its laws of `cper` at renamed types and along similar and cofinal computations |
| `CartesianUniverses/NbeSemJudg.v` | written | C3's `NbeSemJudg.v` and `NbeSemVar.v`, the judgments, their rules of equivalence and conversion and the rule of variables; McTT `theories/Core/Completeness/LogicalRelation/Definitions.v` at `2643df3` (MIT), `rel_exp_under_ctx` |
| `CartesianUniverses/NbeSemComplete.v` | written | C3's `NbeSemJudg.v`, the environment of a context and completeness from semantic equality |
| `CartesianUniverses/NbePerLeft.v` | written | C4's relations indexed by their elements' relation (`NbePer.v`); `NbeRbPi.v`'s `creflect_rel` at every level |
| `CartesianUniverses/NbeSemForm.v` | written | C3's `NbeSemForm.v`, the rules of `bool`, Π and Σ formation, context conversion and absurd and split hypotheses |
| `CartesianUniverses/NbeBeta.v` | written | C3's `NbeBeta.v`, evaluated applications and β up to cofinality |
| `CartesianUniverses/NbeSemMotive.v` | written | C3's `NbeSemMotive.v`, related substitutions weakened and lifted on one side and the family at a term, at its judgment's level, and at a named level |
| `CartesianUniverses/NbeSemPi.v` | written | C3's `NbeSemPi.v`, the rules of λ, application, β and η, with the relation at Π read from any derivation |
| `CartesianUniverses/NbeSemSigmaRel.v` | written | C3's `NbeSemSigma.v`, projections of evaluated terms and pairs, with the relation at Σ read from any derivation |
| `CartesianUniverses/NbeSemSigma.v` | written | C3's `NbeSemSigma.v`, the rules of pairs, projections, their computation rules and η |
| `CartesianUniverses/NbeSemDsubst.v` | written | C3's `NbeSemPath.v`, its first sections: the relations at equal environments and stages and at a type substituted in its dimensions, and related substitutions along a substitution of dimensions |
| `CartesianUniverses/NbeSemPath.v` | written | C3's `NbeSemPath.v`, formation of path types, application at a dimension and the endpoints, with the relation at a path type read from any derivation |
| `CartesianUniverses/NbePlam.v` | written | C3's `NbePlam.v`, path abstractions applied at a dimension, paths from their lines and η-expansions |
| `CartesianUniverses/NbeSemPathLam.v` | written | C3's `NbeSemPathLam.v`, the rules of path abstraction, its congruence, path β and path η |
| `CartesianUniverses/NbeSemS1.v` | written | C3's `NbeSemS1.v`, the rules of the circle's formation, `base` and `loop`, with `cper` at the circle read through `teq_s1` |
| `CartesianUniverses/NbeCperStat.v` | written | C3's `NbeReify.v`, `NbePerShift.v` and `NbeSemMotive.v`, reflection, gluing, readback and shifts at `cper`, read from `teq_stat_levels`, and the relation at `bool` at constants |
| `CartesianUniverses/NbeNeIf.v` | written | C3's `IfReadings.v` and `NbeNeIf.v`, the readings of `if` at a constant scrutinee |
| `CartesianUniverses/NbeNeIfStuck.v` | written | C3's `NbeNeIf.v`, the readings of `if` at a neutral scrutinee, split from `NbeNeIf.v` |
| `CartesianUniverses/NbeSemIfStage.v` | written | C3's `NbeSemIfStage.v`, the rule of `if` stage by stage, the motive at a named level |
| `CartesianUniverses/NbeSemIf.v` | written | C3's `NbeSemIf.v`, congruence of `if` and its computation rules |
| `CartesianUniverses/NbeSplit.v` | written | C3's `NbeSplit.v`, the readings of an evaluated split and gluing at a split |
| `CartesianUniverses/NbeSemSplit.v` | written | C3's `NbeSemSplit.v`, the rules of splits: typing, the readings where either cofibration is entailed, η and congruence |
| `CartesianUniverses/NbeNeS1ind.v` | written | C3's `S1indReadings.v` and `NbeNeS1ind.v`, the readings of `s1ind` at `base` and at `loop` at a variable |
| `CartesianUniverses/NbeNeS1indStuck.v` | written | C3's `NbeNeS1ind.v`, the readings of `s1ind` at a normal form that selects no branch, split from `NbeNeS1ind.v` |
| `CartesianUniverses/NbeSemS1indStage.v` | written | C3's `NbeSemS1indStage.v`, the rule of `s1ind` at a stage where the scrutinees read `base`, the motive at a named level |
| `CartesianUniverses/NbeSemS1indNe.v` | written | C3's `NbeSemS1indNe.v`, the rule of `s1ind` at a stage where the scrutinees read a normal form that selects no branch; C3's `NbeKanFiber.v`'s `cper_dshift` |
| `CartesianUniverses/NbeSemS1indLoop.v` | written | C3's `NbeSemS1indLoop.v`, the rule of `s1ind` at a stage where the scrutinees read `loop`; C3's `NbeNePath.v`'s `comp_eq_papp_shift` |
| `CartesianUniverses/NbeSemS1ind.v` | written | C3's `NbeSemS1ind.v`, the computation rules of `s1ind` at `base` and `loop`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianUniverses/NbeDecode.v` | written | C4's `teq_el_l`, `teq_el_r` and `teq_ne` (`NbePer.v`) and `univ_rel`; C3 has no universes |
| `CartesianUniverses/NbeUnatStages.v` | written | C4's `unat` (`NbePer.v`), at the hypotheses of `crefl_at` and `cglue_at` (`NbeReflect.v`) at a universe; C3 has no universes |
| `CartesianUniverses/NbeSemEl.v` | written | C4's `urel` (`NbePer.v`) and `teq_decode_urel` (`NbeDecode.v`), the rules `W_U`, `W_El` and `TE_El` of C4's `Typing.v`; C3 has no universes |
| `CartesianUniverses/NbeSemCodes.v` | written | C4's `urel` (`NbePer.v`) and `NbeSemEl.v`, the rules `T_cbool`, `T_cs1`, `T_cU`, `TE_El_bool`, `TE_El_s1` and `TE_El_U` of C4's `Typing.v`; C3 has no universes |
| `CartesianUniverses/NbeUrbCodes.v` | written | C4's `readback_code` (`Evaluation.v`) and `urb_rel` (`NbePer.v`), after C4's `NbeRbPi.v` (`crbty_pi_of`); C3 has no universes |
| `CartesianUniverses/NbeSemElCodes.v` | written | C4's `urel`, `unat` (`NbePer.v`) and `teq_decode` (`NbeDecode.v`), the rules `TE_El_pi`, `TE_El_sigma` and `TE_El_path` of C4's `Typing.v`; C3 has no universes |
| `CartesianUniverses/NbeSemCodesPi.v` | written | C4's `urel`, `unat` (`NbePer.v`), `NbeUrbCodes.v` and `NbeSemElCodes.v`, the rules `E_cpi` and `E_csigma` of C4's `Typing.v`; C3 has no universes |
| `CartesianUniverses/NbeSemCodesPath.v` | written | C4's `readback_code` (`Evaluation.v`), `NbeSemCodesPi.v` and `NbeSemPath.v`, after C4's `NbeRbPath.v` (`crbty_path_of`), the rule `E_cpath` of C4's `Typing.v`; C3 has no universes |
| `CartesianUniverses/NbeSemLiftCon.v` | written | C4's `rlift` (`Domain.v`), `cper_ccof` (`NbeSubstWk.v`) and `NbeSemCodes.v`, the rules `E_lift_bool`, `E_lift_s1` and `E_lift_U` of C4's `Typing.v`; C3 has no universes |
| `CartesianUniverses/NbeLiftReadings.v` | written | C4's `ty_lift` and `rlift` (`Domain.v`), `eval_le` (`Fuel.v`) and the cofinal order of readings (`NbeCofReadings.v`); C3 has no universes |
| `CartesianUniverses/NbePerLift.v` | written | C4's `teq_` (`NbePer.v`), `NbeLiftReadings.v`, `teq_cof_lvl` (`NbeCofLevels.v`) and `creflect_rel_lvl` (`NbePerLeft.v`); C3 has no universes |
| `CartesianUniverses/NbeSemElLift.v` | written | C4's `csem_el_lvl` (`NbeSemEl.v`) and `NbePerLift.v`, the rule `TE_El_lift` of C4's `Typing.v`; C3 has no universes |
| `CartesianUniverses/NbeSemClift.v` | written | C4's `urel` (`NbePer.v`), `NbeLiftReadings.v`, `teq_lift_lr` (`NbePerLift.v`), `teq_cumu` (`NbePerLevels.v`) and `LiftReadback.v`, the rule `E_clift` of C4's `Typing.v`; C3 has no universes |
| `CartesianUniverses/NbeSemLiftCodes.v` | written | C4's `csem_cpi`, `csem_csigma` (`NbeSemCodesPi.v`), `csem_cpath` (`NbeSemCodesPath.v`), `csem_clift` (`NbeSemClift.v`) and `ccof_clift_ccon` (`NbeSemLiftCon.v`), the rules `E_lift_pi`, `E_lift_sigma` and `E_lift_path` of C4's `Typing.v`; C3 has no universes |
| `CartesianUniverses/NbeUnglueCross.v` | written | C3's `NbeUnglueCross.v`, and C3's `cper_equiv_app` (`NbeSemGlueTy.v`) |
| `CartesianUniverses/NbeSemGlueTy.v` | written | C3's `NbeSemGlueTy.v`; C4's `NbeSemForm.v` for the relations at the parts, and `tself_equiv_lower` and `cteq_equiv_parts` (`NbeEquivLower.v`) for the equivalences |
| `CartesianUniverses/NbeGlueStages.v` | written | C4's `csem_ty_lvl_glue` (`NbeSemGlueTy.v`), stated for closures |
| `CartesianUniverses/NbeGlueEval.v` | written | C3's `NbeGlueEval.v` |
| `CartesianUniverses/NbeSemUnglue.v` | written | C3's `NbeSemUnglue.v` |
| `CartesianUniverses/NbeSemGlue.v` | written | C3's `NbeSemGlue.v` |
| `CartesianUniverses/NbeSemCodesGlue.v` | written | C4's `NbeSemCodesPi.v`, `NbeSemCodesPath.v`, `NbeSemElCodes.v` and `NbeSemLiftCodes.v`, at the Glue types of `NbeSemGlueTy.v`; C3 has no universes |
| `CartesianUniverses/NbeGlueReadings.v` | written | C4's Evaluation.v at codes of Glue types, NbeSemElCodes.v's `cenv_cof_ccon` and NbeSemLiftCon.v's `ccof_clift_ccon`; C3 has no universes |
| `CartesianUniverses/NbeGlueCodes.v` | written | C4's `urel` and `unat` (`NbePer.v`), following `univ_ccon_lvl` and `unat_ccon_lvl` (`NbeSemCodesPi.v`) and `unat_shift_at` (`NbeUnatStages.v`); C3 has no universes |
| `CartesianUniverses/NbeComStage.v` | written | C3's `NbeComStage.v` |
| `CartesianUniverses/NbeComRead.v` | written | C3's `NbeComRead.v` |
| `CartesianUniverses/NbeComBool.v` | written | C3's `NbeComBool.v` |
| `CartesianUniverses/NbeSemComPrem.v` | written | C3's `NbeSemComPrem.v` |
| `CartesianUniverses/NbeSemComBool.v` | written | C3's `NbeSemComBool.v` |
| `CartesianUniverses/NbeModelInstance.v` | written | LibCubical's `NbeModel.v` and `NbeKan.v`, at C4's definitions and lemmas |
| `CartesianUniverses/NbeKanBool.v` | written | C3's `NbeKanBool.v` |
| `CartesianUniverses/NbeKanU.v` | written | C4's `NbeKanBool.v`; C3 has no universes |
| `CartesianUniverses/NbeSplitFun.v` | written | C4's `NbeSplit.v` |
| `CartesianUniverses/NbeKanUFun.v` | written | C4's `NbeSplit.v` and `NbeKanU.v`; C3 has no universes |
| `CartesianUniverses/NbeKanUHyps.v` | written | C4's `ceenv_ren_shift` (`NbeNeApp.v`) and `comp_eq_eval_kripke` (`NbeSubst.v`); C3 has no universes |
| `CartesianUniverses/NbeKanUCong.v` | written | C4's `csem_cglue` (`NbeSemCodesGlue.v`), its premises at a substitution read from `NbeKanUHyps.v`'s bundle at every renaming and stage, with `NbeKanU.v`'s boundary clauses for the parts; C3 has no universes |
| `CartesianUniverses/NbeKanUniv.v` | written | C4's `ckan_at_bool` (`NbeKanBool.v`), with `NbeKanUCong.v`'s congruence and `NbeKanU.v`'s boundary clauses; C3 has no universes |
| `CartesianUniverses/NbeKanLineUniv.v` | written | C3's `NbeKanLineAll.v` (`ckan_line_head_r`, `ckan_line_s1`), restated at a level, with the case at the universes from `NbeKanUniv.v`; C3 has no universes |
| `CartesianUniverses/NbeKanClause.v` | written | C4's definitions moved from `NbePer.v`, `NbeRegular.v`, `NbeSimClo.v`, `NbeComStage.v`, `NbeKanRel.v`, `NbeCofReadings.v` and `NbeComEl.v`; C3's `creg`, `cereg`, `comp_eq`, `csim`, `ctube`, `ceenv`, `ccof`, `cenv_cof` and `cclo_sim`; C3 has no universes |
| `CartesianUniverses/NbeKanRel.v` | written | C4's `ckan_at` (`NbeKan.v`), over a family of derivations, and `cper_iff` (`NbeCtx.v`); C3 has no universes |
| `CartesianUniverses/NbePerSelf.v` | written | C4's `teq_irrel` (`NbePerIrrel.v`), whose inversions it follows; C3 has no levels |
| `CartesianUniverses/NbePerLower.v` | written | C4's `teq_irrel` (`NbePerIrrel.v`), whose induction it follows; C3 has no levels |
| `CartesianUniverses/NbeKanLineEl.v` | written | C4's former `cuniv_all_ukan` (`NbeKanCode.v` until Norm part (n3d8h1c3)), whose move of the generic point it follows, C4's `ckan_at_el_any` (`NbeKanElNe.v`) and `teq_lower` (`NbePerLower.v`); C3 has no universes; `ckan_line_ckv_el`, the case from `ckv`'s clause at decodings, added by Norm part (n3d8g7c5b3b2); `ckan_line_el_r`, by C4's `ckan_at_sym` (`NbeKanSelf.v`), added by Norm part (n3d8g7c5b3c1) |
| `CartesianUniverses/NbeKanLineAll.v` | written | C3's `NbeKanLineAll.v` (CartesianCircle), with C4's levels, by cumulativity of the predicate, and the cases at the universes, at one level by the relation at a universe, and at decodings, from `NbeKanLineEl.v`; the size of a type as C3's `NormalForms.v`'s, with the universes and decodings; the hypothesis at the universes dropped at types without one (`ty_univ_free`), new |
| `CartesianUniverses/NbeKanLineEq.v` | written | C3's `NbeKanLineEq.v` (CartesianCircle), with C4's levels: transitivity along a line at a level asks the middle pair equal there, and `ckanv` holds at every level; `ckan_at_trans` through C4's `ckan_prem_sym` and `ckan_prem_trans` (`NbeKanSelf.v`), whose `ckan_at_sym` C4 already has |
| `CartesianUniverses/NbeSemEquiv.v` | written | C3's `NbeSemEquiv.v` (CartesianCircle), unchanged but for C4's names and the path type of `csem_contr_fam`'s family, a lemma of its own (`csem_contr_path`); C4's `csem_var` is in `NbeSemJudg.v`, which C3's `NbeSemVar.v` adds |
| `CartesianUniverses/NbeSemCom.v` | written | C3's `NbeSemCom.v` (CartesianCircle), with C4's levels: the Kan predicate at the level at which the line's sides are equal, the hypotheses of `ckan_line_ckv` (`NbeKanLineAll.v`) as premises of the rules but the congruence, and C4's `csem_shift` (`NbeSemDsubst.v`) in place of C3's `csub_per_shift` |
| `CartesianUniverses/NbeSemComTypes.v` | written | C3's `NbeSemComTypes.v` (CartesianCircle), with `E_com_U` by `ccof_com_u`, and the hypotheses of `ckan_line_ckv` (`NbeKanLineAll.v`) as premises; Angiuli et al., MSCS 2021, §2.8 (p. 445), §2.9 (p. 446), §2.10 (p. 447) |
| `CartesianUniverses/NbeKanFill.v` | written | C3's `NbeKanFill.v` |
| `CartesianUniverses/NbeKanSigmaLaws.v` | written | C3's `NbeKanSigmaLaws.v` |
| `CartesianUniverses/NbeKanSigma.v` | written | C3's `NbeKanSigma.v` |
| `CartesianUniverses/NbeKanPiLaws.v` | written | C3's `NbeKanPiLaws.v` |
| `CartesianUniverses/NbeKanPiBody.v` | written | C3's `NbeKanPiBody.v` |
| `CartesianUniverses/NbeKanPi.v` | written | C3's `NbeKanPi.v` |
| `CartesianUniverses/NbeKanPathLaws.v` | written | C3's `NbeKanPathLaws.v` |
| `CartesianUniverses/NbeKanPath.v` | written | C3's `NbeKanPath.v` |
| `CartesianUniverses/NbeKanLine.v` | written | C3's `NbeKanLine.v` |
| `CartesianUniverses/NbeKanLinePi.v` | written | C3's `NbeKanLinePi.v` |
| `CartesianUniverses/NbeKanS1Read.v` | written | C3's `NbeKanS1Read.v` |
| `CartesianUniverses/NbeKanS1Coh.v` | written | C3's `NbeKanS1Coh.v` |
| `CartesianUniverses/NbeKanS1.v` | written | C3's `NbeKanS1.v` |
| `CartesianUniverses/NbeKanGlueOn.v` | written | C3's `NbeKanGlueOn.v` |
| `CartesianUniverses/NbeKanFiber.v` | written | C3's `NbeKanFiber.v` |
| `CartesianUniverses/NbeKanWglue.v` | written | C3's `NbeKanWglue.v`, with C4's `csem_glue` (`NbeSemGlue.v`) for the case off the cofibration |
| `CartesianUniverses/NbeKanContr.v` | written | C3's `NbeKanContr.v`, reading the contraction by `cper_sigma_iff` and `cper_path_iff`; Angiuli et al., MSCS 31 (2021), §2.7, pp. 442–443 |
| `CartesianUniverses/NbeLineStage.v` | written | C3's `NbeLineStage.v`, but for the laws of cofibrations it moved to `CartesianInterval/StageDecisions.v` and for `cper_unshift`, which is `cper_shift_dvar` (`NbeKanWglue.v`) |
| `CartesianUniverses/NbeKanWtube.v` | written | C3's `NbeKanWtube.v`, without the equality of the lines of `B`, which C4's relations do not ask |
| `CartesianUniverses/NbeKanWhcom.v` | written | C3's `NbeKanWhcom.v`, and C3's `cper_shift_comp` (`NbeNeUnglue.v`) |
| `CartesianUniverses/NbeKanWeak.v` | written | C3's `NbeKanWeak.v`, with the hypotheses of C4's `cper_glue_at` (`NbeKanWglue.v`) |
| `CartesianUniverses/NbeKanGlueUng.v` | written | C3's `NbeKanGlueUng.v`, reading the interchange clause by inverting `teq_glue` |
| `CartesianUniverses/NbeKanIcomPrem.v` | written | C3's `NbeKanIcomPrem.v` |
| `CartesianUniverses/NbeLineInstance.v` | written | C3's `NbeLineInstance.v` |
| `CartesianUniverses/NbeKanIcomB.v` | written | C3's `NbeKanIcomB.v` |
| `CartesianUniverses/NbeKanIcomTube.v` | written | C3's `NbeKanIcomTube.v` |
| `CartesianUniverses/NbeKanIcomFib.v` | written | C3's `NbeKanIcomFib.v`, with the clause of C4's relation at Σ on second projections, by `cper_kripke` |
| `CartesianUniverses/NbeKanIcomW.v` | written | C3's `NbeKanIcomW.v`, with the premises of C4's `cper_wglue` (`NbeKanWeak.v`) |
| `CartesianUniverses/NbeKanIcomX.v` | written | C3's `NbeKanIcomX.v`, with the fiber type equal to itself, as C4's `cper_glue_to_fiber` (`NbeKanIcomFib.v`) asks |
| `CartesianUniverses/NbeKanIcom.v` | written | C3's `NbeKanIcom.v`, with the premises of C4's `cper_wglue` and `cper_glue_l_at` |
| `CartesianUniverses/NbeKanIcomAlign.v` | written | C3's `NbeKanIcomAlign.v`, with the lines of `T` equal read from the Glue lines' by `cteq_glue_on_r` (`NbeKan.v`) |
| `CartesianUniverses/NbeKanAlignTube.v` | written | C3's `NbeKanAlignTube.v`, with C4's PER laws and `cper_split`, which ask no equal types |
| `CartesianUniverses/NbeKanAlign.v` | written | C3's `NbeKanAlign.v`, with C4's PER laws and `cper_split`, without C3's line at the identity |
| `CartesianUniverses/NbeKanExt.v` | written | C3's `NbeKanExt.v`, with the moves of `cper_move` (`NbeKanFill.v`) and `cteq_eenv` (`NbeSemDsubst.v`) |
| `CartesianUniverses/NbeKanCof.v` | written | C4's `NbeKanExt.v`, with the cofinal moves of `teq_cof_lvl` (`NbeCofLevels.v`); C3 has no universes |
| `CartesianUniverses/NbeKanSim.v` | written | C4's `NbeKanCof.v`, with the moves of `teq_sim_lvl` (`NbeSimLevels.v`) at the identity renaming; C3 has no universes |
| `CartesianUniverses/NbeKanPiAny.v` | written | C4's `NbeKanGlueAny.v`; C3 has no universes |
| `CartesianUniverses/NbeKanSigmaAny.v` | written | C4's `NbeKanPiAny.v`; C3 has no universes |
| `CartesianUniverses/NbeKanCodePi.v` | written | C4's `NbeKanCon.v`, `NbeKanUGlueOff.v`; C3 has no universes |
| `CartesianUniverses/NbeKanPathAny.v` | written | C4's `NbeKanPiAny.v`; C3 has no universes |
| `CartesianUniverses/NbeKanCodePath.v` | written | C4's `NbeKanCodePi.v`; C3 has no universes |
| `CartesianUniverses/NbeKanInst.v` | written | Abel's habilitation thesis §3.5, as C3's `SubstOrder.v` cites it, for the extensional equality; `teq_sb_lvl` at a term and variables |
| `CartesianUniverses/NbeKanMove.v` | written | proof moved from C4's `NbeKanSim.v`, over a relation of environments in a direction |
| `CartesianUniverses/NbeKanSame.v` | written | by induction on `clsame`, from the moves of C4's `NbeKanCof.v` and `NbeKanSim.v`; C3 has no universes |
| `CartesianUniverses/NbeKanStages.v` | written | from C4's `NbeCofReadings.v`'s `ucl_cof`, the clause read at the identity stage; C3 has no universes |
| `CartesianUniverses/NbeKanGlue.v` | written | C3's `NbeKanGlue.v`, with C4's PER laws and gluing (`cper_glue`, `NbeCperStat.v`), without C3's line at the identity |
| `CartesianUniverses/NbeComEl.v` | written | C4's `rcof_branch` (`NbeSplit.v`) and `ccof_com_glue_on` (`NbeKan.v`), at the branches of composition at `TEl` (`Evaluation.v`); C3 has no universes |
| `CartesianUniverses/ReadingOrder.v` | written | C4's order on readings (`FuelOrder.v`'s `rle` and `vle`), by cases; split from `NbeComEl.v`; C3 has no universes |
| `CartesianUniverses/NbeElCof.v` | written | C4's `teq_cof` (`NbePerCof.v`), whose cases at decodings it restates for two cofinal code computations; C3 has no universes |
| `CartesianUniverses/NbeAbsCong.v` | written | the cases of C4's `teq_abs` (`NbeAbsMove.v`), each by induction on the derivation at its former, with `teq_el_cof` (`NbeElCof.v`) at decodings and `teq_irrel_l` (`NbePerTrans.v`) at the clauses it rebuilds; C3 has no universes |
| `CartesianUniverses/NbeAbsEquiv.v` | written | the definitions of `contractible`, `hfiber` and `equiv` (`Equivalences.v`), layer by layer, with the moves of `NbeAbsKripke.v`; C3 has no universes |
| `CartesianUniverses/NbeLower.v` | written | C4's `teq_lower` (`NbePerLower.v`), applied to the premises of a derivation of a Π, Σ or path type from itself, under every renaming and shift as `NbeAbsKripke.v`'s `kmov`; C3 has no universes |
| `CartesianUniverses/NbeEquivLower.v` | written | the types of equivalences layer by layer as `NbeAbsEquiv.v` takes them, lowered by `NbeLower.v`, and equal from their parts' by `NbeAbsEquiv.v`'s `kmov_equiv`; C3 has no universes |
| `CartesianUniverses/NbeSemIdFiber.v` | written | `IdentitySquare.v`'s `id_fun_typed` and `id_fun_beta` and `IdentityTyping.v`'s `fib_ctx_fib`, with the semantic rules; `NbeSemCom.v`'s rules of composition with the Kan predicate along the line for their hypothesis; Angiuli et al., MSCS 2021, §2.12 (p. 450); C3 has no universes |
| `CartesianUniverses/NbeSemIdSquare.v` | written | `IdentitySquare.v`'s lemmas on `sq_at` and `IdentityTyping.v`'s `pair_sq_typed`, with the semantic rules; Angiuli et al., MSCS 2021, §2.12 (p. 450) |
| `CartesianUniverses/NbeSemIdEquiv.v` | written | `IdentityTyping.v`'s `centre_typed` and `contraction_typed` and `IdentityEquivTyping.v`'s `id_is_equiv_typed`, with the semantic rules; Angiuli et al., MSCS 2021, §2.12 (p. 450) |
| `CartesianUniverses/NbeIsEquivEq.v` | written | C4's `cteq_fam_contr` (`NbeEquivContr.v`), with a function that is a term at the closure's environment where that lemma's is a variable of the family of `equiv`; C3 has no universes |
| `CartesianUniverses/NbeKanValidEquiv.v` | written | C4's `NbeSemEquiv.v` (`csem_hfiber`, `csem_contr_fam`, `csem_contr_path`), each type's equality there taken at every substitution of dimensions and its components' validity added, for decodings, which stay valid under weakening; C3 has no universes |
| `CartesianUniverses/NbeKanIsEquiv.v` | written | C4's `csem_univ_inst` (`NbeSemIdEquiv.v`), instantiating the Kan predicate along every line (`ckan_line`) in a context of two codes and a function, where that lemma instantiates a semantic judgment in the context of one code; C3 has no universes |
| `CartesianUniverses/NbeKanIsEquivLine.v` | written | C4's `cper_univ_dsubst1` (`NbeKanU.v`), for the tube at the source weakened by the line's dimension where that lemma has the part's branch at a later stage; C3 has no universes |
| `CartesianUniverses/NbeKanCoeFun.v` | written | C4's `cper_coe_tube` (`NbeKanUFun.v`) and `cper_l_app_com_pi` (`NbeKanPiLaws.v`), for `coe_fun` along related lines of codes, with the Kan predicate from `cuniv_all_el`; C3 has no universes |
| `CartesianUniverses/NbeKanIsEquivFun.v` | written | C4's `cper_coe_tube` (`NbeKanUFun.v`), for a coercion to the line's point, with `cper_coe_fun` (`NbeKanCoeFun.v`) at the tube with that point skipped; C3 has no universes |
| `CartesianUniverses/NbeKanCoeIsEquiv.v` | written | C4's `cper_coe_line` (`NbeKanCoeFun.v`) and `cper_coe_fun_line` (`NbeKanIsEquivFun.v`), at a trivial direction and at the coercion of the identity equivalence; C3 has no universes |
| `CartesianUniverses/NbeKanCoeEquivSnd.v` | written | C4's `cper_id_src` (`NbeKanCoeIsEquiv.v`), at the family of the type of equivalences from the part to the base; C3 has no universes |
| `CartesianUniverses/NbeKanCoeEquivPair.v` | written | C4's `csem_pair` (`NbeSemSigma.v`), at the pair of `com_u`'s coercions under the bundle where its cofibration holds; C3 has no universes |
| `CartesianUniverses/NbeKanCoeEquivRefl.v` | written | C4's `cper_coe_equiv_pair` (`NbeKanCoeEquivPair.v`), along a trivial direction against the identity equivalence of the base; C3 has no universes |
| `CartesianUniverses/NbeKanUEquiv.v` | written | C4's `cper_com_u_fun_refl` (`NbeKanUFun.v`), at the split equivalences of `com_u` from the bundle; C3 has no universes |
| `CartesianUniverses/NbeEquivParts.v` | written | C4's `teq_sigma` and `teq_pi` clauses (`NbePer.v`) read by inversion, as `NbeNeUnglue.v`'s `teq_glue_off_inv` reads `teq_glue`, and `NbeKanPiLaws.v`'s `cteq_ty_ren`; C3 has no clause at the equivalences in its Glue relation |
| `CartesianUniverses/NbeKanGlueParts.v` | written | `NbeKanLineGlueOff.v`'s `ckan_at_glue_glue_valid` and `NbeKanLineGlueAll.v`'s `ic_kan_line`, with the premises read off the `teq_glue` derivation at the line's generic point by `NbeKanGlueClauses.v`; C3 has no universes |
| `CartesianUniverses/NbeKanGlueClauses.v` | written | The same two lemmas' premises at the Glue type's parts, read off the `teq_glue` derivation at the line's generic point; split from `NbeKanGlueParts.v`; C3 has no universes |
| `CartesianUniverses/NbeKanUGlueOff.v` | written | `NbeNeLayers.v`'s `nlay_el_abs` for the move from a code's closure to its abstraction, with `NbeKanGlueAny.v`'s `ckan_at_glue_any`; C3 has no universes |
| `CartesianUniverses/NbeKanGlueAny.v` | written | `NbeKanGlueOn.v`'s `ckan_at_glue_on_l` and `ckan_at_head_r`, supplying the case of a decoding at the head, with `NbeCanon.v`'s `teq_glue_off_chead` and `NbeKanGlueParts.v`'s `ckan_at_glue_parts`; C3 has no universes |
| `CartesianUniverses/NbeKanCon.v` | written | `NbeKanGlueAny.v`'s `ckan_at_glue_any`, at the type formers without parts; C3 has no universes |
| `CartesianUniverses/NbeKanValidParts.v` | written | `NbeKanValid.v`'s `ckv`, over points of the model where it is over contexts; C3 has no universes |
| `CartesianUniverses/NbeKanValidAny.v` | written | `NbeKanLineAll.v`'s `ckan_line_ckv_gen`; C3 has no universes |
| `CartesianUniverses/NbeKanElAny.v` | written | C4's `NbeKanValidAny.v`; C3 has no universes |
| `CartesianUniverses/NbeKanValidWf.v` | written | `NbeKanValid.v`'s `ckv`, whose `cuniv_tm` asks this of a decoding's code; C3 has no universes |
| `CartesianUniverses/GluingKanTieValid.v` | written | `GluingKanTie.v`'s `gtie_com_of_ckan`; C3 has no such relation |
| `CartesianUniverses/NbeAbsKripke.v` | written | the clauses of C4's `teq_` (`NbePer.v`) under every renaming and shift, with the moves of `NbeAbsCong.v`, `teq_ext_lvl` (`NbePerLaws.v`), `teq_sim_lvl` (`NbeSimLevels.v`) and `cclo_sim_ren_r` (`NbeSubstWk.v`); C3 has no universes |
| `CartesianUniverses/NbeAbsMove.v` | written | C4's `teq_cof` (`NbePerCof.v`), by induction on the type through the moves of `NbeAbsCong.v` and `amov_equiv` (`NbeAbsEquiv.v`); C3 has no universes |
| `CartesianUniverses/NbeSlotCof.v` | written | C4's abstraction (`Abstraction.v`), whose slots it reads as spines, with C4's laws of cofinality under renamings, shifts and β (`NbeCofReadings.v`, `NbeBeta.v`, `NbePlam.v`); C3 has no universes |
| `CartesianUniverses/NbeAbsSlots.v` | written | C4's `cabs` (`NbeAbsMove.v`), by induction on the type, with `NbeSlotCof.v` at its binders and at the slots of `vcom_el` (`Evaluation.v`); C3 has no universes |
| `CartesianUniverses/NbeElPoints.v` | written | C4's `teq_el_l_inv` (`NbePerUnfold.v`), whose inversion it repeats for the coherence premise of `teq_el_l`, with C4's symmetry and transitivity of `teq` (`NbePerSym.v`, `NbePerLaws.v`), and the induction on `teq_` of C4's `teq_el_cof` (`NbeElCof.v`) for `teq_el_code_ne`; C3 has no universes |
| `CartesianUniverses/NbeElAbs.v` | written | C4's `cteq_ty_dsubst` (`NbeSemDsubst.v`), whose move along `ty_dsubst` it states for each side, with C4's `teq_el_point` (`NbeElPoints.v`), `teq_abs` (`NbeAbsMove.v`) and `cabs_com_el` (`NbeAbsSlots.v`); C3 has no universes |
| `CartesianUniverses/NbeElAbsRen.v` | written | C4's `teq_el_point` (`NbeElPoints.v`) and `teq_el_abs` (`NbeElAbs.v`), with `unat` in place of the derivation at the line's own environment, and `unat_el` (`NbeDecode.v`): a code line's derivations moved to the abstraction under every renaming |
| `CartesianUniverses/NbeElPrem.v` | written | C4's composition at a decoding (`NbeComEl.v`'s `rcof_com_el_code`) and its premises (`NbeKanIcomPrem.v`'s `ckan_prem`), with C4's `teq_el_abs` and `cper_el_abs` (`NbeElAbs.v`); C3 has no universes |
| `CartesianUniverses/NbeKanEl.v` | written | C4's composition at a decoding read stage by stage (`NbeComEl.v`'s `rcof_com_el_code`), as C4's `NbeKanGlue.v` reads composition at Glue types, with C4's `ckan_prem_el_abs` and `el_abs_cper_iff` (`NbeElPrem.v`); C3 has no universes |
| `CartesianUniverses/NbeKanSelf.v` | written | C3's `ckan_at_sym` and `ckan_at_trans` (`NbeKanLineEq.v`), whose premises at the swapped and composed sides it states once, with C4's PER laws (`NbeCtx.v`'s `cper_teq`) |
| `CartesianUniverses/NbeKanElLeft.v` | written | C4's `NbeKanGlue.v`, which glues composition at Glue types stage by stage with C4's `cper_glue` (`NbeCperStat.v`), with C4's `rcof_com_el_base` and `rcof_com_el_tube` (`NbeComEl.v`) and `el_code_stage` (`NbeKanEl.v`); C3 has no universes |
| `CartesianUniverses/NbeComElNe.v` | written | C4's `NbeComBool.v`, whose stuck composition at `bool` reads a normal form from its base and its tube on the faces at their stages (`StageCases.v`'s `face_stage`), with C4's `rcof_com_el_ne` (`NbeComEl.v`) and `cper_crb` (`NbeCperStat.v`); C3 has no universes |
| `CartesianUniverses/NbeComElNeAgree.v` | written | C4's `rcof_com_el_reflect` (`NbeComElNe.v`) at both sides, whose readbacks agree by C4's `cper_crb` (`NbeCperStat.v`) and faces by CartesianInterval's `faces_agree`; C3 has no universes |
| `CartesianUniverses/NbeKanElNe.v` | written | C4's `ckan_at_el_l` (`NbeKanElLeft.v`), whose hypotheses at neutral codes C4's `rcof_com_el_ne_read` (`NbeKanRightStages.v`) and `rr_at` (`NbeKanElNeRR.v`) discharge for every right side; C3 has no universes |
| `CartesianUniverses/NbeKanElNeRR.v` | written | C4's `el_stage` (`NbeKanElLeft.v`), whose stage-by-stage reading of a composition at a decoding it repeats for the right side's, with C4's `cper_reflect` and `cper_glue` (`NbeCperStat.v`), `el_code_rr` (`NbeKanEl.v`) and the readings of `NbeKanRightStages.v`; C3 has no universes |
| `CartesianUniverses/NbeKanRightLayers.v` | written | C4's `ckan_at_glue_r` (`NbeKan.v`) and `ckan_prem_el_abs` (`NbeElPrem.v`), whose premises it states with the sides swapped; C3 has no universes |
| `CartesianUniverses/NbeNeLayers.v` | written | C4's `teq_` (`NbePer.v`), whose constructors with a neutral decoding on the left it reads as layers, moved along C4's `cabs` (`NbeAbsMove.v`, `NbeAbsSlots.v`'s `cabs_com_el`), `cclo_sim` (`NbeSimNe.v`) and cofinal readings (`NbeCofReadings.v`); C3 has no universes |
| `CartesianUniverses/NbeKanLeftSubst.v` | written | C4's `crb_com_el_base_eq` and `crb_com_el_tube_eq` (`NbeComElNeAgree.v`), whose readbacks off the premises it carries to the left side substituted by the stage through `cper_crb` (`NbeCperStat.v`), `teq_dsubst_r` (`NbeElAbs.v`) and `cper_r_sim` (`NbeSubstWk.v`); C3 has no universes |
| `CartesianUniverses/NbeKanRightRead.v` | written | C4's former `rcof_com_el_ne_agree` (`NbeComElNeAgree.v` until part (n3d8h1c2b3)), whose reading of two neutral decodings it extends to every right side by induction on its layers (`NbeNeLayers.v`), with C4's `rcof_com_glue` (`NbeKanGlue.v`) and `rcof_com_el_code` (`NbeComEl.v`) at the layers; C3 has no universes |
| `CartesianUniverses/NbeKanRightStages.v` | written | C4's former `rcof_com_el_ne_agree` (`NbeComElNeAgree.v` until part (n3d8h1c2b3)), which it states for every right side from C4's `right_read0` (`NbeKanRightRead.v`), with the right side's shape read off C4's layers (`NbeNeLayers.v`) and C4's `rcof_com_el_base`, `rcof_com_el_tube` (`NbeComEl.v`) and `rcof_com_glue` (`NbeKanGlue.v`) at it; C3 has no universes |
| `CartesianUniverses/NbeFiberEq.v` | written | C3's `NbeFiberEq.v` (CartesianCircle), with C4's `teq_sigma` and `teq_path` at `cper` relations, as C4's `NbeSemForm.v` builds Σ types, and renamings read by C4's `teq_sim_lvl` (`NbeSimLevels.v`) |
| `CartesianUniverses/NbeReach.v` | written | C3's `NbeReach.v` (CartesianCircle), with `kreach_norm` added, and `kreach_cper_eval` taking the type's equality at the pairs reached, for C4's `cper_kripke` (`NbeSubst.v`) |
| `CartesianUniverses/NbeContrEq.v` | written | C3's `NbeContrEq.v` (CartesianCircle), with C4's `teq_sigma`, `teq_pi` and `teq_path` at `cper` relations, as C4's `NbeFiberEq.v` builds fibers, and the renamed centre moved by `cper_kripke` |
| `CartesianUniverses/NbeEquivContr.v` | written | C3's `NbeEquivContr.v` (CartesianCircle), with the equivalence's parts read by C4's `cper_sigma_fst` and `cper_sigma_snd` (`NbeKanSigmaLaws.v`) and the renamed types moved by `cteq_eenv` and `cper_eenv` (`NbeSemDsubst.v`) |
| `CartesianUniverses/NbeKanIcomContr.v` | written | C3's `NbeKanIcomContr.v` (CartesianCircle), with the function type's equality at the pairs reached from C4's `cteq_fun_reached` (`NbeEquivContr.v`), for C4's `kreach_cper_eval`, and the equivalences' functions read by `cper_sigma_fst` |
| `CartesianUniverses/NbeKanIcomKan.v` | written | C3's `NbeKanIcomKan.v` (CartesianCircle), with C4's `fiber_ok` (`NbeKanFiber.v`) asking the fiber's parts at renamings after later stages, given by `kreach_cper_eval` (`NbeReach.v`) from the stage where the cofibration holds at `r'`, and the equivalences' functions read by `cper_sigma_fst` |
| `CartesianUniverses/NbeHeadAt.v` | written | C3's `NbeKanValid.v` (CartesianCircle), its sections on the head under hypotheses and on equality at every substitution of dimensions, split from C4's `NbeKanValid.v` by subject |
| `CartesianUniverses/NbeKanValid.v` | written | C3's `NbeKanValid.v` (CartesianCircle), with clauses at the universes and at decodings, new, and `ckv_el_r`, new (decision of 2026-11-01 on the clauses at `TEl`); since Norm part (n3d8g7c5b3b2) the clause at a decoding asks its term of a universe at every substitution of dimensions, and since part (n3d8g7c5b3c1) the clauses against a decoding ask it of the decoding's term; the head and `csv` in `NbeHeadAt.v` |
| `CartesianUniverses/NbeKanValidDsubst.v` | written | C3's `NbeKanValidDsubst.v` (CartesianCircle), with the cases of C4's `ckv` at the universes and at decodings, a Glue type against a decoding put on its cofibration by the substitution read by `ckv_el_r` |
| `CartesianUniverses/NbeCsemSubst.v` | written | C3's `NbeValidSubst.v` (CartesianCircle), its sections on semantic substitutions, with C4's semantic judgments at a level, split from C4's `NbeValidSubst.v` by subject |
| `CartesianUniverses/NbeValidSubst.v` | written | C3's `NbeValidSubst.v` (CartesianCircle), with the cases of C4's `ckv` at the universes and at decodings; semantic substitutions in `NbeCsemSubst.v` |
| `CartesianUniverses/NbeKanLineGlue.v` | written | C3's `NbeKanLineGlue.v` (CartesianCircle), with C4's levels and right heads that are decodings, a right Glue type on its cofibration folded by `teq_glue_r_any` (`NbePerUnfold.v`) |
| `CartesianUniverses/NbeKanLineGlueOff.v` | written | C3's `NbeKanLineGlueOff.v` (CartesianCircle), with C4's levels, the lines of `B` equal at the predicate's level |
| `CartesianUniverses/NbeKanLineConst.v` | written | C3's `NbeKanLineConst.v` (CartesianCircle), with C4's levels, the right side moved by `cteq_eenv` (`NbeSemDsubst.v`) |
| `CartesianUniverses/NbeKanLineGlueAll.v` | written | C3's `NbeKanLineGlueAll.v` (CartesianCircle), with C4's levels and the context's validity; the parts' equality at the level and a decoding on the right off the cofibration as hypotheses |
| `CartesianUniverses/NbeKanLineCong.v` | written | C3's `NbeKanLineCong.v` (CartesianCircle), with C4's levels: the predicate at every level, the families' and Glue parts' equality at a level, and the context's validity as hypotheses |
| `CartesianUniverses/LiftOrder.v` | written | C4's `FuelOrder.v`, whose order it extends at the types of reflected neutrals, and `ty_lift` and `rlift` (`Domain.v`); C3 has no universes |
| `CartesianUniverses/LiftFuel.v` | written | C4's `Fuel.v`, whose `fuel_mono` it restates in the order of `LiftOrder.v`, with fuel `2n` on the right for the lifts of codes; C3 has no universes |
| `CartesianUniverses/LiftReadback.v` | written | C4's `readback_code` (`Evaluation.v`), `nflift` and `pushlift` (`Domain.v`) and `LiftFuel.v`, after `readback_code`'s clauses in C4's `fuel_mono` (`Fuel.v`); C3 has no universes |
| `CartesianUniverses/NbeElUniv.v` | written | C4's `teq_el_cof` (`NbeElCof.v`), whose induction on `teq_` at decodings it repeats for two code computations related at the universe, with C4's transitivity and symmetry at the level (`NbePerLaws.v`) and `teq_irrel_x` (`NbePerTrans.v`); C3 has no universes |
| `CartesianUniverses/NbeKanUReduce.v` | written | C4's `ccof_com_u_part` (`NbeKanU.v`) and `ucl_of_ukel` (`NbeKanLineEl.v`), the clause at `com_u`'s codes moved with `NbeKanUHyps.v`'s bundle; C3 has no universes |
| `CartesianUniverses/NbeCanon.v` | written | C4's evaluation of codes (`Evaluation.v`), whose readings at their heads it states, by inversion of C4's `teq_` (`NbePer.v`); C3 has no universes |
| `CartesianUniverses/SubstOrder.v` | written | C3's `SubstOrder.v`, with a clause at the codes, related as closures are |
| `CartesianUniverses/SubstOrderLaws.v` | written | C3's `SubstOrderLaws.v`, with the clause at the codes; reflection and the projections left to the induction on the fuel, since C4's are by fuel |
| `CartesianUniverses/EvalSubstOrder.v` | written | C3's `EvalSubstOrder.v`, with the cases of C4's `EvalSimilar.v`: composition at a code's decoding and at a universe, the codes and their lift, reflection and the projections by fuel, the readback of codes |
| `CartesianUniverses/SubstOrderSup.v` | written | C4's `SubstOrder.v` and `SubstOrderLaws.v` with the sides swapped: the environment's side on the left, below the substitution's values at one fuel, the grade's successor |
| `CartesianUniverses/EvalSubstSup.v` | written | C4's `EvalSubstOrder.v` with the sides swapped and the substituted side at the larger fuel `n + S g`; regularity on the substituted side from `EvalStageExt.v`'s `eval_vrel` |
| `CartesianUniverses/NbeSbComp.v` | written | C4's `NbeSimClo.v` and `NbeSimDir.v`, along the two orders up to a substitution of terms, with a fuel chosen on each side and regularity inside the relation |
| `CartesianUniverses/NbeSbClo.v` | written | C4's `NbeSimClo.v`, at closures related up to a substitution of terms |
| `CartesianUniverses/NbeSbRead.v` | written | C4's `NbeSimNe.v` and `NbeSimS1.v`'s part at `bool`, along `csb`, one proof serving a code's closure and a neutral's |
| `CartesianUniverses/NbeSbS1.v` | written | C4's `NbeSimS1.v`'s part at the circle, along `csb` |
| `CartesianUniverses/NbePerMove.v` | written | moved from C4's `NbePerSim.v`, over the laws of a relation as hypotheses |
| `CartesianUniverses/NbePerSb.v` | written | C4's `NbeSimDir.v` and `NbePerSim.v`, along `csb` and `cclo_sb` |
| `CartesianUniverses/NbeSbLevels.v` | written | C4's `NbeSimLevels.v`, with the readback clauses of `eval_sub` and `eval_sup` |
| `CartesianUniverses/NbeKanSb.v` | written | C4's `NbeKanSim.v`, with one fuel for all slots of an environment |
| `CartesianUniverses/NbeKanCodeLift.v` | written | C4's `NbeKanCodePi.v` and `NbeElPrem.v`; a lifted composition compared with the right side through the plain one |
| `CartesianUniverses/NbeKanCodeGlue.v` | written | C4's `NbeKanCodePi.v` and `NbeSemCodesGlue.v`; C3 has no universes |
| `CartesianUniverses/NbeValidForm.v` | written | C3's `NbeValidForm.v`, with the universes' case; Π, Σ and path types named `_parts` beside `NbeKanValidEquiv.v`'s |
| `CartesianUniverses/NbeValidDeep.v` | written | C3's `NbeValidDeep.v`, with the cases of the universes and the decodings |
| `CartesianUniverses/NbeFundMotive.v` | written | C3's `NbeFundMotive.v`, with `ckanv_of_ckv` and `ccode_coh` new |
| `CartesianUniverses/NbeFundTyEq.v` | written | C3's `NbeFundTyEq.v`, the congruences and a Glue type on its cofibration, with C4's `ckanv_pi`, `ckanv_sigma` and `ckanv_glue` |
| `CartesianUniverses/NbeFundGlue.v` | written | C3's `NbeFundGlue.v`, the rules of Glue types |
| `CartesianUniverses/NbeFundS1.v` | written | C3's `NbeFundS1.v`, the rules of the circle |
| `CartesianUniverses/NbeFundCodes.v` | written | The rules of the codes, which C3 lacks, from the semantic rules of `NbeSemCodes.v` and its siblings |
| `CartesianUniverses/NbeFundLift.v` | written | The equations of the lift of a code, which C3 lacks, from `NbeSemLiftCon.v`, `NbeSemLiftCodes.v` and `NbeSemCodesGlue.v` |
| `CartesianUniverses/NbeFundEl.v` | written | The equalities of a decoding of a code with its type, which C3 lacks, from `NbeKanLineEl.v`'s `ckan_line_el` |
| `CartesianUniverses/NbeFundamental.v` | written | C3's `NbeFundamental.v`, `cfundamental`, with the rules of the universes and the codes; Hu, Jang and Pientka, JFP 33 (2023), §6.4, Theorem 6.7, p. 29 |
| `CartesianUniverses/NbeFundamentalEnv.v` | written | The fundamental lemma at the identity stage and a context's environment, stated once for `GluingTie.v`, `NfOfNbe.v`, `NbeDistinct.v` and `NbeCompleteness.v` |
| `CartesianUniverses/NbeCompleteness.v` | written | C3's `NbeCompleteness.v`, `nbe_complete`, `nbe_norm`, `nbe_complete_ty` and `nbe_norm_ty` |
| `CartesianUniverses/NbeDistinct.v` | written | C4-SNe's `Completeness.v`, its distinct type formers, at all of C4's |
| `CartesianUniverses/SysLaws.v` | adapted | C3's `SysLaws.v` (CartesianCircle), for C4's judgments |
| `CartesianUniverses/SysFaces.v` | adapted | C3's `SysFaces.v` (CartesianCircle), for C4's judgments; its proofs are LibCubical's, by the functor of `LibCubical/SysFacesRow.v` at `RowSysFaces.v` since 2026-11-13 |
| `CartesianUniverses/RowSysFaces.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPiSigmaSteps.v` with C1a's faces, their disjunction and unifiers, the definition of `sys_ok` and the laws of these definitions, and the rules and lemmas of its judgments, for `LibCubical/SysFacesRow.v` |
| `CartesianUniverses/NfOf.v` | written | C3's `NfOf.v`, with normal codes after C4-SNe's `Computability.v` and neutrals at decodings; clauses reading a type's parts hold its reading, which C3's do not |
| `CartesianUniverses/NfOfNbe.v` | written | new here: equal types read alike, by completeness, a type reads alike in contexts of equal types, and a reading renames along a renaming of the context, after `NbeSemComplete.v`'s `cenv_per_env` |
| `CartesianUniverses/NfOfCtx.v` | written | C3's `NfOfCtx.v`, with the readings transported by `NfOfNbe.v` |
| `CartesianUniverses/NfOfInv.v` | written | C3's `NfOfInv.v`, with the cases of C4's `NfOf.v` |
| `CartesianUniverses/NfOfUnique.v` | written | C3's `NfOfUnique.v`, with the readings in place of its inversions of type equality and the cases of C4's `NfOf.v` |
| `CartesianUniverses/NfOfRen.v` | written | C3's `NfOfRen.v`, with the cases of C4's `NfOf.v` and the clauses' readings renamed by `NfOfNbe.v` |
| `CartesianUniverses/GluingS1.v` | written | C3's `GluingS1.v`, its clause by computations after the model's `s1per` in place of fuel by fuel |
| `CartesianUniverses/Gluing.v` | written | McTT `glu_univ_elem_core` at `2643df3` for carrying the relations as indices of an inductive family, C3's `Gluing.v` for the clauses; over computations and judged under no cofibration hypotheses, which neither is |
| `CartesianUniverses/GluingClauses.v` | written | C3's `Gluing.v` for the clauses; over computations and judged under no cofibration hypotheses, as `Gluing.v` |
| `CartesianUniverses/GluingMove.v` | written | new here: the type's reading, base and universe clauses and arguments at parts, between closures at equal environments and stages |
| `CartesianUniverses/GluingInversion.v` | written | new here: inversion of the family's derivations |
| `CartesianUniverses/GluingExt.v` | written | C4's `NbePerExt.v` and `NbePerIrrel.v` for the laws of the family, proved together; McTT `glu_univ_elem_per_univ_typ_iff` at `2643df3` for related closures having the same relations |
| `CartesianUniverses/GluingPairExt.v` | written | C4's `NbePerExt.v` and `NbePerIrrel.v`: the family's laws at Π and Σ closures; McTT `glu_univ_elem_per_univ_typ_iff` at `2643df3` for related closures having the same relations |
| `CartesianUniverses/GluingPathGlueExt.v` | written | C4's `NbePerExt.v` and `NbePerIrrel.v`: the family's laws at path closures and Glue closures off their cofibration |
| `CartesianUniverses/GluingFamilyMove.v` | written | C4's `NbePerExt.v`: moving a derivation of the family along equal environments and stages |
| `CartesianUniverses/GluingLevels.v` | written | C4's `NbePerExt.v` and `NbePerLevels.v`: extensionality, substitution of dimensions and cumulativity of the family |
| `CartesianUniverses/GluingClausesRen.v` | written | C3's `GluingRenaming.v` and `GluingTypesRen.v`: the clauses of C4's gluing family under a renaming |
| `CartesianUniverses/GluingTotal.v` | written | new here: the family's relations up to sameness, and its total relations |
| `CartesianUniverses/GluingPairRen.v` | written | C3's `GluingRenaming.v` and `GluingTypesRen.v`: the family's Π and Σ cases under renaming |
| `CartesianUniverses/GluingFamilyRen.v` | written | C3's `GluingRenaming.v` and `GluingTypesRen.v`: closure of the family, `gl` and `gty` under renaming, with total relations for the parts of path and Glue types |
| `CartesianUniverses/GluingTeq.v` | written | McTT `glu_univ_elem_core` at `2643df3` for the family's form: a derivation of the family from one of the completeness model |
| `CartesianUniverses/GluingS1Per.v` | written | C4's `NbePerS1.v` for the induction on `s1per`: the circle's clause of `GluingS1.v` holds along the model's relation at the circle |
| `CartesianUniverses/GluingAgree.v` | written | McTT `theories/Core/Soundness/LogicalRelation/Lemmas.v` at `2643df3` (MIT), `glu_univ_elem_per_univ_typ_iff`, for the statement: `gagree`, related closures' types, and readings of related computations |
| `CartesianUniverses/GluingAgreePair.v` | written | new here: the agreement at the clauses of Π and Σ types, and its instances at equal environments and stages |
| `CartesianUniverses/GluingAgreeGlue.v` | written | new here: the agreement at the clauses of path and Glue types |
| `CartesianUniverses/GluingAgreeParts.v` | written | new here: the universe's clause, relations at moved closures, a Π or Σ type's parts |
| `CartesianUniverses/GluingAgreeSigma.v` | written | new here: `glu_agree_`'s case at a Σ type, moved from `GluingAgreeFamily.v`, for the clause of `GluingClauses.v` |
| `CartesianUniverses/GluingAgreeFamily.v` | written | McTT `theories/Core/Soundness/LogicalRelation/Lemmas.v` at `2643df3` (MIT), `glu_univ_elem_per_univ_typ_iff`, for the statement: `glu_agree`, by induction on the model's derivation and on the level |
| `CartesianUniverses/GluingParts.v` | written | new here: the family's types as `tyof`, types reading one normal type equal, the normal types of a Π, Σ or path type's parts |
| `CartesianUniverses/GluingPartsGlue.v` | written | new here: a Glue type's parts related to the normal parts its closure reads, with C3's `rbsys_ty_nftysys` and `rbsys_nfsys` restated |
| `CartesianUniverses/GluingPartsElim.v` | written | new here: a term glued at a Π, Σ or path type glued at the parts named at one stage |
| `CartesianUniverses/GluingEquivFun.v` | written | new here: `gl` along closures the model relates, and an equivalence's function glued, following C3's `GluingReflectionLaws.v` |
| `CartesianUniverses/GluingGlueStage.v` | written | new here: a Glue clause's parts restaged, and the base and equivalence they hold at every stage |
| `CartesianUniverses/GluingUnglue.v` | written | following C3's `GluingReflectionLaws.v`: a Glue type's `unglue` at the parts of one stage, at every stage |
| `CartesianUniverses/GluingPartsStage.v` | written | new here: a clause's parts restaged, and two parts at one closure equal |
| `CartesianUniverses/GluingConv.v` | written | C3's `GluingConv.v`: closure of the family under equal types and equal terms, by induction on a derivation in place of C3's shapes |
| `CartesianUniverses/GluingConvParts.v` | written | C3's `GluingConv.v` for `gs1_tm_eq`; new here: the clauses' shared parts at equal types and terms, and that a glued term is typed |
| `CartesianUniverses/NbeHcomS1ind.v` | written | C3's `S1indReadings.v`, for `s1ind_comt` and `vs1ind_hcom`, and `NbeHcomS1ind.v` |
| `CartesianUniverses/NbeS1indGlue.v` | written | C3's `NbeS1indGlue.v`, by C4's gluing |
| `CartesianUniverses/NbeFillS1.v` | written | C3's `NbeFillS1.v`, `cs1` as C4's `s1per`, `ccof_papp_vtube` from C4's `NbeSlotCof.v` |
| `CartesianUniverses/NbeFillS1End.v` | written | C3's `NbeFillS1End.v` |
| `CartesianUniverses/NbeS1indLine.v` | written | C3's `NbeS1indLine.v`, with the motive's level |
| `CartesianUniverses/NbeS1indVar.v` | written | C3's `NbeS1indVar.v`, the context's validity added |
| `CartesianUniverses/NbeS1indComTy.v` | written | C3's `NbeS1indComTy.v`, each type equality at a level |
| `CartesianUniverses/NbeS1indCom.v` | written | C3's `NbeS1indCom.v`, the line's `ckan_at` at the level of `s1line_teq` |
| `CartesianUniverses/NbeS1indComEnd.v` | written | C3's `NbeS1indComEnd.v`, with levels and the context's validity |
| `CartesianUniverses/NbeS1indCtx.v` | written | C3's `NbeS1indCtx.v`, the context of `s1var`, with its validity in `csem_ctx` |
| `CartesianUniverses/NbeSemS1indNf.v` | written | C3's `NbeSemS1indNf.v`, the rule at a normal form, with `cper_reflect` for `crefl` |
| `CartesianUniverses/NbeS1indRule.v` | written | C3's `NbeS1indRule.v`, `s1vrel` at the level of the motive (`s1v_lvl`), induction on `s1per` |
| `CartesianUniverses/NbeS1indSub.v` | written | C3's `NbeS1indSub.v`, `s1sub` at the base, with the motive's validity as a premise |
| `CartesianUniverses/NbeS1indInst.v` | written | C3's `NbeS1indInst.v`, the instances of `s1var` inside `s1ind_comt`, with levels |
| `CartesianUniverses/NbeS1indBeta.v` | written | C3's `NbeS1indBeta.v`, the `s1ind` of a path eta, unchanged but for names |
| `CartesianUniverses/NbeS1indMove.v` | written | C3's `NbeS1indMove.v`, what moves along `c1sim`, at `s1per` |
| `CartesianUniverses/NbeS1indSelf.v` | written | C3's `NbeS1indSelf.v`, `s1self`'s instance of `s1var`, with levels |
| `CartesianUniverses/NbeS1indSelfSub.v` | written | C3's `NbeS1indSelfSub.v`, `s1self` related to `s1sub`, with the context's validity |
| `CartesianUniverses/NbeS1indSelfOn.v` | written | C3's `NbeS1indSelfOn.v`, `s1var` along a trivial direction, with levels |
| `CartesianUniverses/NbeS1indSelfTube.v` | written | C3's `NbeS1indSelfTube.v`, `s1var` where the cofibration holds, with levels |
| `CartesianUniverses/NbeS1indStuck.v` | written | C3's `NbeS1indStuck.v`, `s1v_com_stuck` by `s1parts_ext` for `s1parts_sim` |
| `CartesianUniverses/NbeS1indStuckInst.v` | written | C3's `NbeS1indStuckInst.v`, unchanged but for its imports |
| `CartesianUniverses/NbeS1indStuckSrc.v` | written | C3's `NbeS1indStuckSrc.v`, its premise at the source, with levels |
| `CartesianUniverses/NbeS1indSide.v` | written | C3's `NbeS1indSide.v`, one side of the case `s1per_hcom`, relations by `cper_trans` at regular environments |
| `CartesianUniverses/NbeS1indSides.v` | written | C3's `NbeS1indSides.v`, both sides of the case, moving along the motives by `cper_teq` at each level |
| `CartesianUniverses/NbeS1indVarRule.v` | written | C3's `NbeS1indVarRule.v`, `s1var_rule`, the motive's level from `s1v_lvl`; here, `s1var_side`, `s1v_sides_one` without its inductive hypotheses |
| `CartesianUniverses/NbeSemS1indCong.v` | written | C3's `NbeSemS1indCong.v`, unchanged but for its imports |
| `CartesianUniverses/NbeS1indTermSyntax.v` | written | C3's `NbeS1indTermSyntax.v`, the right side of `E_s1ind_com` read past the four entries, `s1ind_com` from `KanEquations.v` |
| `CartesianUniverses/NbeS1indTermLine.v` | written | C3's `NbeS1indTermLine.v`, the line against a filler of terms, equal at the motive's level |
| `CartesianUniverses/NbeS1indTermInst.v` | written | C3's `NbeS1indTermInst.v`, the instances of `s1var` against the `s1ind`s of terms, by `cper_csim` and `csem_shift` |
| `CartesianUniverses/NbeS1indTermCom.v` | written | C3's `NbeS1indTermCom.v`, `s1t_com_at`, the bases moved between stages by `cper_s1_iff` |
| `CartesianUniverses/NbeS1indTermStuck.v` | written | C3's `NbeS1indTermStuck.v`, `s1t_stuck`, clauses moved by `s1per_move` |
| `CartesianUniverses/NbeSemFill.v` | written | C3's `NbeSemFill.v`, the filler in the model, with `cuhyps_kan_all` |
| `CartesianUniverses/NbeSemS1indRhs.v` | written | C3's `NbeSemS1indRhs.v`, the right side of the rule typed, along a trivial direction and on the cofibration |
| `CartesianUniverses/NbeSemS1indComRule.v` | written | C3's `NbeSemS1indComRule.v`, `csem_s1ind_com_rule` and `cv_s1ind_com_rule`, by `cper_s1ind_hcom` |
| `CartesianUniverses/NbeSemComGlue.v` | written | C3's `NbeSemComGlue.v`, `csem_com_glue`, at the largest level of the line and its parts |
| `CartesianUniverses/GluingRenaming.v` | written | C3's `GluingRenaming.v` and `GluingTypesRen.v`, closure of the readings of C4's gluing family under renamings |
| `CartesianUniverses/GluingReifyS1.v` | written | C3's `GluingReifyS1.v`, `gs1_reify` over a computation's readings |
| `CartesianUniverses/GluingReflectBase.v` | written | C3's `GluingReflection.v`, statements at a closure's relations and the cases at `bool` and the circle; universes after C4-SNe's `ComputabilityLaws.v` |
| `CartesianUniverses/GluingReflectEl.v` | written | C3's `GluingReflection.v` at a Glue type on its cofibration; neutral and decoded codes after C4-SNe's `ComputabilityLaws.v` |
| `CartesianUniverses/GluingReflectVar.v` | written | C3's `GluingReflection.v`, the variable glued at a domain |
| `CartesianUniverses/GluingReflectPi.v` | written | C3's `GluingReflection.v`, its cases at Π |
| `CartesianUniverses/GluingReflectSigma.v` | written | C3's `GluingReflection.v`, its cases at Σ |
| `CartesianUniverses/GluingReflectPath.v` | written | C3's `GluingReflection.v`, its cases at paths |
| `CartesianUniverses/GluingReflectGlue.v` | written | C3's `GluingReflection.v`, its cases at Glue types |
| `CartesianUniverses/GluingReflect.v` | written | C3's `GluingReflection.v`, its induction |
| `CartesianUniverses/GluingTie.v` | written | here, for the relation of a term under its context's environment to a computation |
| `CartesianUniverses/GluingTyRel.v` | written | here, for the relation of a type under its context's environment to a closure |
| `CartesianUniverses/GluingTieLaws.v` | written | here, the laws of `GluingTie.v`; its variable after `NfOfNbe.v`'s `cenv_per_ren` |
| `CartesianUniverses/GluingTieGlue.v` | written | here, a Glue type's `unglue` under the relation of `GluingTie.v`, over `NbeUnglueCross.v`'s `cper_cung_glue_l` |
| `CartesianUniverses/GluingEnvStage.v` | written | here, by the decisions of 2026-11-05 in `decisions.md`, split out of `GluingTieGlue.v`: a stage's context's environment and the context's environment shifted to that stage are related |
| `CartesianUniverses/GluingTieEval.v` | written | here: a well-typed term tied to its evaluation at its context's environment |
| `CartesianUniverses/GluingTieUnglue.v` | written | here, by the decisions of 2026-11-05 in `decisions.md`: a term's tie at a Glue type from its parts and its `unglue`, the converse of `gtie_unglue`, and a tie along the model |
| `CartesianUniverses/GluingEquivNf.v` | written | here, what a Glue type's parts hold of its equivalence's normal form, and its moves |
| `CartesianUniverses/GluingTieMove.v` | written | here, what moving the relation of `GluingTie.v` along `glu_agree` asks |
| `CartesianUniverses/GluingPiParts.v` | written | here, following C3's `GluingPiSigma.v`: the readings of the parts of Π and Σ types at a glued substitution, at their total relations |
| `CartesianUniverses/GluingBindAt.v` | written | here, following C3's `GluingPiSigma.v`: what Π and Σ share at a glued substitution, and their clauses |
| `CartesianUniverses/GluingPiSigma.v` | written | here, following C3's `GluingPiSigma.v`: the semantic formation rules of Π and Σ |
| `CartesianUniverses/GluingPiRules.v` | written | here, following C3's `GluingPiSigma.v`: the semantic rules of abstraction and application |
| `CartesianUniverses/GluingSigmaRules.v` | written | here, following C3's `GluingPiSigma.v`: the semantic rules of pairs and projections |
| `CartesianUniverses/GluingPathParts.v` | written | here, following C3's `GluingPaths.v`: a glued substitution along a dimension, and a path type's parts at one |
| `CartesianUniverses/GluingPathRules.v` | written | here, following C3's `GluingPaths.v`: the semantic rules of path types |
| `CartesianUniverses/GluingWeaken.v` | written | here, after `NbeSemEquiv.v`'s weakening lemmas: the semantic judgments weakened by a variable and by a dimension |
| `CartesianUniverses/GluingEquivTy.v` | written | here, following `NbeSemEquiv.v`'s order: the type judgment at contractible types, fibers and equivalences |
| `CartesianUniverses/GluingGlueAt.v` | written | here, following C3's `GluingGlue.v`: a glued substitution under a cofibration, and a Glue type's parts at one closure |
| `CartesianUniverses/GluingGlueGenv.v` | written | here, following C3's `GluingGlue.v`: a Glue type's parts at a glued substitution, and what every rule of a Glue type reads of its parts' judgments |
| `CartesianUniverses/GluingGlueForm.v` | written | here, following C3's `GluingGlue.v`: the semantic formation rule of Glue types |
| `CartesianUniverses/GluingGlueRules.v` | written | here, following C3's `GluingGlue.v`: the semantic rules of `glue` and `unglue` |
| `CartesianUniverses/GluingBoolParts.v` | written | here, following C3's `GluingIf.v` and `GluingComBool.v`: normal forms at `bool`, and a glued substitution under the motive's binder |
| `CartesianUniverses/GluingIf.v` | written | here, following C3's `GluingIf.v`: the semantic rule of `if` |
| `CartesianUniverses/GluingS1Rules.v` | written | here, following C3's `GluingS1Rules.v`: the circle's formation, `base` and `loop` in the semantic judgments |
| `CartesianUniverses/GluingComBase.v` | written | here, following C3's `GluingS1Rules.v`: composition at the circle in its clause's relation, stage by stage |
| `CartesianUniverses/GluingComBool.v` | written | here, following C3's `GluingComBool.v`: composition at `bool` in its clause's relation, stage by stage |
| `CartesianUniverses/GluingKan.v` | written | here, following C3's `GluingComAtLine.v` and the model's `ckan_rel`: the Kan predicate of gluing at one closure, and its lines valid at every renaming and stage |
| `CartesianUniverses/GluingKanLeaves.v` | written | here, following C3's `GluingComAtLine.v`: the Kan predicate of gluing at `bool` and the circle; split from `GluingKan.v` |
| `CartesianUniverses/GluingKanBound.v` | written | here: a term of C4's gluing family related along the model; split from `GluingKanEl.v` |
| `CartesianUniverses/GluingKanOff.v` | written | here, following C4's `NbeComElNe.v`: the Kan predicate of gluing along a trivial direction and where the cofibration holds, by the composition's relations from its tie; split from `GluingKanBound.v` |
| `CartesianUniverses/GluingKanEl.v` | written | here, following C4's `NbeComElNe.v`: the Kan predicate of gluing at a decoding of a neutral code |
| `CartesianUniverses/GluingKanFill.v` | written | here, following C3's `GluingComAtCoe.v` and `GluingComAtFill.v`: the coercion and the filler in gluing, from the Kan predicates at the line and the filler's line |
| `CartesianUniverses/GluingKanStage.v` | written | here, after `ckan_prem_shift`: a composition's premises in gluing at a later stage, and a composition, coercion and filler related at every stage |
| `CartesianUniverses/GluingKanPiLine.v` | written | here, following C3's `GluingComAtPi.v`: a Π line's generic parts, and for an argument the coercion and the filler at the generic point |
| `CartesianUniverses/GluingKanPiPoint.v` | written | here, following C3's `GluingComAtPi.v`: for an argument at a Π line, the filler at each point and the family at the filler |
| `CartesianUniverses/GluingKanPiApp.v` | written | here, following C3's `GluingComAtPi.v`: a function glued at Π applied to a glued and tied argument, and an evaluated application against its reading as `capp` |
| `CartesianUniverses/GluingKanPiModel.v` | written | here, following C3's `GluingComAtPi.v`: a Π line's family at an argument's filler, an application in it, and the composition's premises in the completeness model |
| `CartesianUniverses/GluingKanPiFam.v` | written | here, following C3's `GluingComAtPi.v`: the premises of the composition in the family at an argument's filler, under `com_pi`'s `λ` |
| `CartesianUniverses/GluingKanPi.v` | written | here, following C3's `GluingComAtPi.v`: a composition at a Π line, `gkan` at `TPi`, from the predicates at its parts |
| `CartesianUniverses/GluingKanMotive.v` | written | here; C3 has no counterpart, going by the line's size: the motive of the induction giving gluing's Kan predicate, every syntactic line equal in the model to a closure being Kan, and a Π line's parts' lines equal to the closure's parts |
| `CartesianUniverses/GluingKanMotiveGlue.v` | written | here; C3 has no counterpart, going by the line's size: lines at a stage and Glue lines for the cases of the Kan predicate's induction there, a line equal to a closure equal to it at each stage, a Glue line off its cofibration with its parts equal to a Glue closure's, and a Glue line on its cofibration equal to its `T` |
| `CartesianUniverses/GluingKanMotiveHeads.v` | written | here; C3 has no counterpart, going by the line's size: the unfoldings of the Kan predicate's induction, at the closure a line equal to a decoding of a code equal to the code's decoding, and at the line a Glue line on its cofibration through its `T`, by induction on the line |
| `CartesianUniverses/GluingKanMotiveEl.v` | written | C4's `NbeElPrem.v` (`el_abs_line_at`), moving the line to the abstraction; C3 has no universes: a decoding line of a natural code Kan given the predicate at the abstraction of the code's decoding, at its head, and the motive from the predicate at lines at their head |
| `CartesianUniverses/GluingKanMotiveLeaves.v` | written | here; C3 has no counterpart, going by the line's size, and no universes: toward the leaves of the Kan predicate's induction, a line at its head equal to `bool`, the circle or a universe being that type, the motive given the naturality of the codes decoding lines read, and at a decoding of a neutral code with no hypothesis |
| `CartesianUniverses/GluingKanMotiveValid.v` | written | here; C3 has no counterpart, going by the line's size, and no universes: the Kan predicate's induction over lines valid at every renaming and stage, a valid decoding line reading natural codes and its code's abstraction valid, and the motive over valid lines at `bool`, the circle, a universe and a neutral decoding |
| `CartesianUniverses/GluingKanMotiveValidPi.v` | written | here; C3 has no counterpart, going by the line's size, and no universes: the case at Π lines of the Kan predicate's induction over valid lines, a line equal to some closure at every renaming valid, related computations renamed at a renamed closure, and the parts' lines valid by the Π clauses |
| `CartesianUniverses/GluingKanMotiveValidSigma.v` | written | here; C3 has no counterpart, going by the line's size, and no universes: the cases at Σ and path lines of the Kan predicate's induction over valid lines, validity at a later stage and under a dimension substitution, and the parts' lines valid from the line's validity |
| `CartesianUniverses/GluingKanMotiveValidGlue.v` | written | here; C3 has no counterpart, going by the line's size, and no universes: the case at Glue lines off their cofibrations of the Kan predicate's induction over valid lines, a valid Glue line's base and its `T` where its cofibration holds valid at every later stage, and the motive over valid lines at a line read at a stage |
| `CartesianUniverses/GluingKanMotiveInd.v` | written | here; C3 has no counterpart, going by the line's size, and no universes: the Kan predicate's induction over valid lines on the closure's derivation in `glu_`, given the predicate at the levels below, and the motive at decodings of codes and Glue types on their cofibrations |
| `CartesianUniverses/GluingKanAll.v` | written | here; C3 has no counterpart, going by the line's size, and no universes: the Kan predicate at every valid closure at every level, by induction on the level, and the rule `T_com` in the gluing family |
| `CartesianUniverses/NbeUnatOfTeq.v` | written | C4's `teq_el_ren_point` (`NbeElAbsRen.v`), the other way, with the coherence premises of `teq_el_l` (`teq_el_l_coh`, `NbeElPoints.v`); C3 has no universes: the naturality of the codes a decoding reads, from its equality in the completeness model at every renaming and stage of its environment |
| `CartesianUniverses/GluingKanAt.v` | written | here, following C3's `GluingComAtPi.v`: a type, a tube and a base glued at every stage of a composition's line, from one stage of each; a line's generic instance at a later stage |
| `CartesianUniverses/GluingKanSigmaFst.v` | written | here, following C3's `GluingComAtSigma.v`: a Σ line's parts and the premises of the composition of its first components |
| `CartesianUniverses/GluingKanSigmaFill.v` | written | here, following C3's `GluingComAtSigma.v`: at a Σ line's filler of first components, the model's premises of the second, the filler at a point of the line and the family at it |
| `CartesianUniverses/GluingKanSigmaSnd.v` | written | here, following C3's `GluingComAtSigma.v`: a second projection at the line at the filler, and the premises of the composition of a Σ line's second components |
| `CartesianUniverses/GluingKanPathLine.v` | written | here, following C3's `GluingComAtPath.v`: a path line's parts, the line with its dimensions exchanged, glued and related to its closure, and a path applied at a dimension |
| `CartesianUniverses/GluingKanPathTie.v` | written | here, following `NbeKanPathLaws.v` and C3's `GluingComAtPath.v`: ties along the parts of `com_path`'s composition, and an endpoint's tie moved to the tube |
| `CartesianUniverses/GluingKanPathEnd.v` | written | here, following C3's `GluingComAtPath.v`: the tube of `com_path`'s composition at a point, the model's relations of its value, and an endpoint glued and tied |
| `CartesianUniverses/GluingKanPathTube.v` | written | here, following C3's `GluingComAtPath.v`: the tube and the base of `com_path`'s composition in gluing, and its premises |
| `CartesianUniverses/GluingKanPath.v` | written | here, following C3's `GluingComAtPath.v`: the Kan predicate of gluing at path lines |
| `CartesianUniverses/GluingKanGlueOn.v` | written | here, following C4's `NbeKanGlueOn.v` and C3's `GluingGluePartAt.v` |
| `CartesianUniverses/GluingKanGlueLine.v` | written | here, following C3's `GluingComAtUnglue.v`: a Glue line's parts off its cofibration, and its base's relation |
| `CartesianUniverses/GluingKanGlueUnglue.v` | written | here, following C3's `GluingComAtUnglue.v`: the premises of the composition of a Glue line's `unglue`s |
| `CartesianUniverses/GluingFormTy.v` | written | here, following C3's `GluingContrAt.v`: a path, Π or Σ type's instance read by the family through its relation to the closure |
| `CartesianUniverses/GluingFiberRel.v` | written | here, following C3's `GluingContrAt.v`: a fiber and its contractibility related to their closures |
| `CartesianUniverses/GluingPathConst.v` | written | here, following C3's `GluingContrAt.v`: application at its own stage and into a constant family, the path type at a constant line, and glued data at later stages |
| `CartesianUniverses/GluingFiberTy.v` | written | here, following C3's `GluingContrAt.v` (`glued_ty_hfiber`): a fiber's instance read by the family |
| `CartesianUniverses/GluingContrTy.v` | written | here, following C3's `GluingContrAt.v`: a contractibility's instance read by the family |
| `CartesianUniverses/GluingContrParts.v` | written | here, following C3's `GluingContrAt.v`: the projections and path application of glued terms at their own stage, and a glued contraction's centre and path |
| `CartesianUniverses/GluingContrExtend.v` | written | here, following C3's `GluingContrAt.v` (`glued_contr_extend_eval`): `contr_extend` glued as a composition's premises |
| `CartesianUniverses/GluingKanFiber.v` | written | here, following C3's `GluingContrAt.v` (`glued_com_at_hfiber`): the Kan predicate of gluing at a fiber's closure, from its base and its path line |
| `CartesianUniverses/GluingEquivPoint.v` | written | here, following C3's `GluingContrAt.v` (`glued_ty_hfiber`) and `GluingFiberAt.v`: an equivalence and a point glued and tied make the function glued and tied, and the fiber glued as a type |
| `CartesianUniverses/GluingEquivContr.v` | written | here, following C3's `GluingFiberAt.v` (`glued_equiv_contr_eval`): the fiber's contractibility glued as a type, and the second component at the point glued and tied there |
| `CartesianUniverses/GluingElParts.v` | written | here, following the elements built in C4's `GluingKanSigma.v` and `GluingKanPath.v`: an element of a Σ or a path type read through the type's parts |
| `CartesianUniverses/GluingGlueToFiber.v` | written | here, following C3's `GluingFiberAt.v` (`rglued_glue_to_fiber_eval`): where the cofibration holds, `glue_to_fiber` of an element glued and tied at `T` glued and tied in the fiber over its `unglue` |
| `CartesianUniverses/GluingIcomTubeAt.v` | written | here, following C3's `GluingIcomTubeAt.v` (`rglued_icom_tube_at`): where the composition's cofibration or `r = r'` holds, `icom_glue`'s tube at the target glued and tied to its value |
| `CartesianUniverses/GluingIcomFiberPoint.v` | written | here, following the opening of C3's `GluingIcomFiberAt.v` (`rglued_icom_fiber_at`): where a Glue line's cofibration holds at the target, its equivalence there and the composition of the `unglue`s hold `gequiv_point` |
| `CartesianUniverses/GluingIcomFiberAt.v` | written | here, following C3's `GluingIcomFiberAt.v` (`rglued_icom_fiber_at`): where a Glue line's cofibration holds at the target, the extension of the fiber over the composition of the `unglue`s glued and tied to its value |
| `CartesianUniverses/GluingWglueHcom.v` | written | here, following C3's `GluingWglueAt.v` (`glued_wglue_hcom`): the composition in the base of `wglue` that adjusts a base by the fibers' paths, its premises, and glued and tied to its value |
| `CartesianUniverses/GluingWglueAt.v` | written | here, following C3's `GluingWglueAt.v` (`glued_wglue_eval`): `wglue` glued and tied to its value, at the fiber's first component where the cofibration holds and at the clause's parts elsewhere |
| `CartesianUniverses/GluingIcomAt.v` | written | here, following C3's `GluingIcomAt.v` (`glued_icom_glue_eval`): `icom_glue` at a Glue line whose cofibration is the code's under the stage, glued and tied to its value at the target, with the clause's parts at the closure at the target as total relations |
| `CartesianUniverses/GluingFillAt.v` | written | here, following C3's `GluingComAtFill.v` (`glued_fill_at`): the composition's premises along equal lines, and the filler at a point glued and tied to its value there |
| `CartesianUniverses/GluingComGlueAt.v` | written | here, following C3's `GluingComGlueAt.v` (`rglued_com_glue_tube_at`): the widened tube glued and tied where its cofibration holds, and the premises at it |
| `CartesianUniverses/GluingComGlueAligned.v` | written | here, following C3's `GluingComGlueAt.v` (`glued_com_glue_eval_at`): `com_glue` glued and tied to its value by `GluingIcomAt.v`'s `gl_icom_at`, at the widened tube of `GluingComGlueAt.v` |
| `CartesianUniverses/GluingKanGlueOff.v` | written | here, following C3's `GluingComAtGlue.v` (`glued_com_at_glue`): gluing's Kan predicates at a Glue line's parts, and a composition at a Glue line off its cofibration glued, its value related to that of `com_glue` since both are tied to it |
| `CartesianUniverses/GluingComRule.v` | written | here, following C4's `NbeSemCom.v` and C3's `GluingComGlueRule.v` (`glued_com_rule_glue_of`): an instance of a composition holds the premises of the Kan predicate, and the rule of composition given the predicate at each instance |
| `CartesianUniverses/GluingCof.v` | written | here, following C3's `GluingCof.v` (`glued_T_split`): the rules of `abort` and of the split in the semantic judgments of gluing, the value moved along the model |
| `CartesianUniverses/GluingIdSquare.v` | written | here, following C4's `NbeSemIdSquare.v`: the fiber of the identity at a decoding, and `sq_at`, `plam_sq` and `pair_sq` glued in the semantic judgments given the Kan predicate at the level |
| `CartesianUniverses/GluingIdEquiv.v` | written | here, following C4's `NbeSemIdEquiv.v`: the centre, the contraction and `id_equiv` at a decoding glued in the semantic judgments at a context holding `TU j`; Angiuli et al., MSCS 2021, §2.12 (p. 450) |
| `CartesianUniverses/GluingCodeLine.v` | written | here, following C4's `gsem_el_at` (`GluingUniv.v`), at one closure instead of a rule's instance, and `NbeKanIsEquivFun.v`, the same line in the model; C3 has no universes |
| `CartesianUniverses/GluingCoeFunTy.v` | written | here, following C4's `gfun_point` (`GluingEquivPoint.v`), whose parts come from an equivalence and these from the line, and `cteq_fun_reached` (`NbeEquivContr.v`); C3 has no universes |
| `CartesianUniverses/GluingCoeFun.v` | written | here, following C4's `gsem_T_lam` (`GluingPiRules.v`), at one closure instead of a rule's instance, and `NbeKanCoeFun.v`, the same function in the model; C3 has no universes |
| `CartesianUniverses/GluingIsEquivPoint.v` | written | here, following C4's `gsem_equiv_fam` (`GluingEquivTy.v`), at a glued substitution of a line's points, and `ckan_at_line_coe_is_equiv` (`NbeKanIsEquivFun.v`), the same line in the model; C3 has no universes |
| `CartesianUniverses/GluingIsEquivLine.v` | written | here, following `ckan_at_line_coe_is_equiv` (`NbeKanIsEquivFun.v`), the same line in the model; C3 has no universes |
| `CartesianUniverses/GluingEquivCodes.v` | written | here, following `GluingIsEquivPoint.v` and C4's `NbeSemIdEquiv.v`: the type of equivalences between two codes and the identity equivalence of a code, at one closure |
| `CartesianUniverses/GluingEquivPair.v` | written | here, following `GluingEquivCodes.v`: a function and a proof between two codes, at one closure, and their pair glued and tied at the type of equivalences |
| `CartesianUniverses/GluingCoeIsEquiv.v` | written | here, following `NbeKanCoeIsEquiv.v`, the same coercion in the model, and `gl_coe_fun` and `gtie_coe_fun` (`GluingCoeFun.v`); C3 has no universes |
| `CartesianUniverses/GluingCoeEquiv.v` | written | here, following C4's `NbeKanCoeEquivPair.v`: the pair of `coe_fun` and `coe_is_equiv` along a line of codes, glued and tied at the type of equivalences |
| `CartesianUniverses/GluingComUParts.v` | written | here, following C4's `NbeKanUEquiv.v` and `GluingIcomTubeAt.v`: the parts of the composition in a universe, glued and tied at one stage where its cofibration holds |
| `CartesianUniverses/GluingComUGiven.v` | written | here, following C4's `NbeKanUEquiv.v`: those parts as the record `gglue_given`, at every stage |
| `CartesianUniverses/GluingKanTie.v` | written | here, by the decision of 2026-11-06 on an argument's tie: a composition tied to its value, given the model's Kan predicate between the instance's line and the closure's |
| `CartesianUniverses/GluingKanUniv.v` | written | here, following C4's `NbeKanUniv.v`: a composition at a universe tied to its value and glued, given the Kan predicate at the level below |
| `CartesianUniverses/GluingGlueClosure.v` | written | here, following C3's `GluingGlue.v`, at one closure instead of a rule's instance |
| `CartesianUniverses/GluingKanSigma.v` | written | here, following C3's `GluingComAtSigma.v`: a composition at a Σ line in gluing, at the pair of the compositions of its components |
| `CartesianUniverses/GluingKanCode.v` | written | here, following C4's `NbeElPrem.v` and `NbeKanEl.v`: the Kan predicate of gluing at a decoding of a code, through its abstraction |
| `CartesianUniverses/GluingUniv.v` | written | here, following C4-SNe's `CompRules.v` and `CompCodes.v`: the formation of universes and decodings, what a code whose decoding is a glued type asks, and the codes `cU`, `cbool` and `cs1`, in the semantic judgments |
| `CartesianUniverses/GluingCodeBind.v` | written | here, following C4's `NbeSemCodesPi.v` and C4-SNe's `CompCodes.v`: the semantic rules of the codes of Π and Σ |
| `CartesianUniverses/GluingCodePath.v` | written | here, following C4's `NbeSemCodesPath.v` and C4-SNe's `CompCodes.v`: the semantic rule of the code of a path type |
| `CartesianUniverses/GluingCodeGlueGiven.v` | written | here, following C4's `NbeSemCodesGlue.v`: a code of a Glue type at one closure, off its cofibration, read back and glued at the universe |
| `CartesianUniverses/GluingCodeGlue.v` | written | here, following C4's `NbeSemCodesGlue.v`: the semantic rule of the code of a Glue type, with its systems of normal forms |
| `CartesianUniverses/GluingCodeLift.v` | written | here: the semantic rule of the lift of a code, whose value may be neutral at an instance |
| `CartesianUniverses/NfOfLift.v` | written | here: a term related to a normal form at a universe has its lift related to that form's `nflift` at the universe above |
| `CartesianUniverses/GluingBranch.v` | written | here, following C3's `GluingIf.v`: a branch of an eliminator at a closed scrutinee, its readback and normal form, a glued substitution under the motive's binder, and a branch glued at the scrutinee's motive, shared by `if` and `s1ind` |
| `CartesianUniverses/GluingS1indParts.v` | written | here, following C3's `GluingS1indNf.v`: normal forms at the circle, a selected normal form at later stages, the motive's binder and its line |
| `CartesianUniverses/GluingS1indBranch.v` | written | here, following C3's `GluingS1indNf.v` and C4's `NbeSemS1indNe.v`: the branch at `loop` at the fresh dimension |
| `CartesianUniverses/GluingS1indNf.v` | written | here, following C3's `GluingS1indNf.v` and C4's `GluingIf.v`: `s1ind` under a glued substitution, at a scrutinee reading a normal form |
| `CartesianUniverses/GluingS1Stuck.v` | written | here, after C3's `GluingS1indFill.v`, which has no ties: a term glued and tied at the circle to a stuck composition, its tube and base glued and tied to the reading's |
| `CartesianUniverses/GluingS1indFill.v` | written | here, after C3's `GluingS1indFill.v`: a stuck composition's premises at the circle in `s1ind_comt`'s environment |
| `CartesianUniverses/GluingS1indLine.v` | written | here, after C3's `GluingS1indLine.v`: the line of `s1ind_comt` equal in the model to the motive at the filler, at every renaming and stage, so valid, related to its instance and glued at every point |
| `CartesianUniverses/NbeS1indComPrem.v` | written | here, after C4's `NbeS1indCom.v` and `NbeS1indTermInst.v`: the model's premises of `s1ind_comt`'s composition at a stuck composition against itself, by `s1var_rule` |
| `CartesianUniverses/GluingS1indCom.v` | written | here, after C3's `GluingS1indHcomCase.v`: the premises of `s1ind_comt`'s composition from the glued `s1ind`s of its tube and base, and the composition glued by `gkan_all` |
| `CartesianUniverses/GluingS1indIh.v` | written | here, after C3's `GluingS1indHcomCase.v`: the motive of the induction on `gs1` that glues `s1ind`, at a scrutinee of `Δ` read through the rule at the context extended by it, and its case at a normal form |
| `CartesianUniverses/GluingS1indExt.v` | written | here, after C3's `GluingS1indHcomCase.v`: a glued substitution extended by a scrutinee glued at the circle at every stage and tied, and so at a stuck composition by its base at each stage and by its tube at each point where the cofibration holds |
| `CartesianUniverses/NbeS1indBaseVar.v` | written | here, after C4's `NbeS1indTermInst.v`: the `s1ind` of the variable at the environment extended by a stuck composition's base, related to `s1ind_comt`'s base `s1ind`, with the closures equal, by `s1var_rule` |
| `CartesianUniverses/GluingS1indBase.v` | written | here, after C3's `GluingS1indHcomCase.v`: the base's `s1ind` at a stuck composition glued and tied to `s1ind_comt`'s base `s1ind`, from the motive of the induction on `gs1` at the base |
| `CartesianUniverses/NbeS1indTubeVar.v` | written | here, after C4's `NbeS1indBaseVar.v`: at a point of a stuck composition's tube where the cofibration holds, the `s1ind` of the variable at the environment extended by the tube, related to `s1ind_comt`'s tube `s1ind`, with the closures equal, by `s1var_rule` |
| `CartesianUniverses/GluingS1indTube.v` | written | here, after C4's `GluingS1indBase.v` and C3's `GluingS1indHcomCase.v`: the tube's `s1ind` at a stuck composition glued and tied to `s1ind_comt`'s tube `s1ind` at each point where the cofibration holds, from the motive of the induction on `gs1` at the tube |
| `CartesianUniverses/GluingS1indEnd.v` | written | here, after C4's `GluingS1indCom.v`: the end of `s1ind_comt`'s line at a stuck composition equal in the model to the motive at the environment extended by the scrutinee, from the relations of both closures to the context's environment |
| `CartesianUniverses/GluingS1indStuckIh.v` | written | here, after C3's `GluingS1indHcom.v`: the motive of the induction on `gs1` at a stuck composition, given its premises at the base and the tube, by `gl_s1ind_comt` moved along the model and `s1stuck_rel` |
| `CartesianUniverses/GluingS1indInd.v` | written | here, after C3's `GluingS1indHcom.v`: the induction on `gs1` that glues `s1ind`, at a normal form and at a stuck composition |
| `CartesianUniverses/GluingS1indRule.v` | written | here, after C3's `GluingS1ind.v` and C4's `GluingPiRules.v` and `GluingIf.v`: the rule `T_s1ind` in the gluing family, the `s1ind` of the variable at the extended environment related in the model to the `s1ind` at the scrutinee |
| `CartesianUniverses/GluingFundamental.v` | written | here, after C3's `GluingFundamental.v`: the fundamental lemma of the gluing family, each case by its rule's semantic lemma, the motive at a Glue type holding its parts' judgments |
| `CartesianUniverses/Soundness.v` | written | here, after C3's `GluingSubst.v` (`glued_subst_id`) and C4-SNe's `Soundness.v`: the glued substitution of a context's variables, a typed term and a valid type related to their normalizations, and equality as equality of normalizations |
| `CartesianUniverses/FaceNormalization.v` | written | here, after C2-Plain's `FaceNormalization.v`, and through it C2's `NormalTrees.v`, its faces without the trees: a typed term's and a valid type's instances on each consistent face related to their normalizations, shared by equal ones; Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23) |
| `CartesianUniverses/RowConsistency.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowTyping.v` (which holds C4's booleans since 2026-11-13) with C4's normalization function, completeness theorem and its computations, for `LibCubical/ConsistencyRow.v` |
| `CartesianUniverses/Consistency.v` | written | here, following C3's `Consistency.v`, and through it C1c's `ConsistencyNbe.v`: consistency from the completeness of normalization by evaluation; since 2026-11-13 `LibCubical/ConsistencyRow.v`'s `Make` at C4's row of consistency |
| `CartesianUniverses/Decision.v` | written | here, following C2-Plain's `Decision.v`: equality of terms and of types under no hypotheses decided by comparing normalizations; Sterling and Angiuli, arXiv 2101.11479v2, Corollary 47 (p. 12) |
| `CartesianUniverses/Restriction.v` | written | here, following the case analysis of C3's `Restriction.v`: equality under hypotheses from equality on each face |
| `CartesianUniverses/FaceDecision.v` | written | here, following C2-Plain's and C3's `FaceDecision.v`: equality under hypotheses decided face by face; Sterling and Angiuli, arXiv 2101.11479v2, Remark 48 (p. 12); Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23) |
| `CartesianUniverses/Injectivity.v` | written | here, following C4-SNe's `Injectivity.v` and C3's `Inversion.v`: Π, Σ and path types injective under no hypotheses, from normalization by evaluation; Abel, Öhman and Vezzosi, PACMPL 2 (POPL) 2018, Article 23, Theorem 3.25 (p. 23:21) |
| `CartesianUniverses/InjectivityFaces.v` | written | here, following C3's `Inversion.v` and the `path_eq` of C3's `Injectivity.v`: Π, Σ and path types injective under hypotheses, face by face from `Injectivity.v` |
| `CartesianUniverses/InjectivityGlue.v` | written | here, following C3's `Injectivity.v`, its `glue_eq`, and C4's `Injectivity.v`: Glue types injective under no hypotheses at cofibrations that do not hold, from their readings, whose parts are normal forms of the type's own parts by the gluing at the identity substitution: the cofibrations equivalent, the bases equal, and the fibers and equivalences equal under the cofibration; and under hypotheses with a unifier they entail and satisfy, after C3's `HypInversion.v`'s `glue_inv_prime`, by comparing them at the unifier |
| `CartesianUniverses/HeadInversion.v` | written | here, from `NfOfInv.v`'s `nfty_of_inv` and `Injectivity.v`, after C4-SNe's `Checker.v`: valid types inverted by the head of their normal types |
| `CartesianUniverses/CheckerCtx.v` | written | here, for C4's model, its environments after `NbeSemComplete.v`'s `cenv_ctx`: contexts of closures for the checker, related to contexts of types |
| `CartesianUniverses/CheckerHead.v` | written | here, for C4's model, after `teq_`'s `teq_glue_r` and `teq_el_r`: the head of a closure for the checker, by unfolding |
| `CartesianUniverses/CheckerParts.v` | written | here, for C4's model, from `NbeKanPiLaws.v`'s `cteq_pi_fam` and `cteq_pi_parts`, `NbeKanSigmaLaws.v`'s `cteq_sigma_parts`: the parts of a closure's head related to the parts of types |
| `CartesianUniverses/CheckerConv.v` | written | here, following C4's `Decision.v`'s `ty_eq_dec`, with `GluingPiParts.v`'s `nbety_of_cteq`: closures compared by reading them back, the equality of their types decided under no hypotheses |
| `CartesianUniverses/CheckerConvFaces.v` | written | here, following C4's `FaceDecision.v`'s `ty_eq_on_faces`: closures related to types under cofibration hypotheses face by face, and the equality of their types decided by comparing readings at each solved face's unifier |
| `CartesianUniverses/CheckerCtxCof.v` | written | here, for C4's model, after C3's `CheckerCases.v`'s `lookup` and C4's `FaceDecision.v`: the closures of variables, and contexts of closures related to contexts of types under cofibration hypotheses face by face, and closures related to types under none |
| `CartesianUniverses/CheckerCases.v` | written | here, following C3's `CheckerCases.v`'s `principal`, `inferred`, `checked`, `check_inferred` and `infer_var`, for closures: the checker's decisions over closures, variables, an inferred closure checked against an expected one, and the dispatch on hypotheses that are none or absurd |
| `CartesianUniverses/TermInversion.v` | written | here, following C3's `Inversion.v`, its `typed_as` and `has_ty_inv`, with the rules of codes and lifts, and C3's `CheckerIntro.v`, its `lam_inv_hyp`, `pair_inv_hyp` and `plam_inv_hyp`, by `InjectivityFaces.v`: the inversion of term typing, and of λ, pairs and path abstractions at a Π, Σ or path type under hypotheses (`plam_inv_cof` moved from `CheckerPlam.v`, review 9e43a4fd) |
| `CartesianUniverses/CheckerSyn.v` | written | here, for C4's model, from `CheckerCtx.v`'s `crel_ty_wf` at each face's unifier, `NbeSemDsubst.v`'s `cteq_ty_dsubst` and `GluingTieLaws.v`'s `comp_eq_shift_reflect`: closures read from syntax related to their types under hypotheses, and contexts of closures extended |
| `CartesianUniverses/CheckerBool.v` | written | here, following C3's `CheckerCases.v`, its `forms`, `infers`, `checks`, `chk_of_inf`, `infer_bool` and `infer_if`, and C3's `CheckerTypes.v`, its `form_pi` and `form_sigma`, for closures: the deciders' types over closures, booleans, `if`, and the formation of the booleans, Π and Σ types |
| `CartesianUniverses/CheckerElim.v` | written | here, following C3's `CheckerRules.v`, its `infer_app`, `infer_fst` and `infer_snd`, and `CheckerPair.v`, the head's Π or Σ head read off its inferred closure's reading and unfolding (`CheckerFormer.v`'s `read_pi`, `read_sigma` and `former_parts`), once for both formers (`read_inferred`) and the family's closure at the argument's or first projection's value: applications and projections inferred under absurd hypotheses, and the parts of the head's closure under none |
| `CartesianUniverses/CheckerElimPointed.v` | written | here, following `CheckerElim.v`'s parts of a head's closure under no hypotheses, after `CheckerPair.v`'s `check_pair_pointed`: the head's closure read at the unifier of the face the hypotheses entail (`CheckerFormer.v`'s `read_pi_pointed`, `read_sigma_pointed` and `former_parts_pointed`, once for both formers by `read_inferred_pointed`), the argument's or first projection's value taken at its instance there: applications and projections inferred under pointed hypotheses, and so under none, at the empty face, combined with those under absurd ones (`infer_app`, `infer_fst`, `infer_snd`) |
| `CartesianUniverses/CheckerFamily.v` | written | here, for C4's model, from `CheckerPair.v`'s former `crel_sigma_fst`, after `CheckerParts.v`'s section `Former` and `NbeSemMotive.v`'s `csem_motive`: the family of a closure unfolded to a former, at a term's value, related to a type's family at the term, and its instances at Π and Σ |
| `CartesianUniverses/CheckerReadHead.v` | written | here, for C4's model, from `CheckerFormer.v`'s `read_former` and `read_former_pointed`, stated over any type of parts, which `CheckerPathHead.v`'s `read_path` and `read_path_pointed` repeated at path types (review 9e43a4fd): the head of a closure read under no hypotheses, and at a face's unifier under pointed ones, once for every former, and under pointed ones for formers whose instances need not keep them at their head |
| `CartesianUniverses/CheckerFormer.v` | written | here, for C4's model, after `CheckerParts.v`'s section `Former` and the head readings of `CheckerLam.v` and `CheckerPair.v`: the head of a closure read under no hypotheses, and at a face's unifier under pointed ones, by `CheckerReadHead.v`'s `read_head` at every former with a domain and a family, and its instances at Π and Σ, and the parts of such a closure related to a type's, under no hypotheses or, read at a face's unifier, under pointed ones (`CheckerPair.v`'s former `pair_parts` and `pair_parts_pointed`) |
| `CartesianUniverses/CheckerLam.v` | written | here, following C3's `CheckerIntro.v`, its `check_lam`, whose Π head is read off a closure's reading and unfolding (`CheckerFormer.v`'s `read_pi`, `CheckerParts.v`'s `crel_pi_at`), and under pointed hypotheses at the face's unifier (`read_pi_pointed`, `CheckerPointed.v`): λ checked under no, absurd or pointed hypotheses; the case under no hypotheses is the pointed one at the empty face |
| `CartesianUniverses/CheckerPair.v` | written | here, following C3's `CheckerIntro.v`, its `check_pair`, and `CheckerLam.v`, the Σ head read off a closure's reading and unfolding (`CheckerFormer.v`'s `read_sigma`, `CheckerParts.v`'s `crel_sigma_at`) and the family's closure at the first component's value (`CheckerFamily.v`'s `crel_sigma_fst`), and under pointed hypotheses at the face's unifier (`read_sigma_pointed`, `CheckerPointed.v`), the first component's value taken at its instance there: pairs checked under no, absurd or pointed hypotheses; the case under no hypotheses is the pointed one at the empty face |
| `CartesianUniverses/CheckerPointed.v` | written | here, for C4's model, after `CheckerSyn.v`'s `crel_ty_syn` and `CartesianInterval/Pointed.v`'s `face_entails`, with `GluingEnvStage.v`'s `cenv_per_stage`: closures related to types at every stage, and under pointed hypotheses face by face exactly when at the unifier of the face they entail; contexts and types related under such hypotheses read at the unifier, and back; a cofibration they do not entail does not hold at the unifier |
| `CartesianUniverses/CheckerTmConv.v` | written | here, following C4's `CheckerConv.v` and `CheckerConvFaces.v`, with `Decision.v`'s `tm_eq_dec` and `FaceDecision.v`'s `tm_eq_dec_cof`: a typed term's value at a context of closures read back at a closure related to its type, and the equality of two typed terms decided by comparing readings, face by face, for every related context at once |
| `CartesianUniverses/CheckerShift.v` | written | here, for C4's model, after `CheckerPointed.v`'s `crel_ctx_cof_pointed`, with C1a's `Unifiers.v` (`sat_face`, `face_solve`): a stage that makes the hypotheses hold factors through a solved face's unifier, so a context or type related to closures under them is related at it, past a fresh dimension to the closures moved along the shift (and a type related at a pointed face's unifier there is related under the shifted hypotheses), and under stronger hypotheses |
| `CartesianUniverses/CheckerS1.v` | written | here, following C3's `CheckerS1.v`, its `form_s1`, `infer_point` and `infer_s1ind`, for closures as `CheckerBool.v`'s `infer_if`: the loop branch checked at the closures moved past a fresh dimension, its endpoints compared with the base branch by `CheckerTmConv.v`'s `tm_eq_closed` |
| `CartesianUniverses/CheckerSplit.v` | written | here, following C3's `CheckerIntro.v`, its `check_abort` and `check_split`, for closures: the branches checked at the closures related under the stronger hypotheses (`CheckerShift.v`'s `ctx_of_le`, `ty_of_le`) and compared where both cofibrations hold by `CheckerTmConv.v`'s `tm_eq_closed` |
| `CartesianUniverses/CheckerPathHead.v` | written | here, for C4's model, from `NbeSemPath.v`'s `cteq_path_line` and `cteq_path_end` (moved from `CheckerParts.v`), `CheckerPointed.v`'s `crel_ty_at` for the line moved past a dimension: the parts of a path closure related to a type's, and the head of a closure read as a path type under no hypotheses, and at a face's unifier under pointed ones (`CheckerReadHead.v`'s `read_head` and `read_head_pointed` at path types) |
| `CartesianUniverses/CheckerGlueHead.v` | written | here, for C4's model, after `CheckerHead.v`'s `cwhd_path`, `NbeNePath.v`'s `teq_path_head` and `CheckerPathHead.v`'s `read_path` and `read_path_pointed`: a closure equal to a Glue type whose cofibration does not hold unfolds to one, and the head of a closure read as such a Glue type under no hypotheses by `CheckerReadHead.v`'s `read_head`, its parts paired with that fact, and at a face's unifier under pointed hypotheses that do not entail the cofibration, by its `read_head_at`, each unfolded by a second search to a Glue closure whose cofibration does not hold at its stage |
| `CartesianUniverses/CheckerGlueParts.v` | written | here, for C4's model, after `CheckerPathHead.v`'s `crel_path_at` and `crel_path_line`, and `GluingTieEval.v`'s `gtie_eval` for the environment of a context at a stage: the parts of a Glue closure related to a Glue type whose cofibration does not hold, its cofibration equivalent to the type's, its base related to the type's, its fiber related to the type's under hypotheses that entail the type's cofibration, and its equivalence and its equivalence type related to the type's where the cofibration holds, the type's equivalence typed there and its value at related closures related to the closure's |
| `CartesianUniverses/CheckerGlueEquiv.v` | written | here, for C4's model, after `CheckerPlam.v`'s `path_end_read` and `end_read_dec`: a term at the base compared with the type's function applied to a term at the fiber by its reading against the closure's function applied to the term's value, face by face, decided, and a term compared with a value given at each face's unifier by their readings there stated once, for any value, the comparison, that both sides read back, and the decision |
| `CartesianUniverses/CheckerGlueEquivEq.v` | written | here, for C4's model, after `CheckerGlueEquiv.v`'s `glue_fun_read_at` and `glue_fun_eq`: a term at a Glue type's equivalence type compared with the type's equivalence by its reading against the closure's equivalence, face by face under the cofibration, decided by `CheckerGlueEquiv.v`'s `read_faces_dec` |
| `CartesianUniverses/CheckerGlueCheck.v` | written | here, following C3's `CheckerGlue.v`, its `glue_check_inv` and `check_glue`, for closures, as `CheckerPlamPointed.v`'s `check_plam_pointed`: the inversion of `glue` under no hypotheses that entail neither cofibration, and `glue` checked under absurd hypotheses at the booleans; under none, it is checked as under pointed ones at the empty face (`CheckerGlueCheckPointed.v`'s `check_glue_nil`) |
| `CartesianUniverses/CheckerUnglue.v` | written | here, following C3's `CheckerGlue.v`, its `unglue_infer_inv` and `infer_unglue`, for closures, as `CheckerGlueCheckPointed.v`'s `check_glue_pointed`: the inversion of `unglue` under no hypotheses that entail neither cofibration, `unglue` inferred under absurd ones, and under none as under pointed ones at the empty face (`infer_unglue_nil`) |
| `CartesianUniverses/CheckerGluePointed.v` | written | here, for C4's model, after `CheckerPlamPointed.v`'s `plam_parts_pointed`, `CheckerGlueEquiv.v`'s `glue_fun_eq` and `CheckerGlueEquivEq.v`'s `glue_equiv_eq`: the parts of a Glue closure read at a face's unifier, related under hypotheses that entail the face's equations, and the comparisons of the equivalence and its function there, at the closures moved to the unifier |
| `CartesianUniverses/CheckerGlueCheckPointed.v` | written | here, following C3's `CheckerGlue.v`, its `glue_check_inv` and `check_glue`, for closures under pointed hypotheses, as `CheckerPlamPointed.v`'s `check_plam_pointed`: `glue` checked under hypotheses that entail a solved face's equations and not its cofibration, by the closure's instance at the face's unifier read as a Glue type and `CheckerGluePointed.v`'s parts and comparison; under no hypotheses, at the empty face (`check_glue_nil`) |
| `CartesianUniverses/CheckerUngluePointed.v` | written | here, following C3's `CheckerGlue.v`, its `unglue_infer_inv` and `infer_unglue`, for closures under pointed hypotheses, as `CheckerGlueCheckPointed.v`'s `check_glue_pointed`: `unglue` inferred under hypotheses that entail a solved face's equations and not its cofibration, by the instance of its argument's closure at the face's unifier read as a Glue type and `CheckerGluePointed.v`'s parts and comparison |
| `CartesianUniverses/CheckerView.v` | written | here, following C3's `Checker.v`, its `decisiveb`, with hypotheses read through a face's unifier: the views of hypotheses as absurd or pointed, a face and its unifier found by search (`find_point`), and the cases under each combined (`by_head`, `by_glue`) |
| `CartesianUniverses/Checker.v` | written | here, following C3's `Checker.v`, its `bidir` and `tc`, with C4's universes, decodings, lifts and codes: the fragment, and the checker's recursion on the syntax over it, combining the cases of the checker on closures |
| `CartesianUniverses/CheckerDecision.v` | written | here, following C3's `CheckerDecision.v`, for the checker on closures: contexts decided type by type at their closures (`ctx_dec`), and well-formedness, typing and typability decided there, inference returning a principal type's closure |
| `CartesianUniverses/CheckerPath.v` | written | here, following C3's `CheckerTypes.v` and `CheckerRules.v`, their `form_path` and `infer_papp`, for closures: the line formed at the closures moved past a fresh dimension, and an application's head read as a path closure (`CheckerPathHead.v`'s `read_path`), inferring its line at the application's dimension, and under pointed hypotheses at the face's unifier, after `CheckerElimPointed.v`'s `infer_app_pointed`; the case under no hypotheses is the pointed one at the empty face |
| `CartesianUniverses/CheckerPlam.v` | written | here, following C3's `CheckerIntro.v`, its `check_plam`, and `CheckerLam.v`, for closures: the parts of a path closure read off a closure under no hypotheses (`plam_parts`), path abstractions checked under absurd ones at the booleans, and a body's ends compared with the closure's ends, which are values, by reading both back, as any term is compared with a value related to its own (`end_read_cper`, used by `CheckerGlueEquiv.v`), both read back (`end_reads_cper`) |
| `CartesianUniverses/CheckerPlamPointed.v` | written | here, following C3's `CheckerIntro.v`, its `check_plam`, `CheckerPlam.v` and `CheckerLam.v`'s `check_lam_pointed`, for closures under pointed hypotheses: the path head read at the unifier of the face they entail (`CheckerPathHead.v`'s `read_path_pointed`), the body checked against its line under the shifted hypotheses, and its ends compared at the unifier's instance with the closure's ends by reading both back; under no hypotheses, at the empty face (`check_plam_nil`), combined with the case under absurd ones (`check_plam`) |
| `CartesianUniverses/CheckerCom.v` | written | here, following C3's `CheckerRules.v`, its `infer_com`, for closures: the line formed and the tube checked at the closures moved past a fresh dimension (`CheckerShift.v`), the base checked against the line at the source, and the two compared where the tube's cofibration holds by `CheckerTmConv.v`'s `tm_eq_closed` |
| `CartesianUniverses/CheckerUnivHead.v` | written | here, for C4's model, after `CheckerPathHead.v` and `HeadInversion.v`: a closure related to a type equal to a universe unfolds to that universe (`NbeReflectU.v`'s `teq_univ_head`), and its head read as a universe under no hypotheses by `CheckerReadHead.v`'s `read_head`, a reading at its hypotheses without its fuel (`univ_reading`); under hypotheses that entail the equations of a stage that makes them hold, at its instance there, a face's unifier under pointed hypotheses among them |
| `CartesianUniverses/CheckerUniv.v` | written | here, after C4-SNe's `Checker.v`, its cases of `TU` and `TEl`, with C4's lifts and levels: universes formed, decodings formed and lifts inferred from their code's closure read at its universe head under no, absurd and pointed hypotheses, each case stated once over a reading at the hypotheses (review 1b5322b2); the cases under no hypotheses are the pointed ones at the empty face |
| `CartesianUniverses/CheckerCodes.v` | written | here, after C4-SNe's `Checker.v`, its case of `cbool`, with C4's levels and codes: `cU`, `cbool` and `cs1` inferred under any hypotheses, `cpi`, `csigma` and `cglue` inferred from their domain's or base's closure read at its universe head (`CheckerUnivHead.v`'s `univ_reading`), each stated once over a reading, under no, absurd and pointed hypotheses |
| `CartesianUniverses/CheckerCodePath.v` | written | here, after `CheckerCodes.v`'s codes of families and `CheckerPath.v`'s `form_path`: `cpath` inferred from its line's closure, inferred past a fresh dimension and read as a universe under the shifted hypotheses, its ends checked against the line's decodings, under no, absurd and pointed hypotheses, the last at the lifted unifier |
| `CartesianUniverses/CheckerGlue.v` | written | here, following C3's `CheckerTypes.v`, its `form_glue`, at contexts of closures as `CheckerCodes.v`'s `infer_cglue_by`: Glue types formed, the fiber and the equivalence under the hypotheses with the cofibration added |
| `CartesianUniverses/NbeS1indSideTerm.v` | written | here, after C4's `NbeSemS1indCong.v`: the `s1ind` of terms at a stuck scrutinee related to the evaluation of `s1ind_comt` it reads, by `s1var_side` at `s1bsub`, the loop branch's redex moved along cofinal and similar environments |
| `CartesianUniverses/GluingS1indStuckRel.v` | written | here: `s1ind_comt`'s reading at a stuck scrutinee related to the `s1ind` of the variable at the motive, by `s1ind_side_term` at the context extended by the circle, moved along cofinal and similar environments |
| `CartesianUniverses/GluingEnvModel.v` | written | here, following C3's `GluingEnv.v`: judgments at an instance, and a term glued along the model |
| `CartesianUniverses/GluingEnv.v` | written | here, following C3's `GluingEnv.v`: glued substitutions, holding the relation of `GluingTie.v` beside gluing |
| `CartesianUniverses/GluingEnvExtend.v` | written | here, following C3's `GluingEnv.v`: extending a glued substitution, and judgments at one |
| `CartesianUniverses/GluingSemantic.v` | written | here, following C3's `GluingSemantic.v`: the semantic judgments, with variables, booleans and conversion |
