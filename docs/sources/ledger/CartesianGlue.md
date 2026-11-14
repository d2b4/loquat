# Source ledger: CartesianGlue

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianGlue

C2, C1c with Glue types, the second row of map section 7. Written
here, following Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
Licata, "Syntax and models of Cartesian cubical type theory" (MSCS 31,
2021, published version), and C1c's files. No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianGlue/Syntax.v` | written | Angiuli et al., MSCS 2021, §2.4 (p. 440), §2.7 (pp. 442, 444), §§2.8–2.10 (pp. 445–446), §2.11 (p. 447), §2.13 (p. 451); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4); σ-calculus operations (Abadi et al., JFP 1991, authors' version, §3.1, pp. 10–11); C1c's `Syntax.v` [1] |
| `CartesianGlue/Row.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C2's names for the module types of `LibCubical`; holds `ty_subst1` since 2026-11-13, moved from `RowEquivTyping.v` |
| `CartesianGlue/RowContexts.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C2's operations, membership of contexts, computations and laws for `LibCubical/ContextLaws.v`; holds `tm_dsubst_pair` and `tm_dsubst_plam` since 2026-11-13, moved from `RowLaws.v` |
| `CartesianGlue/RowTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowLaws.v` since 2026-11-13, with C1a's entailment and order, C2's judgments, its well-formed contexts and the rules for `LibCubical/KanSystemsRow.v`; holds C2's contractible types and homotopy fibers, their definitions and those of equivalences and their functions, `wf_ty_dshift` and `ty_subst1_shift` since 2026-11-13, moved from `RowEquivTyping.v` and `RowGlueTyping.v`; `ty_subst1_var0_shift`, `wf_ty_weaken`, `has_ty_weaken`, `TE_refl` and `E_app` moved here from `RowEquivTyping.v` and `RowGlueTyping.v` on 2026-11-13, for `RowComPiSigmaTyping.v` |
| `CartesianGlue/RowLaws.v` | written | The reuse pilot's rows of laws (`docs/experiments/cubical-reuse.md`, "`ComGlueLaws.v` whole, with `ComGlue.v`"): C2's substitutions, computation rules and laws for `LibCubical/ComGlueLaws.v`; `RowTyping.v` extends it |
| `CartesianGlue/Equivalences.v` | written | `LibCubical/Equivalences.v` at C2's row, since 2026-11-13; the definitions were written for C2 following Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), and Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4) |
| `CartesianGlue/ComGlue.v` | written | `LibCubical/ComGlue.v` at C2's row, since 2026-11-13; the definitions were written for C2 following Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (pp. 448–449) |
| `CartesianGlue/Typing.v` | written | Angiuli et al., MSCS 2021, §§2.4–2.7 (pp. 440–442), §2.8 (p. 445), §2.9 (p. 446), §2.10 (pp. 446–447), §2.11 (pp. 447–449), §2.13 (p. 451); C1c's `Typing.v`; at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it [2] |
| `CartesianGlue/Examples.v` | written | Angiuli et al., MSCS 2021, §2.7 (pp. 442–444), §2.11 (pp. 447–449) |
| `CartesianGlue/IdentityFibers.v` | written | Angiuli et al., MSCS 2021, §2.7 (pp. 442–443) |
| `CartesianGlue/IdentityEquiv.v` | written | Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (pp. 447–449) |
| `CartesianGlue/SyntaxLaws.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); C1c's `SyntaxLaws.v`; the laws derived from its inductions are `LibCubical/DimSubst.v`'s since 2026-11-02 |
| `CartesianGlue/SubstLaws.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); C1c's `SubstLaws.v`; the laws derived from its inductions are `LibCubical/TermSubst.v`'s since 2026-11-02; holds `ty_subst1_shift`, from `LibCubical/TermSubst.v`, since 2026-11-13 |
| `CartesianGlue/ContextLaws.v` | written | `LibCubical/ContextLaws.v` at C2's row of contexts, since 2026-11-13; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6, weakening and exchange (p. 441), whose renamings between contexts its laws serve; C1c's `ContextLaws.v` |
| `CartesianGlue/Induction.v` | written | The judgments of `Typing.v`; Angiuli et al., MSCS 2021, §2.7 (p. 442), §2.8 (p. 445), §2.9 (p. 446), §2.10 (p. 447); C1c's `Induction.v` |
| `CartesianGlue/ComGlueLaws.v` | written | `LibCubical/ComGlueLaws.v` at C2's row of laws, since 2026-11-13; the lemmas were written for C2 following Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6 (p. 441), §2.11 (pp. 448–449) |
| `CartesianGlue/CofStability.v` | written | Angiuli et al., MSCS 2021, §2.4 (p. 439); C1c's `CofStability.v`, with C1c's `Injectivity.tm_eq_or` |
| `CartesianGlue/DimStability.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436); C1c's `DimStability.v` |
| `CartesianGlue/Renaming.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); C1c's `Renaming.v`; holds `EquivTyping.v`'s context presupposed (C1c's `Presupposition.v`) and two weakenings of equal types since 2026-11-13; holds `CtxConv.v`'s `in_ctx_wf` since 2026-11-13; holds `Injectivity.v`'s `wf_glue_inv` since 2026-11-13, for `RowTyping.v` |
| `CartesianGlue/Substitution.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); C1c's `Substitution.v` |
| `CartesianGlue/SubstInstances.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); C1c's `SubstInstances.v`, unchanged over C2's terms; since 2026-11-13 `LibCubical/SubstInstancesRow.v`'s `Make` at C2's row of instances |
| `CartesianGlue/RowSubstInstances.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowContexts.v` with C2's `scons`, C1a's `dcomp` and the laws of substitutions for `LibCubical/SubstInstancesRow.v` |
| `CartesianGlue/DimConv.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4, equality reflection (pp. 439–440); Huber, arXiv 1607.04156v2, the observation before Remark 4.18 (p. 23); C1c's `DimConv.v` |
| `CartesianGlue/Reduction.v` | written | Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §2 (pp. 2–4; Glue, p. 3), its path types dependent over the dimension, where Huber's `Path` is not; Angiuli et al., MSCS 2021, §2.11 (pp. 448–449); C1c's `Reduction.v` |
| `CartesianGlue/SubjectReduction.v` | written | Huber, arXiv 1607.04156v2, §2 (p. 2); C1c's `SubjectReduction.v` |
| `CartesianGlue/EquivTyping.v` | written | `LibCubical/EquivTypingRow.v` at C2's row of equal types of equivalences, since 2026-11-13, which proves its lemmas; its context presupposed and weakenings moved to `Renaming.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443) |
| `CartesianGlue/RowEquivTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowTyping.v` with the rules and lemmas for `LibCubical/EquivTypingRow.v`; `ty_subst1_var0_shift`, `wf_ty_weaken` and `has_ty_weaken` moved to `RowTyping.v` on 2026-11-13 |
| `CartesianGlue/Injectivity.v` | written | Huber, arXiv 1607.04156v2, §3, rule Gl-E (p. 7), differing from it in judging, not forcing, and in Glue types whose cofibrations entail each other, with partial types equal on the cofibration for the Glue types forced equal there; C1c's `Injectivity.v`; CartesianInterval's `entails_nil_or` for the disjunction property; its `wf_glue_inv` moved to `Renaming.v` on 2026-11-13 |
| `CartesianGlue/NormalForms.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9), Appendix C, Fig. 12 (p. 22), whose `fhcom` holds one family of normal forms on `i = r ∨ φ`, here a normal base and a system as tube; C1c's `NormalForms.v` |
| `CartesianGlue/Shapes.v` | written | C1c's `Model.v` (the size of types) and `NormalForms.v` (shapes), with Glue |
| `CartesianGlue/ConstSystems.v` | written | C1c's `NormalForms.v` (the side conditions of a neutral composition) |
| `CartesianGlue/OpenComputability.v` | written | Huber, arXiv 1607.04156v2, §3, Case Gl-C (p. 8); C1c's `OpenComputability.v` |
| `CartesianGlue/OpenTypes.v` | written | Huber, arXiv 1607.04156v2, §3, rule Gl-C (p. 7); C1c's `OpenTypes.v` |
| `CartesianGlue/OpenStability.v` | written | Huber, arXiv 1607.04156v2, Lemma 3.6 (p. 10); C1c's `OpenStability.v` |
| `CartesianGlue/OpenGlue.v` | written | Huber, arXiv 1607.04156v2, §3, Case Gl-C (p. 8), rule Gl-E (p. 7), differing in annotations of `unglue` judgmentally equal with cofibrations entailing each other, where Case Gl-C's are forced equal at one, and in `glue_eq`'s departures from Gl-E, which `Injectivity.v`'s row names; the proofs of its lemmas but `whd_cases` are `LibCubical/OpenGlue.v`'s since 2026-11-04 |
| `CartesianGlue/OpenConversion.v` | written | Huber, arXiv 1607.04156v2, Lemmas 3.8 (p. 10) and 3.11 (p. 13), under judgmental equality of types; rule Gl-E (p. 7), by the inversion of `Injectivity.v`; C1c's `OpenConversion.v` |
| `CartesianGlue/Reflection.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9); C1c's `Reflection.v` |
| `CartesianGlue/ReflectionTypes.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9), Appendix C, Fig. 12 (p. 22); C1c's `ReflectionTypes.v` |
| `CartesianGlue/Functionality.v` | written | Angiuli et al., MSCS 2021, §2.5, the functionality principles (p. 441), for every variable at once, and §2.6 (p. 441); C1c's `Functionality.v` |
| `CartesianGlue/OpenSubst.v` | written | Huber, arXiv 1607.04156v2, §4, Definition 4.1 (p. 16), over single substitutions where it takes pairs; C1c's `OpenSubst.v`; the proofs of its lemmas on `osub` and at an instance and a typed substitution are `LibCubical/OpenSubst.v`'s since 2026-11-02, and since 2026-11-13 `osub` and its lemmas are `LibCubical/OpenSubstRow.v`'s `Make` at C2's row of computable substitutions |
| `CartesianGlue/RowOpenSubst.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPathTyping.v` (since 2026-11-13; of `RowComPiSigmaTyping.v`, `RowComGlueTyping.v`, `RowWeakGlueTyping.v`, `RowFiberTyping.v`, and of `RowFillTyping.v` before) with C2's computability of open types and terms, its renamings, and the computations, laws, rules and lemmas, for `LibCubical/OpenSubstRow.v`; `RowOpenIntro.v` extends it; `ren_ok` and `ren_ok_shift` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianGlue/OpenIf.v` | written | Huber, arXiv 1607.04156v2, Lemma 4.10 (p. 19); C1c's `OpenIf.v` |
| `CartesianGlue/CtxConv.v` | written | `LibCubical/CtxConvRow.v`'s `Make` at C2's row of the instances of judgments by a unifier, since 2026-11-13, whose lemmas are `LibCubical/UnifierInst.v`'s; its lemma `in_ctx_wf` moved to `Renaming.v`; C1c's `CtxConv.v`; Angiuli et al., MSCS 2021, §2.4 (p. 439) |
| `CartesianGlue/RowCtxConv.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C1a's entailed unifiers and least cofibrations, C2's substitutions of term variables, and the rules and lemmas for `LibCubical/CtxConvRow.v` |
| `CartesianGlue/NormalSystems.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Appendix C, Fig. 12 (p. 22); Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); C1c's `NormalSystems.v` |
| `CartesianGlue/KanSystems.v` | written | `LibCubical/KanSystemsRow.v` at C2's row of typing, since 2026-11-13, whose lemmas are `LibCubical/KanSystems.v`'s; Angiuli et al., MSCS 2021, §2.10 (p. 447); C1c's `KanSystems.v`; at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it |
| `CartesianGlue/KanTyping.v` | written | `LibCubical/KanTypingRow.v` at C2's row of the typing of compositions, since 2026-11-13, whose lemmas are `LibCubical/KanTyping.v`'s; Angiuli et al., MSCS 2021, §2.10 (p. 447); C1c's `KanTyping.v`; its proofs are `LibCubical/KanTyping.v`'s since 2026-11-02; the paper's convention (§2.5, p. 441) types both sides of the equation, `Typing.v`'s rule its left side only |
| `CartesianGlue/RowKanTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowCtxConv.v` with C1a's substitutions of cofibrations and entailed unifiers, C2's substitutions of dimensions, and the rules and lemmas for `LibCubical/KanTypingRow.v`; `wf_ty_dsubst1` since 2026-11-13, moved from `RowPathInversion.v` |
| `CartesianGlue/ComPathTyping.v` | written | Angiuli et al., MSCS 2021, §2.10 (p. 447); C1c's `ComPathTyping.v`; its proofs are LibCubical's, by the functor of `LibCubical/ComPathTypingRow.v` at `RowComPathTyping.v` since 2026-11-13 (`LibCubical/ComPathTyping.v`'s from 2026-11-02) |
| `CartesianGlue/FillTyping.v` | written | `LibCubical/FillTypingRow.v`'s `Make` at C2's row of filling and coercion, since 2026-11-13, whose proofs were `LibCubical/FillTyping.v`'s from 2026-11-02; Angiuli et al., MSCS 2021, §2.7 (pp. 442, 444); C1c's `FillTyping.v` |
| `CartesianGlue/RowFillTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowKanTyping.v` with C1a's shift of a dimension, C2's filling, coercion and premises of `com`, and the rules and lemmas for `LibCubical/FillTypingRow.v` |
| `CartesianGlue/ComPiSigmaTyping.v` | written | Angiuli et al., MSCS 2021, §2.7 (p. 442), §2.8 (p. 445), §2.9 (p. 446); C1c's `ComPiSigmaTyping.v`; its proofs are LibCubical's, by the functor of `LibCubical/ComPiSigmaTypingRow.v` at `RowComPiSigmaTyping.v` since 2026-11-13 (`LibCubical/ComPiSigmaTyping.v`'s from 2026-11-02) |
| `CartesianGlue/ComPiSigmaSteps.v` | written | Angiuli et al., MSCS 2021, §2.8 (p. 445), §2.9 (p. 446); C1c's `ComPiSigmaSteps.v` |
| `CartesianGlue/TypingInversion.v` | written | Angiuli et al., MSCS 2021, §§2.1–2.11, 2.13 (pp. 435–451), equality reflection §2.4 (p. 439); C1c's `TypingInversion.v` |
| `CartesianGlue/FiberTyping.v` | written | Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (p. 448), which type `contr_extend_partial` and `glue_to_fiber` without a derivation; its proofs are LibCubical's since 2026-11-02, by the functor of `LibCubical/FiberTypingRow.v` at `RowFiberTyping.v` since 2026-11-13, which also proves the laws of syntax the file proved before |
| `CartesianGlue/RowFiberTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowFillTyping.v` with C2's `contr_extend` and `glue_to_fiber`, their definitions, computations of substitution and dimension shift, and the laws, rules and lemmas of C2's judgments, for `LibCubical/FiberTypingRow.v` |
| `CartesianGlue/WeakGlueTyping.v` | written | Angiuli et al., MSCS 2021, §2.11 (p. 448); its proofs are LibCubical's, by the functor of `LibCubical/WeakGlueTypingRow.v` at `RowWeakGlueTyping.v` since 2026-11-13, which also proves the two laws of syntax the file proved before (`papp_shift_plam` in C4's form, with a premise C2's and C3's lacked) |
| `CartesianGlue/RowWeakGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowFiberTyping.v` with C2's `wglue`, its definition, computations of dimension substitution and shift, and the laws, rules and lemmas of C2's judgments, for `LibCubical/WeakGlueTypingRow.v` |
| `CartesianGlue/ComGlueTyping.v` | written | Angiuli et al., MSCS 2021, §2.7 (p. 443), §2.11 (pp. 448–449), which derive no typing of the equation's right side; its proofs are LibCubical's, by the functor of `LibCubical/ComGlueTypingRow.v` at `RowComGlueTyping.v` since 2026-11-13 (`LibCubical/ComGlueTyping.v`'s from 2026-11-02) since 2026-11-02, and `entails_all_shift` is C1a's, in `CartesianInterval/NormalEquiv.v` |
| `CartesianGlue/RowComGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowWeakGlueTyping.v` with C2's `icom_glue` and `com_glue`, their definitions, the computations of substitution of one dimension at Glue types and `unglue`, and the laws, rules and lemmas of C2's judgments, for `LibCubical/ComGlueTypingRow.v` |
| `CartesianGlue/RowComPiSigmaTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComGlueTyping.v` with C2's computations of substitution of one dimension at Π and Σ types and their terms, the definitions of `com_sigma` and `com_pi`, and the laws, rules and lemmas of C2's judgments, for `LibCubical/ComPiSigmaTypingRow.v`; `RowOpenSubst.v` extends it |
| `CartesianGlue/RowComPathTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPiSigmaTyping.v` with C2's `com_path` and its parts, their definitions and computations under substitution of dimensions, and the laws, rules and lemmas of C2's judgments, for `LibCubical/ComPathTypingRow.v`; `RowOpenSubst.v` extends it; `com_path`, its parts and the laws they need moved from `RowOpenKanPath.v` |
| `CartesianGlue/OpenKan.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), its first conclusion only, from any `r` to any `r'`; Sterling and Angiuli, arXiv 2101.11479v2, Appendix C, Fig. 12 (p. 22); C1c's `OpenKan.v` |
| `CartesianGlue/OpenKanPath.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), case Pa-C (p. 26), its first conclusion only, from any `r` to any `r'`; C1c's `OpenKanPath.v`; the proofs of its lemmas but `dctx_ins1` are `LibCubical/OpenKanPath.v`'s since 2026-11-02, and since 2026-11-13 the lemmas, `dctx_ins1` with them, are `LibCubical/OpenKanPathRow.v`'s `Make` at C2's row of the Kan operation at path types |
| `CartesianGlue/RowOpenKanPath.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenGlueRules.v` (since 2026-11-13; of `RowOpenIntro.v` before) with C2's `com_path` and its parts, sizes of types, `ocomp_on` and `kan_comp`, C1a's laws of `KanPathSubst.v`, and the lemmas of C2's judgments and computability, for `LibCubical/OpenKanPathRow.v`; `com_path`, its parts and the laws they need moved to `RowComPathTyping.v` on 2026-11-13 |
| `CartesianGlue/OpenKanSigma.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1), filling, (14) (pp. 23–24), and case Si-C (pp. 25–26), its first conclusion only, from any `r` to any `r'`; filling here a composition to a fresh dimension, not along a connection; Angiuli et al., MSCS 2021, §2.8 (p. 445); C1c's `OpenKanSigma.v`; the proofs of its lemmas are `LibCubical/OpenKanSigma.v`'s since 2026-11-02, and since 2026-11-13 its lemmas are `LibCubical/OpenKanSigmaRow.v`'s `Make` at C2's row of the Kan operation at Σ types |
| `CartesianGlue/RowOpenKanSigma.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenKanPath.v` with C2's `com_sigma`, its computations of size and substitution at Σ types, and the lemmas of C2's judgments and computability, for `LibCubical/OpenKanSigmaRow.v`; `fill_tube` moved to `RowComGlueTyping.v`, in its general form, on 2026-11-13; `com_sigma` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianGlue/OpenKanPi.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1), case Pi-C (p. 25), its first conclusion only, from any `r` to any `r'`; Angiuli et al., MSCS 2021, §2.9 (p. 446); C1c's `OpenKanPi.v`, without its `ocomp_com`; the proofs of its lemmas are `LibCubical/OpenKanPi.v`'s since 2026-11-02, and since 2026-11-13 its lemmas are `LibCubical/OpenKanPiRow.v`'s `Make` at C2's row of the Kan operation at Π types |
| `CartesianGlue/RowOpenKanPi.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenKanSigma.v` with C2's `com_pi`, its computations of size, substitution and renaming at Π types and application, and the laws, rules and lemmas of C2's judgments and computability, for `LibCubical/OpenKanPiRow.v`; `RowOpenFiber.v` extends it; `com_pi`, and `kan_ok_coe` in its general form, moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianGlue/RowOpenFiber.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenKanPi.v` with the laws, rules and lemmas of C2's judgments and computability, for `LibCubical/OpenFiberRow.v` (`glue_to_fiber`, `contr_extend`, their definitions and the computation of substitution of one term moved to `RowFiberTyping.v` on 2026-11-13); `RowOpenWeakGlue.v` extends it |
| `CartesianGlue/RowOpenWeakGlue.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenFiber.v` with the computation of size at Glue types (`wglue`, its definition and `csubst1_def` moved to `RowWeakGlueTyping.v` on 2026-11-13, and `icom_glue`, its definition, the substitution of one dimension at Glue types, `has_ty_contr_extend` and `has_ty_equiv_contr` to `RowComGlueTyping.v` the same day), and the laws, rules and lemmas of C2's judgments and computability, for `LibCubical/OpenWeakGlueRow.v`; `RowOpenTermsPiSigma.v` extends it |
| `CartesianGlue/RowOpenTermsPiSigma.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenWeakGlue.v` (since 2026-11-13; of `RowOpenFiber.v`, and of `RowOpenKanPi.v` before) with C2's `lam` and substitution of one term, the computations of substitution at `lam`, and the laws, rules and lemmas, for `LibCubical/OpenTermsPiSigmaRow.v`; `lam` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianGlue/OpenGlueRules.v` | written | Huber, arXiv 1607.04156v2, Lemma 4.16 (3) and (5) (pp. 21–22), computability only: (3)'s first conclusion at the type's own equivalence, and (5)(a) at one `glue` term; the proofs of its theorems were `LibCubical/OpenGlueRules.v`'s from 2026-11-02; since 2026-11-13 `LibCubical/OpenGlueRulesRow.v`'s `Make` at C2's row of the computability of `glue` and `unglue` |
| `CartesianGlue/OpenIntro.v` | written | Huber, arXiv 1607.04156v2, Cases Si-C (p. 7) and Pa-C (p. 8); C1c's `OpenIntro.v`, unchanged; the proofs of its theorems were `LibCubical/OpenIntro.v`'s from 2026-11-02; since 2026-11-13 `LibCubical/OpenIntroRow.v`'s `Make` at C2's row of the computability of introductions |
| `CartesianGlue/RowOpenIntro.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenTerms.v` with C2's computability of open terms and the laws, rules and lemmas for `LibCubical/OpenIntroRow.v` |
| `CartesianGlue/RowOpenGlueRules.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenIntro.v` with C2's renamings and reflection, and the computations, rules and lemmas for `LibCubical/OpenGlueRulesRow.v`; `RowOpenKanPath.v` extends it since 2026-11-13; `E_unglue` moved to `RowComGlueTyping.v` on 2026-11-13; `tm_eq_ren` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianGlue/OpenFiber.v` | written | Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (p. 448); Huber, arXiv 1607.04156v2, Cases Si-C and Pa-C (pp. 7–8); the proofs of its lemmas are `LibCubical/OpenFiber.v`'s and `LibCubical/OpenContr.v`'s since 2026-11-02, and by route (b) of the reuse plan `LibCubical/OpenFiberRow.v`'s functor at `RowOpenFiber.v` since 2026-11-13 |
| `CartesianGlue/OpenWeakGlue.v` | written | Angiuli et al., MSCS 2021, §2.11 (pp. 448–449); Huber, arXiv 1607.04156v2, §3 (pp. 6–8); the proofs of its lemmas are LibCubical's since 2026-11-02, by the functor of `LibCubical/OpenWeakGlueRow.v` at `RowOpenWeakGlue.v` since 2026-11-13 |
| `CartesianGlue/OpenKanGlue.v` | written | Angiuli et al., MSCS 2021, §2.7 (p. 443), §2.11 (p. 449); Huber, arXiv 1607.04156v2, §3; C1c's `ocomp_com` (`OpenKanPi.v`); the proofs of its theorems but `ocomp_com` are `LibCubical/OpenKanGlue.v`'s since 2026-11-04 |
| `CartesianGlue/Restriction.v` | written | Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); C1c's `Restriction.v`, with equality from instances in any context, and C1c's `OpenSubst.v` (judgments at an instance) |
| `CartesianGlue/PathInversion.v` | written | Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23), through `Restriction.v`; `Injectivity.v`'s `path_eq_inv` at each instance; since 2026-11-13 `LibCubical/PathInversionRow.v`'s `Make` at C2's row of path inversion |
| `CartesianGlue/GlueTyping.v` | written | `LibCubical/GlueTypingRow.v` at C2's row of the typing of Glue, since 2026-11-13, whose proofs were `LibCubical/GlueTyping.v`'s from 2026-11-02, but `glue_inv`; its `ty_subst1_shift` moved to `LibCubical/TermSubst.v`, taken by `SubstLaws.v`; Angiuli et al., MSCS 2021, §2.11, the rules of Glue types (p. 447) |
| `CartesianGlue/RowGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C2's row of equal types of equivalences with its Glue types, and the rules and laws for `LibCubical/GlueTypingRow.v`; `TE_refl` and `E_app` moved to `RowTyping.v` on 2026-11-13 |
| `CartesianGlue/Presupposition.v` | written | Angiuli et al., MSCS 2021, §§2.1–2.11 and 2.13 (pp. 435–451); C1c's `Presupposition.v`, with the body of a path abstraction carried with an equality of its type to a path type, inverted by `PathInversion.v` |
| `CartesianGlue/OpenInstances.v` | written | C1c's `OpenInstances.v`, unchanged; Huber, arXiv 1607.04156v2, Remark 4.2 (5) (p. 17); the proofs of its lemmas but `ocompty_bool_wf` are `LibCubical/OpenInstances.v`'s since 2026-11-02, and since 2026-11-13 `ofund_ty` and those lemmas are `LibCubical/OpenInstancesRow.v`'s `Make` at C2's row of instances and computable substitutions under binders |
| `CartesianGlue/RowOpenInstances.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenSubst.v` with C2's computable substitutions and families, the well-formedness of their targets (`osub_wf`, since 2026-11-13, in place of `RowOpenTermsGlue.v`'s definition), its computations through `var` and Π types, and the laws, rules and lemmas, for `LibCubical/OpenInstancesRow.v`; `RowOpenTypeEq.v` extends it; `wf_pi_inv`, `wf_ctx_dshift_cofs`, `wf_ctx_cof_weaken` and `wf_ty_ren` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianGlue/OpenTypeEq.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17) and its proof (p. 28), unary where it relates the images under two substitutions forced equal (Definition 4.1, p. 16); C1c's `OpenFundamental.v`, its cases of Π and Σ types; the proofs of its lemmas are `LibCubical/OpenTypeEq.v`'s since 2026-11-02, and since 2026-11-13 `LibCubical/OpenTypeEqRow.v`'s `Make` at C2's row of the formation and equality of Π and Σ types |
| `CartesianGlue/RowOpenTypeEq.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenInstances.v` with C2's statement of the fundamental lemma for types, its computations through Σ types, and the laws, rules and lemmas, for `LibCubical/OpenTypeEqRow.v`; `RowOpenTypeEqGlue.v` extends it |
| `CartesianGlue/RowOpenTypeEqGlue.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenTypeEq.v` with C2's computations through path types, C1a's laws of instances, and the laws, rules and lemmas, for `LibCubical/OpenTypeEqGlueRow.v`, with fields moved from `RowOpenIntro.v`, `RowOpenGlueRules.v` and `RowOpenTermsGlue.v`; `RowOpenTerms.v` extends it; `TE_trans` and `wf_ty_cof_cons` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianGlue/RowOpenTerms.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenTypeEqGlue.v` with C2's booleans and `if`, the computations of substitution through them and systems, and the laws, rules and lemmas, for `LibCubical/OpenTermsRow.v`, with fields moved from `RowOpenIntro.v`, `RowOpenKanPath.v`, `RowOpenKanPi.v` and `RowOpenTermsGlue.v`; `RowOpenIntro.v` extends it; `ty_dsubst_subst1` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianGlue/OpenTypeEqGlue.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17) and its proof (p. 28), Remark 4.2 (5) (p. 17), unary where it relates the images under two substitutions forced equal (Definition 4.1, p. 16); `OpenTypeEq.v`; the proofs of its lemmas are `LibCubical/OpenTypeEqPath.v`'s and `LibCubical/OpenTypeEqGlue.v`'s since 2026-11-02, and since 2026-11-13 `LibCubical/OpenTypeEqGlueRow.v`'s `Make` at C2's row of the formation and equality of path and Glue types, which defines `ofund_tm` |
| `CartesianGlue/OpenTerms.v` | written | C1c's `OpenFundamental.v`, its cases of variables, booleans, conversion and systems; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), Remark 4.2 (5) (p. 17), unary where Definition 4.1 (p. 16) takes pairs of substitutions; the proofs of its lemmas are `LibCubical/OpenTerms.v`'s and `LibCubical/OpenTermsBool.v`'s since 2026-11-02, and since 2026-11-13 `LibCubical/OpenTermsRow.v`'s `Make` at C2's row of the term clause |
| `CartesianGlue/OpenTermsPiSigma.v` | written | C1c's `OpenFundamental.v`, its cases of the rules of Π, Σ, paths and `com`; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), unary where Definition 4.1 (p. 16) takes pairs of substitutions; `OpenTerms.v`; the proofs of its lemmas are `LibCubical/OpenTermsPiSigma.v`'s and `LibCubical/OpenTermsPathCom.v`'s since 2026-11-02, and since 2026-11-13 `LibCubical/OpenTermsPiSigmaRow.v`'s `Make` at C2's row of the term clause for these rules |
| `CartesianGlue/OpenTermsGlue.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), unary where it relates the images under two substitutions forced equal (Definition 4.1, p. 16); `OpenTerms.v`; the proofs of its lemmas are `LibCubical/OpenTermsGlue.v`'s since 2026-11-02, and since 2026-11-13 the lemmas are `LibCubical/OpenTermsGlueRow.v`'s `Make` at C2's row of the term clause for Glue types |
| `CartesianGlue/RowOpenTermsGlue.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenTermsPiSigma.v` (since 2026-11-13; of `RowOpenGlueRules.v` before) with the computation of substitution at an equivalence's function, and the lemmas of C2's substitutions and computability, for `LibCubical/OpenTermsGlueRow.v` |
| `CartesianGlue/OpenFundamental.v` | written | C1c's `OpenFundamental.v`; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17) and its proof (p. 28), unary where Definition 4.1 (p. 16) takes pairs of substitutions |
| `CartesianGlue/Normalization.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Theorems 41 and 42 (p. 12), the existence of an equal normal form only; C1c's `Normalization.v` |
| `CartesianGlue/NormalTrees.v` | written | Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); C1c's `NormalTrees.v` |
| `CartesianGlue/ModelReduction.v` | written | C1c's `ModelReduction.v`; Huber, arXiv 1607.04156v2, §2 (pp. 2–5) |
| `CartesianGlue/Model.v` | written | C1c's `Model.v`; Huber, arXiv 1607.04156v2, §2 (p. 3) and §3 (pp. 6–8, rules Gl-C and Gl-E on p. 7, cases Gl-C on p. 8), differing from Gl-E in two cofibrations holding together, bases equal at the instance and partial types equal where Gl-E asks the Glue types equal, and from the cases Gl-C in relating terms by their `glue`s' bases at the instance where they ask the `unglue`s equal after every substitution and the terms related on the cofibration |
| `CartesianGlue/ModelUnfold.v` | written | C1c's `Model.v`, its unfolding equations; Huber, arXiv 1607.04156v2, §3 (pp. 6–8, rules Gl-C and Gl-E on p. 7, cases Gl-C on p. 8), differing from them as `Model.v` does |
| `CartesianGlue/ModelExpand.v` | written | C1c's `ModelPer.v`, its closure under reduction; Huber, arXiv 1607.04156v2, §3 (Lemma 3.11, p. 13) |
| `CartesianGlue/ModelPerFaces.v` | written | C1c's `ModelPer.v`, its `core`; Huber, arXiv 1607.04156v2, §3 (Lemma 3.8, p. 10) |
| `CartesianGlue/ModelPer.v` | written | C1c's `ModelPer.v`; Huber, arXiv 1607.04156v2, §3 (Lemma 3.8, p. 10) |
| `CartesianGlue/ModelKripke.v` | written | C1c's `ModelPer.v`, its consequences of `core_all`; Huber, arXiv 1607.04156v2, §3 (pp. 6–8), Lemma 3.6 (p. 10) |
| `CartesianGlue/ModelReducts.v` | written | C1c's `ModelReducts.v`; Angiuli et al., MSCS 31, 2021, §2.7 (p. 442), §2.9 (p. 446), §2.10 (p. 447), §2.11 (p. 448), through C2's `ComGlue.v` |
| `CartesianGlue/ModelCom.v` | written | C1c's `ModelCom.v`, its cases of tubes and `bool`; Huber, arXiv 1607.04156v2, §4 (Theorem 4.19, p. 23), (2) and (3) and a composition from `r` to `r`, not the reduct of (1); the Glue case not proved |
| `CartesianGlue/ModelComPi.v` | written | C1c's `ModelComPi.v`; Huber, arXiv 1607.04156v2, §4 (Theorem 4.19, p. 23); Angiuli et al., MSCS 31, 2021, §2.9 (p. 446) |
| `CartesianGlue/ModelComSigma.v` | written | C1c's `ModelComSigma.v`; Huber, arXiv 1607.04156v2, §4 (Theorem 4.19, p. 23); Angiuli et al., MSCS 31, 2021, §2.8 (p. 445) |
| `CartesianGlue/ModelComPath.v` | written | C1c's `ModelComPath.v`; C2's `OpenKanPath.v`; Huber, arXiv 1607.04156v2, §4 (Theorem 4.19, p. 23); Angiuli et al., MSCS 31, 2021, §2.10 (p. 447) |
| `CartesianGlue/Domain.v` | written | C1c's `Domain.v`; Abel, habilitation thesis, §3.2 (p. 21), §3.7 (p. 32; Fig. 3.6, p. 33); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9) |
| `CartesianGlue/Evaluation.v` | written | C1c's `Evaluation.v`; Abel, habilitation thesis, §3.2 (p. 21), §3.7 (p. 32; Fig. 3.6, p. 33); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9), and Fig. 2 (p. 4) for composition at a Glue type on its cofibration |
| `CartesianGlue/FuelOrder.v` | written | C1c's `FuelOrder.v`; Abel, habilitation thesis, §3.2 (p. 21) |
| `CartesianGlue/Fuel.v` | written | C1c's `Fuel.v`; Abel, habilitation thesis, §3.2 (p. 21) |
| `CartesianGlue/ReadingLaws.v` | written | C1c's `ReadingLaws.v`; C1b's `ReadingLaws.v` |
| `CartesianGlue/ReadingReq.v` | written | C1c's `ReadingLaws.v`; C1b's `ReadingLaws.v` |
| `CartesianGlue/RenLaws.v` | written | C1c's `RenLaws.v`; C1b's `RenLaws.v`; Abel, habilitation thesis, §3.2 (p. 21), which renames nothing |
| `CartesianGlue/EvalRen.v` | written | C1c's `EvalRen.v`; C1b's `EvalRen.v`; Abel, habilitation thesis, §3.2 (p. 21), which renames nothing |
| `CartesianGlue/StageLaws.v` | written | C1c's `StageLaws.v`; C1b's `StageLaws.v` |
| `CartesianGlue/EvalStageExt.v` | written | C1c's `EvalStageExt.v`; C1b's `EvalLaws.v` |
| `CartesianGlue/EvalStage.v` | written | C1c's `EvalStage.v`; C1b's `EvalLaws.v` and `EvalStage.v` |
| `CartesianGlue/Similarity.v` | written | C1c's `Similarity.v`; C1b's `EvalSubst.v`; Abel, habilitation thesis, §3.5 (pp. 25–26, footnote 8) |
| `CartesianGlue/EvalSimilar.v` | written | C1c's `EvalSimilar.v` and `EvalRen.v`; C1b's `EvalSubst.v` |
| `CartesianGlue/Computations.v` | written | C1c's `Computations.v`; Abel, habilitation thesis, §3.2 (p. 21) |
| `CartesianGlue/NbePer.v` | written | C1c's `NbePer.v`; Abel, habilitation thesis, §4.4 (p. 46); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9) |
| `CartesianGlue/NbeClaws.v` | written | C1c's `NbePerLaws.v`, its `claws` and `cteq_laws`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue/NbePerGlue.v` | written | C2's `NbePer.v`, its clauses of Glue types; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9) |
| `CartesianGlue/NbePerLawsGlue.v` | written | C1c's `NbePerLaws.v`, its cases of Π and Σ; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue/NbePerLaws.v` | written | C1c's `NbePerLaws.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue/NbeRegular.v` | written | C1c's `NbeRegular.v` |
| `CartesianGlue/NbeBoolLaws.v` | written | C1c's `NbeBoolLaws.v` |
| `CartesianGlue/NbeSimClo.v` | written | C1c's `NbeSimClo.v` |
| `CartesianGlue/NbeSimNe.v` | written | C1c's `NbeSimClo.v`, its section on neutral readings |
| `CartesianGlue/NbeSimGlue.v` | written | C1c's `NbeSim.v`, its statements and helpers |
| `CartesianGlue/NbeSim.v` | written | C1c's `NbeSim.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue/NbePerExt.v` | written | C1c's `NbePerExt.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue/NbeCofinalGlue.v` | written | C1c's `NbeCofinal.v`, its definitions, lemmas and statements |
| `CartesianGlue/NbeCofinal.v` | written | C1c's `NbeCofinal.v` |
| `CartesianGlue/NbePerShiftGlue.v` | written | C1c's `NbePerShift.v`, its shifting of `cteq`'s Kripke conjuncts; `CartesianInterval/Stability.v`'s `entails_subst` |
| `CartesianGlue/NbePerShift.v` | written | C1c's `NbePerShift.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue/NbePerRen.v` | written | C1c's `NbePerRen.v` |
| `CartesianGlue/NbeCtx.v` | written | C1c's `NbeCtx.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue/NbeGlue.v` | written | C1c's `NbeGlue.v`; Abel, habilitation thesis, §4.5 (p. 47) |
| `CartesianGlue/NbeGlueBool.v` | written | C1c's `NbeGlueBool.v` |
| `CartesianGlue/NbeNePair.v` | written | C1c's `NbeNePair.v` |
| `CartesianGlue/NbeGlueSigma.v` | written | C1c's `NbeGlueSigma.v` |
| `CartesianGlue/NbeNeApp.v` | written | C1c's `NbeNeApp.v` |
| `CartesianGlue/NbeGluePi.v` | written | C1c's `NbeGluePi.v` |
| `CartesianGlue/NbeNePath.v` | written | C1c's `NbeNePath.v` |
| `CartesianGlue/NbeGluePath.v` | written | C1c's `NbeGluePath.v` |
| `CartesianGlue/NbeGlueGlue.v` | written | C1c's `NbeGlueSigma.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9); `CartesianInterval/Faces.v`'s `faces_iff` |
| `CartesianGlue/NbeNeUnglue.v` | written | C1c's `NbeNePair.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9) |
| `CartesianGlue/NbeGlueGlueRefl.v` | written | C1c's `NbeGlueSigma.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9) |
| `CartesianGlue/NbeReify.v` | written | C1c's `NbeReify.v`; Abel, habilitation thesis, §4.5 (pp. 47–48) |
| `CartesianGlue/NbeReifyTyCases.v` | written | C1c's `NbeReify.v`, its type readback; split from `NbeReify.v`; Abel, habilitation thesis, §4.5 (pp. 47–48) |
| `CartesianGlue/NbeReifyTy.v` | written | C1c's `NbeReify.v`, its type readback; split from `NbeReify.v`; Abel, habilitation thesis, §4.5 (pp. 47–48) |
| `CartesianGlue/IfReadings.v` | written | C1c's `IfReadings.v` |
| `CartesianGlue/NbeNeIf.v` | written | C1c's `NbeNeIf.v`; Abel, habilitation thesis, §3.7 (p. 32), §4.5 (p. 47) |
| `CartesianGlue/NbeSubst.v` | written | C1c's `NbeSubst.v`; LogRel-Coq's `Validity/Validity.v` at the pinned commit (`eqSubst`); Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue/NbeSemJudg.v` | written | C1c's `NbeSemJudg.v`; Abel, habilitation thesis, §4.4 (p. 46), §4.5 (p. 48) |
| `CartesianGlue/NbeSemForm.v` | written | C1c's `NbeSemForm.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue/NbeSemVar.v` | written | C1c's `NbeSemVar.v`; Abel, habilitation thesis, §4.4 (pp. 46–47) |
| `CartesianGlue/NbeBeta.v` | written | C1c's `NbeBeta.v`; Abel, habilitation thesis, §3.2 (p. 21); C1c's `EvalStage.v` |
| `CartesianGlue/NbeSemMotive.v` | written | C1c's `NbeSemMotive.v`; Abel, habilitation thesis, §4.4 (p. 46); C1c's `NbeSubst.v` |
| `CartesianGlue/NbeSemPi.v` | written | C1c's `NbeSemPi.v`; Abel, habilitation thesis, end of §4.4 (p. 47) |
| `CartesianGlue/NbeSemSigma.v` | written | C1c's `NbeSemSigma.v`; Abel, habilitation thesis, end of §4.4 (p. 47) |
| `CartesianGlue/NbeSemPath.v` | written | C1c's `NbeSemPath.v`; Abel, habilitation thesis, end of §4.4 (p. 47) |
| `CartesianGlue/NbePlam.v` | written | C1c's `NbePlam.v`; C1c's `NbeBeta.v` |
| `CartesianGlue/NbeSemPathLam.v` | written | C1c's `NbeSemPathLam.v`; Abel, habilitation thesis, end of §4.4 (p. 47) |
| `CartesianGlue/NbeSemIfStage.v` | written | C1c's `NbeSemIfStage.v`; Abel, habilitation thesis, §3.7 (p. 32), §4.5 (p. 47) |
| `CartesianGlue/NbeSemIf.v` | written | C1c's `NbeSemIf.v`; Abel, habilitation thesis, §3.7 (p. 32), §4.5 (p. 47) |
| `CartesianGlue/NbeSplit.v` | written | C1c's `NbeSplit.v`; C1c's `NbeNeIf.v` and `NbeGlue.v` |
| `CartesianGlue/NbeSemSplit.v` | written | C1c's `NbeSemSplit.v`; Abel, habilitation thesis, end of §4.4 (p. 47); C1b's `NbeSemCof.v` |
| `CartesianGlue/NbeUnglueCross.v` | written | C1c's `NbeSplit.v` (`cper_split`) |
| `CartesianGlue/NbeSemGlueTy.v` | written | C1c's `NbeSemForm.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianGlue/NbeGlueEval.v` | written | C1c's `NbeSplit.v` |
| `CartesianGlue/NbeSemUnglue.v` | written | C1c's `NbeSemSigma.v`; Abel, habilitation thesis, end of §4.4 (p. 47) |
| `CartesianGlue/NbeSemGlue.v` | written | C1c's `NbeSemSigma.v`; Abel, habilitation thesis, end of §4.4 (p. 47) |
| `CartesianGlue/NbeComStage.v` | written | C1c's `NbeComStage.v`; C1b's `NbeComNatural.v` and `VcomNatural.v`; Huber, arXiv 1607.04156v2, p. 23 (faces, before Remark 4.18) |
| `CartesianGlue/NbeComRead.v` | written | C1c's `NbeComRead.v`; C1b's `VcomNatural.v` |
| `CartesianGlue/NbeComBool.v` | written | C1c's `NbeComBool.v`; C1b's `NbeComNatural.v` |
| `CartesianGlue/NbeSemComPrem.v` | written | C1c's `NbeSemComPrem.v`; C1b's `NbeSemCom.v` (`sem_com_premises`) and `NbeComEq.v` (`vcom_cof`) |
| `CartesianGlue/NbeSemComBool.v` | written | C1c's `NbeSemComBool.v`; C1b's `NbeSemCom.v` |
| `CartesianGlue/NbeKan.v` | written | C1c's `NbeKan.v` and `OpenKan.v` (`kan_comp`); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4) |
| `CartesianGlue/NbeKanBool.v` | written | C1c's `NbeKan.v` (its case at `bool`); C1c's `NbeComBool.v` |
| `CartesianGlue/NbeKanFill.v` | written | C1c's `NbeKanFill.v` and `OpenKanSigma.v` (`ocomp_fill`); Huber, arXiv 1607.04156v2, Theorem 4.19 (1), filling, (14) (pp. 23–24), in the completeness model; filling here a composition to a fresh dimension, not along a connection |
| `CartesianGlue/NbeKanSigmaLaws.v` | written | C1c's `NbeKanSigmaLaws.v` |
| `CartesianGlue/NbeKanSigma.v` | written | C1c's `NbeKanSigma.v` and `OpenKanSigma.v` (`kan_comp_sigma`); Huber, arXiv 1607.04156v2, Theorem 4.19, case Si-C, pp. 25–26: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianGlue/NbeKanPiLaws.v` | written | C1c's `NbeKanPiLaws.v`; Huber, arXiv 1607.04156v2, Theorem 4.19, case Pi-C, p. 25: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianGlue/NbeKanPiBody.v` | written | C1c's `NbeKanPiBody.v` and `OpenKanPi.v` (`kan_comp_pi`); Huber, arXiv 1607.04156v2, Theorem 4.19, case Pi-C, p. 25: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianGlue/NbeKanPi.v` | written | C1c's `NbeKanPi.v` and `OpenKanPi.v` (`kan_comp_pi`); Huber, arXiv 1607.04156v2, Theorem 4.19, case Pi-C, p. 25: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianGlue/NbeKanPathLaws.v` | written | C1c's `NbeKanPathLaws.v` |
| `CartesianGlue/NbeKanPath.v` | written | C1c's `NbeKanPath.v` and `OpenKanPath.v` (`kan_comp_path`); Huber, arXiv 1607.04156v2, Theorem 4.19, p. 23, case Pa-C, p. 26: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianGlue/NbeKanLine.v` | written | C1c's `NbeKanLine.v` (but for `ckv`) and `OpenKan.v` (`kan_comp`); Huber, arXiv 1607.04156v2, Theorem 4.19, p. 23: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianGlue/NbeKanLinePi.v` | written | C1c's `NbeKanLinePi.v` and `OpenKan.v` (`kan_comp`), its case at Π; Huber, arXiv 1607.04156v2, Theorem 4.19, p. 23, case Pi-C, p. 25: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianGlue/NbeKanGlueOn.v` | written | C2's `OpenKanGlue.v` (`ocomp_com`, a Glue type on its cofibration along the line), read in the completeness model of `NbePer.v` |
| `CartesianGlue/NbeKanFiber.v` | written | C2's `OpenFiber.v` (`ocompty_hfiber`, `kan_comp_hfiber`); Angiuli et al., MSCS 31 (2021), §2.7, `HFiber`, p. 443 |
| `CartesianGlue/NbeKanContr.v` | written | C2's `OpenFiber.v` (`ocomp_contr_path`, `ocomp_contr_extend`); Angiuli et al., MSCS 31 (2021), §2.7, pp. 442–443 |
| `CartesianGlue/NbeKanWglue.v` | written | C2's `NbeSemGlue.v` (`csem_glue`, at one pair of environments) and `OpenWeakGlue.v` (`ocomp_wglue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 448 |
| `CartesianGlue/NbeLineStage.v` | written | C2's `NbeKanContr.v` (`contr_tube_moves`, `cper_eval_dvar`) and `NbeNeUnglue.v` (`cper_shift_comp`) |
| `CartesianGlue/NbeKanWtube.v` | written | C2's `OpenWeakGlue.v` (`ocomp_wglue`, its tube by `ocomp_on_split`); Angiuli et al., MSCS 31 (2021), §2.11, p. 448 |
| `CartesianGlue/NbeKanWhcom.v` | written | C2's `OpenWeakGlue.v` (`ocomp_wglue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 448 |
| `CartesianGlue/NbeKanWeak.v` | written | C2's `OpenWeakGlue.v` (`ocomp_wglue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 448 |
| `CartesianGlue/NbeKanGlueUng.v` | written | C2's `NbeUnglueCross.v` (`cung_cross_on`) and `OpenWeakGlue.v` (`ocomp_on_unglue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 449 |
| `CartesianGlue/NbeKanIcomPrem.v` | written | C2's `OpenWeakGlue.v` (`ocomp_icom_glue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 449 |
| `CartesianGlue/NbeLineInstance.v` | written | C2's `OpenWeakGlue.v` (`ocomp_icom_glue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 449 |
| `CartesianGlue/NbeKanIcomB.v` | written | C2's `OpenWeakGlue.v` (`ocomp_icom_glue`); Angiuli et al., MSCS 31 (2021), §2.11, pp. 448–449 |
| `CartesianGlue/NbeKanIcomTube.v` | written | C2's `OpenWeakGlue.v` (`ocomp_icom_glue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 449 |
| `CartesianGlue/NbeKanIcomFib.v` | written | C2's `OpenFiber.v` (`ocomp_glue_to_fiber`); Angiuli et al., MSCS 31 (2021), §2.11, p. 448 |
| `CartesianGlue/NbeKanIcomW.v` | written | C2's `OpenWeakGlue.v` (`ocomp_icom_glue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 449 |
| `CartesianGlue/NbeKanIcomX.v` | written | C2's `OpenWeakGlue.v` (`ocomp_icom_glue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 449 |
| `CartesianGlue/NbeKanIcom.v` | written | C2's `OpenWeakGlue.v` (`ocomp_icom_glue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 449 |
| `CartesianGlue/NbeKanIcomAlign.v` | written | C2's `OpenKanGlue.v` (`kan_comp_glue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 449 |
| `CartesianGlue/NbeKanAlignTube.v` | written | C2's `OpenKanGlue.v` (`kan_comp_glue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 449 |
| `CartesianGlue/NbeKanAlign.v` | written | C2's `OpenKanGlue.v` (`kan_comp_glue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 449 |
| `CartesianGlue/NbeKanExt.v` | written | C2's completeness model (`NbeKan.v`) |
| `CartesianGlue/NbeKanGlue.v` | written | C2's `OpenKanGlue.v` (`kan_comp_glue`); Angiuli et al., MSCS 31 (2021), §2.11, p. 449 |
| `CartesianGlue/NbeFiberEq.v` | written | C2's `OpenFiber.v` (`ocompty_hfiber`); Angiuli et al., MSCS 31 (2021), §2.7, p. 443 |
| `CartesianGlue/NbeReach.v` | written | Angiuli et al., MSCS 31 (2021), §2.7 (`Contractible`), p. 442 |
| `CartesianGlue/NbeContrEq.v` | written | Angiuli et al., MSCS 31 (2021), §2.7 (`Contractible`), p. 442 |
| `CartesianGlue/NbeEquivContr.v` | written | Angiuli et al., MSCS 31 (2021), §2.7 (`Contractible`, p. 442; `HFiber` and equivalences, p. 443) |
| `CartesianGlue/NbeKanIcomContr.v` | written | Angiuli et al., MSCS 31 (2021), §2.11, p. 449; §2.7 (`HFiber` and equivalences), p. 443 |
| `CartesianGlue/NbeKanIcomKan.v` | written | Angiuli et al., MSCS 31 (2021), §2.11, p. 449; §2.7 (`HFiber` and equivalences), p. 443 |
| `CartesianGlue/NbeKanValid.v` | written | C1c's `NbeKanLine.v` (`ckv`), with Glue clauses; Angiuli et al., MSCS 31 (2021), §2.11, p. 447 |
| `CartesianGlue/NbeKanValidDsubst.v` | written | C1c's `NbeKanLineAll.v` (`ckv_dsubst`), with Glue clauses; Angiuli et al., MSCS 31 (2021), §2.11, p. 447 |
| `CartesianGlue/NbeValidSubst.v` | written | C1c's `NbeValidSubst.v`, with Glue clauses; Angiuli et al., MSCS 31 (2021), §2.11, p. 447 |
| `CartesianGlue/NbeKanLineGlue.v` | written | C1c's `NbeKanLineAll.v`, C2's `NbeKanGlueOn.v`; Angiuli et al., MSCS 31 (2021), §2.11, pp. 447–449 |
| `CartesianGlue/NbeKanLineGlueOff.v` | written | C1c's `NbeKanLineAll.v`; Angiuli et al., MSCS 31 (2021), §2.11, pp. 448–449 |
| `CartesianGlue/NbeKanLineConst.v` | written | C1c's `NbeKanLine.v` (`ckan_line_dup`); Angiuli et al., MSCS 31 (2021), §2.11, pp. 448–449 |
| `CartesianGlue/NbeKanLineGlueAll.v` | written | C1c's `NbeKanLineAll.v`; Angiuli et al., MSCS 31 (2021), §2.11, pp. 448–449 |
| `CartesianGlue/NbeKanLineAll.v` | written | C1c's `NbeKanLineAll.v`; Angiuli et al., MSCS 31 (2021), §2.11, pp. 448–449 |
| `CartesianGlue/NbeSemCom.v` | written | C1c's `NbeSemCom.v`; Huber, arXiv 1607.04156v2, Theorem 4.19, p. 23: (1)'s first conclusion, (2) and (3), in the completeness model, from any `r` to any `r'`; `E_com_refl` not in the theorem; Angiuli et al., MSCS 31 (2021), §2.7, p. 442, the rule of `com`, `E_com_refl` its equation at `r = r'` |
| `CartesianGlue/NbeSemComTypes.v` | written | C1c's `NbeSemComTypes.v`; Angiuli et al., MSCS 31 (2021), §2.8 (p. 445), §2.9 (p. 446), §2.10 (pp. 446–447) |
| `CartesianGlue/NbeSemComGlue.v` | written | C2's `NbeSemCom.v` and `NbeKanLineGlueAll.v`; Angiuli et al., MSCS 31 (2021), §2.11 (p. 449) |
| `CartesianGlue/NbeValidForm.v` | written | C1c's `NbeValid.v` (§ Formation); Angiuli et al., MSCS 31 (2021), §2.11 (p. 447) |
| `CartesianGlue/NbeValidDeep.v` | written | C2's `NbeValidSubst.v` and `NbeKanValidDsubst.v` (`ckv`'s laws), C2's `OpenFundamental.v` (a type's computability at every depth); Angiuli et al., MSCS 31 (2021), §2.11 (p. 447) |
| `CartesianGlue/NbeFundMotive.v` | written | C1c's `NbeFundMotive.v`; Hu, Jang and Pientka, JFP 33 (2023), §6.4, Theorem 6.7, p. 29 |
| `CartesianGlue/NbeFundTyEq.v` | written | C1c's `NbeFundamental.v` (cases `TE_pi`, `TE_sigma`, `TE_path`); Angiuli et al., MSCS 31 (2021), §2.11 (p. 447) |
| `CartesianGlue/NbeFundGlue.v` | written | C1c's `NbeFundamental.v`; Angiuli et al., MSCS 31 (2021), §2.11 (pp. 447–449) |
| `CartesianGlue/NbeFundamental.v` | written | C1c's `NbeFundamental.v`; Hu, Jang and Pientka, JFP 33 (2023), §6.4, Theorem 6.7, p. 29 |
| `CartesianGlue/NbeCompleteness.v` | written | C1c's `NbeCompleteness.v`; Hu, Jang and Pientka, JFP 33 (2023), §6.4, Theorem 6.8, p. 29 |
| `CartesianGlue/RowPathInversion.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowKanTyping.v` with C2's satisfaction of cofibrations, equality of path data, `path_eq_inv`, restriction lemmas and substitution of one dimension in the judgments, for `LibCubical/PathInversionRow.v` (`wf_ty_dsubst1` moved to `RowKanTyping.v` on 2026-11-13) |
| `CartesianGlue/RowConsistency.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowTyping.v` with C2's booleans, normalization function, completeness theorem and its computations, for `LibCubical/ConsistencyRow.v` |
| `CartesianGlue/Consistency.v` | written | C1c's `ConsistencyNbe.v`; since 2026-11-13 `LibCubical/ConsistencyRow.v`'s `Make` at C2's row of consistency |
| `CartesianGlue/FaceDecision.v` | written | C1c's `FaceDecision.v`, the deciders taking one under no hypotheses; Sterling and Angiuli, LICS 2021, arXiv 2101.11479v2, Remark 48, p. 12; Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23) |
| `CartesianGlue/TypeDecision.v` | written | Huber, arXiv 1607.04156v2, §3, rule Gl-E (p. 7), by `Injectivity.v`'s inversion, differing from it in judging, not forcing, and in Glue types whose cofibrations entail each other, with partial types equal on the cofibration for the Glue types forced equal there |
| `CartesianGlue/Inversion.v` | written | C1c's `Inversion.v`, with the rules of `glue` and `unglue` |
| `CartesianGlue/Representatives.v` | written | C1c's systems of normal forms (`NormalForms.v`, `Domain.v`'s `rstuck`) and CartesianInterval's `Unifiers.v`; no source erases parts (Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7, p. 9, write them as partial normal forms) |
| `CartesianGlue/Uniqueness.v` | written | none: C1c's readback writes typed normal forms, so needs no uniqueness up to erasure |
| `CartesianGlue/Gluing.v` | written | C1c's `Gluing.v`; Hu, Jang and Pientka, JFP 33 (2023), §7.2 (from p. 30), through it, differing from it as C1c's does (partial, by shapes, a type taken by its head, Kripke over renamings and dimensions) |
| `CartesianGlue/GluingConv.v` | written | C1c's `GluingConv.v`, its two theorems one by induction on the sizes of shapes; Hu, Jang and Pientka, JFP 33 (2023), §7.2 (from p. 30), through it, a theorem here as the relation takes a type by its head |
| `CartesianGlue/GluingRenaming.v` | written | C1c's `GluingRenaming.v`, with normal forms renamed at `bool` and the `unglue` renamed off a Glue type's cofibration; Hu, Jang and Pientka, JFP 33 (2023), §7.3.1 (Lemma 7.1, p. 33), over renamings, not restricted weakenings, through it |
| `CartesianGlue/GluingTypes.v` | written | C1c's `GluingTypes.v` up to its parts, with a clause at Glue types: cofibrations entailing each other at the stage, the bases glued, and, where the cofibration holds, the parts and the equivalence's function glued; Hu, Jang and Pientka, JFP 33 (2023), §7.2 (from p. 30), through it, a glued type carrying a closure where the paper's carries a semantic type |
| `CartesianGlue/GluingTypeParts.v` | written | C1c's `GluingTypes.v`, its parts of glued types, with the cofibrations, base, part and equivalence of glued Glue types; Hu, Jang and Pientka, JFP 33 (2023), §7.2 (from p. 30), through it |
| `CartesianGlue/GluingReflectionLaws.v` | written | C1c's `GluingReflection.v`, beside it: readings out of fuel glued at a glued type, and readback's cofibrations and systems at Glue types |
| `CartesianGlue/GluingReflection.v` | written | C1c's `GluingReflection.v`, by the relation of `NfOf.v`, with clauses at Glue types; Hu, Jang and Pientka, JFP 33 (2023), §7.3.2 (Theorem 7.2, p. 34), through it |
| `CartesianGlue/GluingReifyTy.v` | written | C1c's `glue_reify_ty` in its `GluingReflection.v`, by the relation `nfty_of` of `NfOf.v`, and at Glue types C2-Plain's `GluingReifyTy.v` |
| `CartesianGlue/GluingEnv.v` | written | C1c's `GluingEnv.v`, at the relation of C2's `Gluing.v`; Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.4, pp. 35–36), through it |
| `CartesianGlue/GluingSemantic.v` | written | C1c's `GluingSemantic.v`, with conversion by `glued_conv` across shapes; Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36), through it |
| `CartesianGlue/GluingPiSigma.v` | written | C1c's `GluingPiSigma.v`, with the skeleton hypotheses of C2's closure under equality; Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36), through it |
| `CartesianGlue/GluingPaths.v` | written | C1c's `GluingPaths.v`, with the endpoints changing shape by `rglued_skel`; Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36), through it |
| `CartesianGlue/GluingCof.v` | written | C1c's `GluingCof.v`, with the skeleton hypotheses of C2's closure under equality; Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36), through it |
| `CartesianGlue/GluingIf.v` | written | C1c's `GluingIf.v`, the neutral `if` related to its normal form by `no_if`; Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36), through it |
| `CartesianGlue/GluingGlue.v` | written | the clause at Glue types of C2's `Gluing.v` and the rules of Glue in `Typing.v` (Angiuli et al., MSCS 2021, §2.11, p. 447, through them); the semantic judgments after Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36) |
| `CartesianGlue/GluingGlueType.v` | written | the clause at Glue types of C2's `GluingTypes.v` and the rule `W_glue` of `Typing.v` (Angiuli et al., MSCS 2021, §2.11, p. 447, through them); the semantic judgments after Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36) |
| `CartesianGlue/GluingSim.v` | written | C1c's `GluingSim.v`, with the clause at Glue types by `Similarity.v`'s `rsim_unglue` and substituted shapes by `rglued_skel`; Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it; the paper has no dimensions, so no similarity of readings |
| `CartesianGlue/GluingSubst.v` | written | C1c's `GluingSubst.v` over C2's terms, with the target's cofibrations stronger than the source's instance (since part (d6c8a)); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it |
| `CartesianGlue/GluingEquiv.v` | written | C2's `NbeSemEquiv.v` read in the gluing relation, at every glued substitution; Angiuli et al., MSCS 31 (2021), §2.7 (pp. 442–443) |
| `CartesianGlue/GluingComBool.v` | written | C1c's `GluingComBool.v`, with each defined reading a normal form of the composition (`nf_of`), the stuck `com` by `no_com` and the constant by `SysFaces.v`'s `tm_eq_faces`, in place of C1c's `ComFaces.v`; Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it |
| `CartesianGlue/GluingValid.v` | written | C1c's `GluingValid.v`, with a clause at Glue types, indexed by the cofibrations of the instance and Kripke in them (decisions.md, 2026-10-23); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it; the paper has no Kan operation, so no validity of lines |
| `CartesianGlue/GluingComPath.v` | written | C1c's `GluingComPath.v`, over C2's terms and its validity of lines indexed by the cofibrations of the instance (decisions.md, 2026-10-23); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it |
| `CartesianGlue/GluingComSigma.v` | written | C1c's `GluingComSigma.v`, over C2's terms and its validity of lines indexed by the cofibrations of the instance (decisions.md, 2026-10-23); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it |
| `CartesianGlue/GluingComPi.v` | written | C1c's `GluingComPi.v`, over C2's terms and its validity of lines indexed by the cofibrations of the instance (decisions.md, 2026-10-23); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it |
| `CartesianGlue/GluingFiber.v` | written | C2's `FiberTyping.v` and `WeakGlueTyping.v` read in the glued judgments, with the rule of `com` at constant lines as a hypothesis; Angiuli et al., MSCS 2021, §2.7 (p. 442) and §2.11 (p. 448); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36) |
| `CartesianGlue/GluingComGlue.v` | written | C2's `ComGlueTyping.v` read in the glued judgments, with the rule of `com` at the lines it composes in as hypotheses; Angiuli et al., MSCS 2021, §2.7 (p. 443) and §2.11 (pp. 448–449); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36) |
| `CartesianGlue/GluingComGlueRule.v` | written | C2's `Evaluation.v` reading of `com` at a Glue line, as `com` at `T` where `∀z.α` holds and `com_glue` elsewhere, read in the glued judgments, with the rule of `com` at the lines `com_glue` composes in as hypotheses; Angiuli et al., MSCS 2021, §2.11 (pp. 448–449); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36) |
| `CartesianGlue/GluingComGlueValid.v` | written | C2's `GluingComGlueRule.v`, `GluingComSigma.v` and `GluingComPath.v`: the validity of the lines the rule at a Glue line composes in, and the rule at a fiber's constant line through the rules at Σ and path lines; Angiuli et al., MSCS 2021, §2.11 (pp. 448–449); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36) |
| `CartesianGlue/GluingCom.v` | written | C1c's `GluingCom.v`, with the case at Glue lines from C2's `GluingComGlueValid.v`; Angiuli et al., MSCS 2021, §2.11 (pp. 448–449); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36) |
| `CartesianGlue/GluingFundamental.v` | written | C1c's `GluingFundamental.v`, with cases at Glue types and their elements and motives under stronger cofibrations; Angiuli et al., MSCS 2021, §2.11 (pp. 447–449); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36) |
| `CartesianGlue/NfOf.v` | written | C1c's normal forms (`NormalForms.v`), here a relation to the terms they are normal forms of; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7, p. 9, for a Glue type's part as a partial normal form |
| `CartesianGlue/NfOfInv.v` | written | C2's `Inversion.v`, inverting a derivation by its head up to equality |
| `CartesianGlue/NfOfCtx.v` | written | C2's `Substitution.v` at the identity substitution |
| `CartesianGlue/NfOfRen.v` | written | C2's `Renaming.v`, for the relation of `NfOf.v` |
| `CartesianGlue/SysFaces.v` | written | C2's `FaceDecision.v`, at a system's faces |
| `CartesianGlue/NfOfUnique.v` | written | C2's `Uniqueness.v`, with systems related at the faces' instances |
| `CartesianGlue/Plain.v` | written | No source treats the restriction; Sterling and Angiuli, LICS 2021, arXiv 2101.11479v2, Fig. 7, p. 9, for normal Glue types with partial elements |
| `CartesianGlue/NbeSemEquiv.v` | written | `EquivTyping.v`'s `equiv_eq`; Angiuli et al., MSCS 31 (2021), §2.7 (pp. 442–443) |
| `CartesianGlue/NbeKanLineEq.v` | written | Angiuli et al., MSCS 31 (2021), §2.5 (p. 441), symmetry and transitivity, and §2.4 (p. 440), the split and absurd hypotheses, through `Typing.v`'s `TE_split` and `TE_absurd` |
| `CartesianGlue/NbeKanLineCong.v` | written | C2's `NbeKanLineGlueAll.v`; Angiuli et al., MSCS 31 (2021), §2.5 (pp. 440–441), §2.11 (pp. 447–449) |
| `CartesianGlue/SyntaxDec.v` | written | C1c's `SyntaxDec.v` |
| `CartesianGlue/Decision.v` | written | C1c's `Decision.v`, the decider for all terms since part (l6a) of the plan lifting plainness, soundness by `NfOf.v`'s relation and `NfOfUnique.v`; Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.5, p. 36); Sterling and Angiuli, LICS 2021, arXiv 2101.11479v2, Corollary 47, p. 12 |
| `CartesianGlue/Primes.v` | written | Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23), through `Restriction.v`'s faces, prime lists written here, which the paper does not name; its prime faces and pointed hypotheses moved to CartesianInterval's `Pointed.v` |
| `CartesianGlue/HypInversion.v` | written | C1c's `Injectivity.v` and `CheckerCases.v`, under any hypotheses by `Primes.v`; Huber, arXiv 1607.04156v2, §3, rule Gl-E (p. 7), by `Injectivity.v`, from which it differs as `Injectivity.v` does, under prime hypotheses only |
| `CartesianGlue/CheckerCases.v` | written | C1c's `CheckerCases.v`, parts decided under given hypotheses, heads read by `whd` |
| `CartesianGlue/CheckerTypes.v` | written | C1c's `CheckerCases.v`, its formation cases, with Glue types; Angiuli et al., MSCS 31 (2021), published version, §2.11 |
| `CartesianGlue/CheckerRules.v` | written | C1c's `CheckerRules.v`, eliminations and `com`, heads read by `whd` |
| `CartesianGlue/CheckerIntro.v` | written | C1c's `CheckerRules.v`, path abstraction and checked introductions; C2's `Inversion.v`, under any hypotheses |
| `CartesianGlue/CheckerGlue.v` | written | Angiuli et al., MSCS 31 (2021), published version, §2.11; Huber, arXiv 1607.04156v2, §3, rule Gl-E (p. 7), through `HypInversion.v`, from which it differs as `Injectivity.v` does, under prime hypotheses only |
| `CartesianGlue/Checker.v` | written | C1c's `Checker.v`, the fragment and recursion taking the hypotheses, with `glue` and `unglue` |
| `CartesianGlue/CheckerDecision.v` | written | C1c's `CheckerDecision.v`, for the fragment under given hypotheses |
| `CartesianGlue/Whd.v` | written | No source: the reading of C2's Glue types under cofibration hypotheses, which C1c has not |

1. `unglue` carries the cofibration and the equivalence of its
   argument's type, as Sterling and Angiuli's takes them as implicit
   arguments.
2. C1c's departures; and the introduction rule of Glue asks that the
   Glue type be a type, and `unglue` that its equivalence be typed,
   which the paper presupposes.
