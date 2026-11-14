# Source ledger: CartesianCircle

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianCircle

C3, C2 with the circle, the third row of map section 7. Written here,
following Sterling and Angiuli, "Normalization for Cubical Type Theory"
(LICS 2021, arXiv 2101.11479v2), for the circle, and C2's files, which
follow Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
"Syntax and models of Cartesian cubical type theory" (MSCS 31, 2021,
published version). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianCircle/Syntax.v` | written | C2's `Syntax.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4), Fig. 10 (p. 21); σ-calculus operations (Abadi et al., JFP 1991, authors' version, §3.1, pp. 10–11) |
| `CartesianCircle/Row.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C3's names for the module types of `LibCubical`; holds `ty_subst1` since 2026-11-13, moved from `RowEquivTyping.v` |
| `CartesianCircle/RowContexts.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C3's operations, membership of contexts, computations and laws for `LibCubical/ContextLaws.v`; holds `tm_dsubst_pair` and `tm_dsubst_plam` since 2026-11-13, moved from `RowLaws.v`; `ty_subst_comp` moved here from `RowSubstInstances.v` on 2026-11-13 |
| `CartesianCircle/RowTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowLaws.v` since 2026-11-13, with C1a's entailment and order, C3's judgments, its well-formed contexts and the rules for `LibCubical/KanSystemsRow.v`; holds C3's contractible types and homotopy fibers, their definitions and those of equivalences and their functions, `wf_ty_dshift` and `ty_subst1_shift` since 2026-11-13, moved from `RowEquivTyping.v` and `RowGlueTyping.v`; `ty_subst1_var0_shift`, `wf_ty_weaken`, `has_ty_weaken`, `TE_refl` and `E_app` moved here from `RowEquivTyping.v` and `RowGlueTyping.v` on 2026-11-13, for `RowComPiSigmaTyping.v` |
| `CartesianCircle/RowLaws.v` | written | The reuse pilot's rows of laws (`docs/experiments/cubical-reuse.md`, "`ComGlueLaws.v` whole, with `ComGlue.v`"): C3's substitutions, computation rules and laws for `LibCubical/ComGlueLaws.v`; `RowTyping.v` extends it |
| `CartesianCircle/Equivalences.v` | written | `LibCubical/Equivalences.v` at C3's row, since 2026-11-13; the definitions were written for C2 following Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), and Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4) |
| `CartesianCircle/ComGlue.v` | written | `LibCubical/ComGlue.v` at C3's row, since 2026-11-13; the definitions were written for C2 following Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (pp. 448–449) |
| `CartesianCircle/Typing.v` | written | C2's `Typing.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4), Figs. 10–11 (p. 21), the equation of `ind_S1` on `hcom_S1` being the one Fig. 11 implements on the model's `fhcom`, its one family on `i = r ∨ φ` a tube and a base here; at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it |
| `CartesianCircle/Examples.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4); Fig. 11 (p. 21), whose equation on the model's `fhcom` `Typing.v` states at `hcom_S1` |
| `CartesianCircle/SyntaxLaws.v` | written | C2's `SyntaxLaws.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); the laws derived from its inductions are `LibCubical/DimSubst.v`'s since 2026-11-02 |
| `CartesianCircle/SubstLaws.v` | written | C2's `SubstLaws.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); the laws derived from its inductions are `LibCubical/TermSubst.v`'s since 2026-11-02; holds `ty_subst1_shift`, from `LibCubical/TermSubst.v`, since 2026-11-13 |
| `CartesianCircle/ContextLaws.v` | written | `LibCubical/ContextLaws.v` at C3's row of contexts, since 2026-11-13; C2's `ContextLaws.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6, weakening and exchange (p. 441), whose renamings between contexts its laws serve |
| `CartesianCircle/Induction.v` | written | C2's `Induction.v`; the judgments of `Typing.v`; Angiuli et al., MSCS 2021, §2.7 (p. 442), §§2.8–2.10 (pp. 445–447); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21), the equation of `ind_S1` on `hcom_S1` being the one Fig. 11 implements on the model's `fhcom`, its one family on `i = r ∨ φ` a tube and a base here |
| `CartesianCircle/ComGlueLaws.v` | written | `LibCubical/ComGlueLaws.v` at C3's row of laws, since 2026-11-13; the lemmas were written for C2 following Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6 (p. 441), §2.11 (pp. 448–449) |
| `CartesianCircle/CofStability.v` | written | C2's `CofStability.v`; Angiuli et al., MSCS 2021, §2.4 (p. 439) |
| `CartesianCircle/DimStability.v` | written | C2's `DimStability.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `CartesianCircle/Renaming.v` | written | C2's `Renaming.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441); holds `EquivTyping.v`'s context presupposed (C1c's `Presupposition.v`) and two weakenings of equal types since 2026-11-13; holds `CtxConv.v`'s `in_ctx_wf` since 2026-11-13; holds `Injectivity.v`'s `wf_glue_inv` since 2026-11-13, for `RowTyping.v` |
| `CartesianCircle/Substitution.v` | written | C2's `Substitution.v`; Angiuli et al., MSCS 2021, §2.6 (p. 441) |
| `CartesianCircle/DimConv.v` | written | C2's `DimConv.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4, equality reflection (pp. 439–440); Huber, arXiv 1607.04156v2, the observation before Remark 4.18 (p. 23) |
| `CartesianCircle/Reduction.v` | written | C2's `Reduction.v`; Huber, arXiv 1607.04156v2, §2 (pp. 2–4), its path types dependent over the dimension, where Huber's `Path` is not; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4), Fig. 11 (p. 21) |
| `CartesianCircle/SubjectReduction.v` | written | C2's `SubjectReduction.v`; Huber, arXiv 1607.04156v2, §2 (p. 2) |
| `CartesianCircle/CtxConv.v` | written | `LibCubical/CtxConvRow.v`'s `Make` at C3's row of the instances of judgments by a unifier, since 2026-11-13, whose lemmas are `LibCubical/UnifierInst.v`'s; its lemma `in_ctx_wf` moved to `Renaming.v`; C2's `CtxConv.v`; Angiuli et al., MSCS 2021, §2.4 (p. 439) |
| `CartesianCircle/RowCtxConv.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C1a's entailed unifiers and least cofibrations, C3's substitutions of term variables, and the rules and lemmas for `LibCubical/CtxConvRow.v` |
| `CartesianCircle/RowRestriction.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowCtxConv.v` with C1a's equations, normal forms, faces, unifiers and instances, C3's stability of judgments under substitutions of dimensions, and the rules and lemmas for `LibCubical/RestrictionRow.v` |
| `CartesianCircle/EquivTyping.v` | written | `LibCubical/EquivTypingRow.v` at C3's row of equal types of equivalences, since 2026-11-13, which proves its lemmas; its context presupposed and weakenings moved to `Renaming.v`; C2's `EquivTyping.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443) |
| `CartesianCircle/RowEquivTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowTyping.v` with the rules and lemmas for `LibCubical/EquivTypingRow.v`; `ty_subst1_var0_shift`, `wf_ty_weaken` and `has_ty_weaken` moved to `RowTyping.v` on 2026-11-13 |
| `CartesianCircle/Injectivity.v` | written | C2's `Injectivity.v`; Huber, arXiv 1607.04156v2, §3, rule Gl-E (p. 7), differing from it in judging, not forcing, and in Glue types whose cofibrations entail each other, with partial types equal on the cofibration for the Glue types forced equal there; its `wf_glue_inv` moved to `Renaming.v` on 2026-11-13 |
| `CartesianCircle/KanSystems.v` | written | `LibCubical/KanSystemsRow.v` at C3's row of typing, since 2026-11-13, whose lemmas are `LibCubical/KanSystems.v`'s; C2's `KanSystems.v`; Angiuli et al., MSCS 2021, §2.10 (p. 447); at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it |
| `CartesianCircle/IdentityFibers.v` | written | C2's `IdentityFibers.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443) |
| `CartesianCircle/IdentityEquiv.v` | written | C2's `IdentityEquiv.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (pp. 447–449) |
| `CartesianCircle/KanTyping.v` | written | `LibCubical/KanTypingRow.v` at C3's row of the typing of compositions, since 2026-11-13, whose lemmas are `LibCubical/KanTyping.v`'s; C2's `KanTyping.v`; Angiuli et al., MSCS 2021, §2.10 (p. 447); its proofs are `LibCubical/KanTyping.v`'s since 2026-11-02; the paper's convention (§2.5, p. 441) types both sides of the equation, `Typing.v`'s rule its left side only |
| `CartesianCircle/RowKanTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowRestriction.v` with C1a's substitutions of cofibrations and entailed unifiers, C3's substitutions of dimensions, and the rules and lemmas for `LibCubical/KanTypingRow.v`; `wf_ty_dsubst1` since 2026-11-13, moved from `RowPathInversion.v` |
| `CartesianCircle/TypingInversion.v` | written | C2's `TypingInversion.v`; Angiuli et al., MSCS 2021, §§2.1–2.11, 2.13 (pp. 435–451), equality reflection §2.4 (p. 439) |
| `CartesianCircle/FillTyping.v` | written | `LibCubical/FillTypingRow.v`'s `Make` at C3's row of filling and coercion, since 2026-11-13, whose proofs were `LibCubical/FillTyping.v`'s from 2026-11-02; C2's `FillTyping.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442, 444) |
| `CartesianCircle/RowFillTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowKanTyping.v` with C1a's shift of a dimension, C3's filling, coercion and premises of `com`, and the rules and lemmas for `LibCubical/FillTypingRow.v` |
| `CartesianCircle/Functionality.v` | written | C2's `Functionality.v`, with the circle's rules; Angiuli et al., MSCS 2021, §2.5, the functionality principles (p. 441), for every variable at once, and §2.6 (p. 441) |
| `CartesianCircle/FiberTyping.v` | written | C2's `FiberTyping.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (p. 448), which type `contr_extend_partial` and `glue_to_fiber` without a derivation; its proofs are LibCubical's since 2026-11-02, by the functor of `LibCubical/FiberTypingRow.v` at `RowFiberTyping.v` since 2026-11-13, which also proves the laws of syntax the file proved before |
| `CartesianCircle/RowFiberTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowFillTyping.v` with C3's `contr_extend` and `glue_to_fiber`, their definitions, computations of substitution and dimension shift, and the laws, rules and lemmas of C3's judgments, for `LibCubical/FiberTypingRow.v` |
| `CartesianCircle/WeakGlueTyping.v` | written | C2's `WeakGlueTyping.v`; Angiuli et al., MSCS 2021, §2.11 (p. 448); its proofs are LibCubical's, by the functor of `LibCubical/WeakGlueTypingRow.v` at `RowWeakGlueTyping.v` since 2026-11-13, which also proves the two laws of syntax the file proved before (`papp_shift_plam` in C4's form, with a premise C2's and C3's lacked) |
| `CartesianCircle/RowWeakGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowFiberTyping.v` with C3's `wglue`, its definition, computations of dimension substitution and shift, and the laws, rules and lemmas of C3's judgments, for `LibCubical/WeakGlueTypingRow.v` |
| `CartesianCircle/ComGlueTyping.v` | written | C2's `ComGlueTyping.v`; Angiuli et al., MSCS 2021, §2.7 (p. 443), §2.11 (pp. 448–449), which derive no typing of the equation's right side; its proofs are LibCubical's, by the functor of `LibCubical/ComGlueTypingRow.v` at `RowComGlueTyping.v` since 2026-11-13 (`LibCubical/ComGlueTyping.v`'s from 2026-11-02) since 2026-11-02, and `entails_all_shift` is C1a's, in `CartesianInterval/NormalEquiv.v` |
| `CartesianCircle/RowComGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowWeakGlueTyping.v` with C3's `icom_glue` and `com_glue`, their definitions, the computations of substitution of one dimension at Glue types and `unglue`, and the laws, rules and lemmas of C3's judgments, for `LibCubical/ComGlueTypingRow.v` |
| `CartesianCircle/RowComPiSigmaTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComGlueTyping.v` with C3's computations of substitution of one dimension at Π and Σ types and their terms, the definitions of `com_sigma` and `com_pi`, and the laws, rules and lemmas of C3's judgments, for `LibCubical/ComPiSigmaTypingRow.v`; `RowOpenSubst.v` extends it |
| `CartesianCircle/RowComPathTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPiSigmaTyping.v` with C3's `com_path` and its parts, their definitions and computations under substitution of dimensions, and the laws, rules and lemmas of C3's judgments, for `LibCubical/ComPathTypingRow.v`; `RowComPiSigmaSteps.v` extends it; `com_path`, its parts and the laws they need moved from `RowOpenKanPath.v` |
| `CartesianCircle/RowComPiSigmaSteps.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPathTyping.v` with C3's computations of substitution of terms through `com`, application, variables and `abort`, and the laws, rules and lemmas of its syntax and judgments, for `LibCubical/ComPiSigmaStepsRow.v`; `tm_subst1` and `E_app_beta` moved from `RowOpenTermsPiSigma.v`, `ren_ok_dshift` moved from `RowOpenKanPi.v`, `has_ty_ren` moved from `RowOpenGlueRules.v`, `ty_dsubst1_subst1` moved from `RowOpenKanSigma.v`, `RowOpenSubst.v` extends it |
| `CartesianCircle/GlueTyping.v` | written | `LibCubical/GlueTypingRow.v` at C3's row of the typing of Glue, since 2026-11-13, whose proofs were `LibCubical/GlueTyping.v`'s from 2026-11-02, but `glue_inv`; its `ty_subst1_shift` moved to `LibCubical/TermSubst.v`, taken by `SubstLaws.v`; C2's `GlueTyping.v`; Angiuli et al., MSCS 2021, §2.11, the rules of Glue types (p. 447) |
| `CartesianCircle/RowGlueTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C3's row of equal types of equivalences with its Glue types, and the rules and laws for `LibCubical/GlueTypingRow.v`; `TE_refl` and `E_app` moved to `RowTyping.v` on 2026-11-13 |
| `CartesianCircle/ComPathTyping.v` | written | C2's `ComPathTyping.v`; Angiuli et al., MSCS 2021, §2.10 (p. 447); its proofs are LibCubical's, by the functor of `LibCubical/ComPathTypingRow.v` at `RowComPathTyping.v` since 2026-11-13 (`LibCubical/ComPathTyping.v`'s from 2026-11-02) |
| `CartesianCircle/ComPiSigmaTyping.v` | written | C2's `ComPiSigmaTyping.v`; Angiuli et al., MSCS 2021, §2.7 (p. 442), §2.8 (p. 445), §2.9 (p. 446); its proofs are LibCubical's, by the functor of `LibCubical/ComPiSigmaTypingRow.v` at `RowComPiSigmaTyping.v` since 2026-11-13 (`LibCubical/ComPiSigmaTyping.v`'s from 2026-11-02) |
| `CartesianCircle/Restriction.v` | written | C2's `Restriction.v`; Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); its lemmas are LibCubical's, by the functor of `LibCubical/RestrictionRow.v` at `RowRestriction.v` since 2026-11-13 |
| `CartesianCircle/PathInversion.v` | written | C2's `PathInversion.v`; Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); since 2026-11-13 `LibCubical/PathInversionRow.v`'s `Make` at C3's row of path inversion |
| `CartesianCircle/CircleTyping.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4), Fig. 11 (p. 21), the model's equation on `fhcom`; the typing of `com`'s right sides as in C2's `ComPiSigmaTyping.v`; the proofs of the right sides are `LibCubical/CircleTyping.v`'s |
| `CartesianCircle/Presupposition.v` | written | C2's `Presupposition.v`, with the circle's rules through `CircleTyping.v`; Angiuli et al., MSCS 2021, §§2.1–2.11 and 2.13 (pp. 435–451) |
| `CartesianCircle/NormalForms.v` | written | C2's `NormalForms.v`, with the circle's forms after Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) |
| `CartesianCircle/Shapes.v` | written | C2's `Shapes.v`, with the circle's |
| `CartesianCircle/ConstSystems.v` | written | C2's `ConstSystems.v` |
| `CartesianCircle/OpenComputability.v` | written | C2's `OpenComputability.v`; Huber, arXiv 1607.04156v2, §3; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) |
| `CartesianCircle/OpenTypes.v` | written | C2's `OpenTypes.v`; Huber, arXiv 1607.04156v2, §3; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) |
| `CartesianCircle/OpenStability.v` | written | C2's `OpenStability.v`; Huber, arXiv 1607.04156v2, Lemma 3.6 (p. 10) |
| `CartesianCircle/OpenGlue.v` | written | C2's `OpenGlue.v`; Huber, arXiv 1607.04156v2, §3, Case Gl-C (p. 8), rule Gl-E (p. 7), differing from them as C2's file does; the proofs of its lemmas but `whd_cases` are `LibCubical/OpenGlue.v`'s since 2026-11-04 |
| `CartesianCircle/OpenConversion.v` | written | C2's `OpenConversion.v`; Huber, arXiv 1607.04156v2, Lemma 3.8 (1) (p. 10), Lemma 3.11 (p. 13), under judgmental equality of types |
| `CartesianCircle/Reflection.v` | written | C2's `Reflection.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) |
| `CartesianCircle/ReflectionTypes.v` | written | C2's `ReflectionTypes.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) |
| `CartesianCircle/OpenSubst.v` | written | C2's `OpenSubst.v`; Huber, arXiv 1607.04156v2, §4, Definition 4.1 (p. 16), over single substitutions where it takes pairs; the proofs of its lemmas on `osub` and at an instance and a typed substitution are `LibCubical/OpenSubst.v`'s since 2026-11-02, and since 2026-11-13 `osub` and its lemmas are `LibCubical/OpenSubstRow.v`'s `Make` at C3's row of computable substitutions |
| `CartesianCircle/RowOpenSubst.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPiSigmaSteps.v` (since 2026-11-13; of `RowComPathTyping.v`, `RowComPiSigmaTyping.v`, `RowComGlueTyping.v`, `RowWeakGlueTyping.v`, `RowFiberTyping.v`, and of `RowFillTyping.v` before) with C3's computability of open types and terms, its renamings, and the computations, laws, rules and lemmas, for `LibCubical/OpenSubstRow.v`; `RowOpenIntro.v` extends it; `ren_ok` and `ren_ok_shift` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianCircle/NormalSystems.v` | written | C2's `NormalSystems.v`; Sterling and Angiuli, arXiv 2101.11479v2, Appendix C, Fig. 12 (p. 22); Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23) |
| `CartesianCircle/ComPiSigmaSteps.v` | written | C2's `ComPiSigmaSteps.v`; Angiuli et al., MSCS 2021, §2.8 (p. 445), §2.9 (p. 446); its proofs are LibCubical's, by the functor of `LibCubical/ComPiSigmaStepsRow.v` at `RowComPiSigmaSteps.v` since 2026-11-13 |
| `CartesianCircle/OpenKan.v` | written | C2's `OpenKan.v`; Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), its first conclusion only, from any `r` to any `r'`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21), Appendix C, Fig. 12 (p. 22) |
| `CartesianCircle/OpenKanPath.v` | written | C2's `OpenKanPath.v`; Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), its first conclusion only, from any `r` to any `r'`; the proofs of its lemmas but `dctx_ins1` are `LibCubical/OpenKanPath.v`'s since 2026-11-02, and since 2026-11-13 the lemmas, `dctx_ins1` with them, are `LibCubical/OpenKanPathRow.v`'s `Make` at C3's row of the Kan operation at path types |
| `CartesianCircle/RowOpenKanPath.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenGlueRules.v` (since 2026-11-13; of `RowOpenIntro.v` before) with C3's `com_path` and its parts, sizes of types, `ocomp_on` and `kan_comp`, C1a's laws of `KanPathSubst.v`, and the lemmas of C3's judgments and computability, for `LibCubical/OpenKanPathRow.v`; `com_path`, its parts and the laws they need moved to `RowComPathTyping.v` on 2026-11-13 |
| `CartesianCircle/OpenKanSigma.v` | written | C2's `OpenKanSigma.v`; Angiuli et al., MSCS 2021, §2.8 (p. 445); Huber, arXiv 1607.04156v2, Theorem 4.19 (1), filling, (14) (pp. 23–24), and case Si-C (pp. 25–26), its first conclusion only, from any `r` to any `r'`; filling here a composition to a fresh dimension, not along a connection; the proofs of its lemmas are `LibCubical/OpenKanSigma.v`'s since 2026-11-02, and since 2026-11-13 its lemmas are `LibCubical/OpenKanSigmaRow.v`'s `Make` at C3's row of the Kan operation at Σ types |
| `CartesianCircle/RowOpenKanSigma.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenKanPath.v` with C3's `com_sigma`, its computations of size and substitution at Σ types, and the lemmas of C3's judgments and computability, for `LibCubical/OpenKanSigmaRow.v`; `fill_tube` moved to `RowComGlueTyping.v`, in its general form, on 2026-11-13; `com_sigma` moved to `RowComPiSigmaTyping.v` on 2026-11-13; `ty_dsubst1_subst1` moved to `RowComPiSigmaSteps.v` on 2026-11-13 |
| `CartesianCircle/OpenKanPi.v` | written | C2's `OpenKanPi.v`; Angiuli et al., MSCS 2021, §2.9 (p. 446); Huber, arXiv 1607.04156v2, Theorem 4.19 (1), case Pi-C (p. 25), its first conclusion only, from any `r` to any `r'`; the proofs of its lemmas are `LibCubical/OpenKanPi.v`'s since 2026-11-02, and since 2026-11-13 its lemmas are `LibCubical/OpenKanPiRow.v`'s `Make` at C3's row of the Kan operation at Π types |
| `CartesianCircle/RowOpenKanPi.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenKanSigma.v` with C3's `com_pi`, its computations of size, substitution and renaming at Π types and application, and the laws, rules and lemmas of C3's judgments and computability, for `LibCubical/OpenKanPiRow.v`; `RowOpenFiber.v` extends it; `com_pi`, and `kan_ok_coe` in its general form, moved to `RowComPiSigmaTyping.v` on 2026-11-13; `ren_ok_dshift` moved to `RowComPiSigmaSteps.v` on 2026-11-13 |
| `CartesianCircle/RowOpenFiber.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenKanPi.v` with the laws, rules and lemmas of C3's judgments and computability, for `LibCubical/OpenFiberRow.v` (`glue_to_fiber`, `contr_extend`, their definitions and the computation of substitution of one term moved to `RowFiberTyping.v` on 2026-11-13); `RowOpenWeakGlue.v` extends it |
| `CartesianCircle/RowOpenWeakGlue.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenFiber.v` with the computation of size at Glue types (`wglue`, its definition and `csubst1_def` moved to `RowWeakGlueTyping.v` on 2026-11-13, and `icom_glue`, its definition, the substitution of one dimension at Glue types, `has_ty_contr_extend` and `has_ty_equiv_contr` to `RowComGlueTyping.v` the same day), and the laws, rules and lemmas of C3's judgments and computability, for `LibCubical/OpenWeakGlueRow.v`; `RowOpenTermsPiSigma.v` extends it |
| `CartesianCircle/RowOpenTermsPiSigma.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenWeakGlue.v` (since 2026-11-13; of `RowOpenFiber.v`, and of `RowOpenKanPi.v` before) with C3's `lam` and substitution of one term, the computations of substitution at `lam`, and the laws, rules and lemmas, for `LibCubical/OpenTermsPiSigmaRow.v`; `lam` moved to `RowComPiSigmaTyping.v` on 2026-11-13; `tm_subst1` and `E_app_beta` moved to `RowComPiSigmaSteps.v` on 2026-11-13 |
| `CartesianCircle/OpenInstances.v` | written | C2's `OpenInstances.v`; Huber, arXiv 1607.04156v2, Remark 4.2 (5) (p. 17); the proofs of its lemmas but `ocompty_bool_wf` are `LibCubical/OpenInstances.v`'s since 2026-11-02, and since 2026-11-13 `ofund_ty` and those lemmas are `LibCubical/OpenInstancesRow.v`'s `Make` at C3's row of instances and computable substitutions under binders |
| `CartesianCircle/RowOpenInstances.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenSubst.v` with C3's computable substitutions and families, the well-formedness of their targets (`osub_wf`, since 2026-11-13, in place of `RowOpenTermsGlue.v`'s definition), its computations through `var` and Π types, and the laws, rules and lemmas, for `LibCubical/OpenInstancesRow.v`; `RowOpenTypeEq.v` extends it; `wf_pi_inv`, `wf_ctx_dshift_cofs`, `wf_ctx_cof_weaken` and `wf_ty_ren` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianCircle/OpenIntro.v` | written | C2's `OpenIntro.v`; Huber, arXiv 1607.04156v2, §3, Case Si-C (p. 7), Case Pa-C (p. 8); the proofs of its theorems were `LibCubical/OpenIntro.v`'s from 2026-11-02; since 2026-11-13 `LibCubical/OpenIntroRow.v`'s `Make` at C3's row of the computability of introductions |
| `CartesianCircle/RowOpenIntro.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenTerms.v` with C3's computability of open terms and the laws, rules and lemmas for `LibCubical/OpenIntroRow.v` |
| `CartesianCircle/RowOpenGlueRules.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenIntro.v` with C3's renamings and reflection, and the computations, rules and lemmas for `LibCubical/OpenGlueRulesRow.v`; `RowOpenKanPath.v` extends it since 2026-11-13; `E_unglue` moved to `RowComGlueTyping.v` on 2026-11-13; `tm_eq_ren` moved to `RowComPiSigmaTyping.v` on 2026-11-13; `has_ty_ren` moved to `RowComPiSigmaSteps.v` on 2026-11-13 |
| `CartesianCircle/OpenGlueRules.v` | written | C2's `OpenGlueRules.v`; Huber, arXiv 1607.04156v2, Lemma 4.16 (3) and (5) (pp. 21–22), computability only, as C2's; the proofs of its theorems were `LibCubical/OpenGlueRules.v`'s from 2026-11-02; since 2026-11-13 `LibCubical/OpenGlueRulesRow.v`'s `Make` at C3's row of the computability of `glue` and `unglue` |
| `CartesianCircle/OpenFiber.v` | written | C2's `OpenFiber.v`; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (p. 448); Huber, arXiv 1607.04156v2, §3 (pp. 7–8); the proofs of its lemmas are `LibCubical/OpenFiber.v`'s and `LibCubical/OpenContr.v`'s since 2026-11-02, and by route (b) of the reuse plan `LibCubical/OpenFiberRow.v`'s functor at `RowOpenFiber.v` since 2026-11-13 |
| `CartesianCircle/OpenWeakGlue.v` | written | C2's `OpenWeakGlue.v`; Angiuli et al., MSCS 2021, §2.11 (pp. 448–449); Huber, arXiv 1607.04156v2, §3 (pp. 6–8); the proofs of its lemmas are LibCubical's since 2026-11-02, by the functor of `LibCubical/OpenWeakGlueRow.v` at `RowOpenWeakGlue.v` since 2026-11-13 |
| `CartesianCircle/OpenKanGlue.v` | written | C2's `OpenKanGlue.v`; Angiuli et al., MSCS 2021, §2.7 (p. 443), §2.11 (p. 449); Huber, arXiv 1607.04156v2, §3 (pp. 6–8); the proofs of its theorems but `ocomp_com` are `LibCubical/OpenKanGlue.v`'s since 2026-11-04 |
| `CartesianCircle/OpenS1ind.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21), for `[S1]`, and Fig. 11 (p. 21), for `ind_S1` defined by induction on it; C2's `OpenIf.v` |
| `CartesianCircle/OpenIf.v` | written | C2's `OpenIf.v`; Huber, arXiv 1607.04156v2, Lemma 4.10 (p. 19) |
| `CartesianCircle/OpenTypeEq.v` | written | C2's `OpenTypeEq.v`; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), unary where it relates the images under two substitutions forced equal (Definition 4.1, p. 16); the proofs of its lemmas are `LibCubical/OpenTypeEq.v`'s since 2026-11-02, and since 2026-11-13 `LibCubical/OpenTypeEqRow.v`'s `Make` at C3's row of the formation and equality of Π and Σ types |
| `CartesianCircle/RowOpenTypeEq.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenInstances.v` with C3's statement of the fundamental lemma for types, its computations through Σ types, and the laws, rules and lemmas, for `LibCubical/OpenTypeEqRow.v`; `RowOpenTypeEqGlue.v` extends it |
| `CartesianCircle/RowOpenTypeEqGlue.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenTypeEq.v` with C3's computations through path types, C1a's laws of instances, and the laws, rules and lemmas, for `LibCubical/OpenTypeEqGlueRow.v`, with fields moved from `RowOpenIntro.v`, `RowOpenGlueRules.v` and `RowOpenTermsGlue.v`; `RowOpenTerms.v` extends it; `TE_trans` and `wf_ty_cof_cons` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianCircle/RowOpenTerms.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenTypeEqGlue.v` with C3's booleans and `if`, the computations of substitution through them and systems, and the laws, rules and lemmas, for `LibCubical/OpenTermsRow.v`, with fields moved from `RowOpenIntro.v`, `RowOpenKanPath.v`, `RowOpenKanPi.v` and `RowOpenTermsGlue.v`; `RowOpenIntro.v` extends it; `ty_dsubst_subst1` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianCircle/OpenTypeEqGlue.v` | written | C2's `OpenTypeEqGlue.v`; Huber, arXiv 1607.04156v2, Theorem 4.3, Remark 4.2 (5) (p. 17), unary where it relates the images under two substitutions forced equal (Definition 4.1, p. 16); the proofs of its lemmas are `LibCubical/OpenTypeEqPath.v`'s and `LibCubical/OpenTypeEqGlue.v`'s since 2026-11-02, and since 2026-11-13 `LibCubical/OpenTypeEqGlueRow.v`'s `Make` at C3's row of the formation and equality of path and Glue types, which defines `ofund_tm` |
| `CartesianCircle/OpenTerms.v` | written | C2's `OpenTerms.v`; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), unary where it relates the images under two substitutions forced equal (Definition 4.1, p. 16); the proofs of its lemmas are `LibCubical/OpenTerms.v`'s and `LibCubical/OpenTermsBool.v`'s since 2026-11-02, and since 2026-11-13 `LibCubical/OpenTermsRow.v`'s `Make` at C3's row of the term clause |
| `CartesianCircle/OpenTermsPiSigma.v` | written | C2's `OpenTermsPiSigma.v`; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), unary where it relates the images under two substitutions forced equal (Definition 4.1, p. 16); the proofs of its lemmas are `LibCubical/OpenTermsPiSigma.v`'s and `LibCubical/OpenTermsPathCom.v`'s since 2026-11-02, and since 2026-11-13 `LibCubical/OpenTermsPiSigmaRow.v`'s `Make` at C3's row of the term clause for these rules |
| `CartesianCircle/OpenTermsGlue.v` | written | C2's `OpenTermsGlue.v`; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), unary where it relates the images under two substitutions forced equal (Definition 4.1, p. 16); the proofs of its lemmas are `LibCubical/OpenTermsGlue.v`'s since 2026-11-02, and since 2026-11-13 the lemmas are `LibCubical/OpenTermsGlueRow.v`'s `Make` at C3's row of the term clause for Glue types |
| `CartesianCircle/RowOpenTermsGlue.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenTermsPiSigma.v` (since 2026-11-13; of `RowOpenGlueRules.v` before) with the computation of substitution at an equivalence's function, and the lemmas of C3's substitutions and computability, for `LibCubical/OpenTermsGlueRow.v` |
| `CartesianCircle/OpenTermsCircle.v` | written | C2's `OpenTerms.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4), Fig. 10 (p. 21) |
| `CartesianCircle/OpenFundamental.v` | written | C2's `OpenFundamental.v`; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), unary where it relates the images under two substitutions forced equal (Definition 4.1, p. 16), proof (p. 28) |
| `CartesianCircle/Normalization.v` | written | C2's `Normalization.v`; Sterling and Angiuli, arXiv 2101.11479v2, §V, Theorems 41 and 42 (p. 12), the existence of an equal normal form only |
| `CartesianCircle/NormalTrees.v` | written | C2's `NormalTrees.v`; Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); its trees and theorems are LibCubical's, by the functor of `LibCubical/NormalTreesRow.v` at `RowNormalTrees.v` since 2026-11-13 |
| `CartesianCircle/Domain.v` | written | C2's `Domain.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) |
| `CartesianCircle/Evaluation.v` | written | C2's `Evaluation.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) for the reification of `fhcom`, Fig. 11 (p. 21) for `ind_S1` |
| `CartesianCircle/FuelOrder.v` | written | C2's `FuelOrder.v`; Abel, habilitation thesis, §3.2 (p. 21) |
| `CartesianCircle/Fuel.v` | written | C2's `Fuel.v`; Abel, habilitation thesis, §3.2 (p. 21) |
| `CartesianCircle/ReadingLaws.v` | written | C2's `ReadingLaws.v` |
| `CartesianCircle/ReadingReq.v` | written | C2's `ReadingReq.v`, with the stuck composition in the circle |
| `CartesianCircle/RenLaws.v` | written | C2's `RenLaws.v`; Abel, habilitation thesis, §3.2 (p. 21), which renames nothing |
| `CartesianCircle/EvalRen.v` | written | C2's `EvalRen.v`; Abel, habilitation thesis, §3.2 (p. 21), which renames nothing |
| `CartesianCircle/StageLaws.v` | written | C2's `StageLaws.v` |
| `CartesianCircle/EvalStageExt.v` | written | C2's `EvalStageExt.v` |
| `CartesianCircle/EvalStage.v` | written | C2's `EvalStage.v` |
| `CartesianCircle/Similarity.v` | written | C2's `Similarity.v`; Abel, habilitation thesis, §3.5 (pp. 25–26, footnote 8) |
| `CartesianCircle/EvalSimilar.v` | written | C2's `EvalSimilar.v` |
| `CartesianCircle/Computations.v` | written | C2's `Computations.v`; Abel, habilitation thesis, §3.2 (p. 21) |
| `CartesianCircle/NbePer.v` | written | C2's `NbePer.v`; Abel, habilitation thesis, §4.4 (p. 46); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9) |
| `CartesianCircle/NbePerS1.v` | written | split from C3's `NbePer.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) |
| `CartesianCircle/NbeS1Laws.v` | written | C3's `NbePerS1.v`, its `cs1`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) |
| `CartesianCircle/NbeClaws.v` | written | C2's `NbeClaws.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianCircle/NbePerGlue.v` | written | C2's `NbePerGlue.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 7 (p. 9) |
| `CartesianCircle/NbePerLawsGlue.v` | written | C2's `NbePerLawsGlue.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianCircle/NbePerLaws.v` | written | C2's `NbePerLaws.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianCircle/NbeRegular.v` | written | C2's `NbeRegular.v` |
| `CartesianCircle/NbeBoolLaws.v` | written | C2's `NbeBoolLaws.v` |
| `CartesianCircle/NbeSimClo.v` | written | C2's `NbeSimClo.v` |
| `CartesianCircle/NbeSimNe.v` | written | C2's `NbeSimNe.v` |
| `CartesianCircle/NbeSimS1.v` | written | C3's `NbePerS1.v`, its `cs1`, and `Similarity.v` |
| `CartesianCircle/NbeSimGlue.v` | written | C2's `NbeSimGlue.v` |
| `CartesianCircle/NbeSim.v` | written | C2's `NbeSim.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianCircle/NbePerExt.v` | written | C2's `NbePerExt.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianCircle/NbeS1Order.v` | written | C3's `NbePerS1.v`, its `cs1`, and `Computations.v`, its cofinal order |
| `CartesianCircle/NbeCofinalGlue.v` | written | C2's `NbeCofinalGlue.v` |
| `CartesianCircle/NbeCofinal.v` | written | C2's `NbeCofinal.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianCircle/NbePerShiftGlue.v` | written | C2's `NbePerShiftGlue.v` |
| `CartesianCircle/NbePerShift.v` | written | C2's `NbePerShift.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianCircle/NbePerRen.v` | written | C2's `NbePerRen.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianCircle/NbeCtx.v` | written | C2's `NbeCtx.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianCircle/NbeGlue.v` | written | C2's `NbeGlue.v`; Abel, habilitation thesis, §4.5 (p. 47) |
| `CartesianCircle/NbeGlueBool.v` | written | C2's `NbeGlueBool.v` |
| `CartesianCircle/NbeNePair.v` | written | C2's `NbeNePair.v` |
| `CartesianCircle/NbeGlueSigma.v` | written | C2's `NbeGlueSigma.v` |
| `CartesianCircle/NbeS1Agree.v` | written | C3's `NbePerS1.v`, its `cs1`; moved from `NbeGlueS1.v` |
| `CartesianCircle/NbeGlueS1.v` | written | C3's `NbePerS1.v`, its `cs1`, and `NbeS1Agree.v`; C2's `NbeGlueBool.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) |
| `CartesianCircle/NbeNeApp.v` | written | C2's `NbeNeApp.v` |
| `CartesianCircle/NbeGluePi.v` | written | C2's `NbeGluePi.v` |
| `CartesianCircle/NbeNePath.v` | written | C2's `NbeNePath.v` |
| `CartesianCircle/NbeGluePath.v` | written | C2's `NbeGluePath.v` |
| `CartesianCircle/NbeGlueGlue.v` | written | C2's `NbeGlueGlue.v` |
| `CartesianCircle/NbeNeUnglue.v` | written | C2's `NbeNeUnglue.v` |
| `CartesianCircle/NbeGlueGlueRefl.v` | written | C2's `NbeGlueGlueRefl.v` |
| `CartesianCircle/NbeReify.v` | written | C2's `NbeReify.v`, with the circle's case from C3's `NbeGlueS1.v` |
| `CartesianCircle/NbeReifyTyCases.v` | written | C2's `NbeReifyTyCases.v`; split from `NbeReify.v` |
| `CartesianCircle/NbeReifyTy.v` | written | C2's `NbeReifyTy.v`, with the circle's case; split from `NbeReify.v` |
| `CartesianCircle/IfReadings.v` | written | C2's `IfReadings.v` |
| `CartesianCircle/NbeNeIf.v` | written | C2's `NbeNeIf.v` |
| `CartesianCircle/NbeSubst.v` | written | C2's `NbeSubst.v` |
| `CartesianCircle/NbeSemJudg.v` | written | C2's `NbeSemJudg.v` |
| `CartesianCircle/NbeSemForm.v` | written | C2's `NbeSemForm.v` |
| `CartesianCircle/NbeSemVar.v` | written | C2's `NbeSemVar.v` |
| `CartesianCircle/NbeSemS1.v` | written | C3's `Typing.v` and `NbeSemForm.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4) |
| `CartesianCircle/NbeBeta.v` | written | C2's `NbeBeta.v` |
| `CartesianCircle/NbeSemMotive.v` | written | C2's `NbeSemMotive.v` |
| `CartesianCircle/NbeSemPi.v` | written | C2's `NbeSemPi.v` |
| `CartesianCircle/NbeSemSigma.v` | written | C2's `NbeSemSigma.v` |
| `CartesianCircle/NbeSemPath.v` | written | C2's `NbeSemPath.v` |
| `CartesianCircle/NbePlam.v` | written | C2's `NbePlam.v` |
| `CartesianCircle/NbeSemPathLam.v` | written | C2's `NbeSemPathLam.v` |
| `CartesianCircle/NbeSemIfStage.v` | written | C2's `NbeSemIfStage.v` |
| `CartesianCircle/NbeSemIf.v` | written | C2's `NbeSemIf.v` |
| `CartesianCircle/NbeSplit.v` | written | C2's `NbeSplit.v` |
| `CartesianCircle/NbeSemSplit.v` | written | C2's `NbeSemSplit.v` |
| `CartesianCircle/NbeUnglueCross.v` | written | C2's `NbeUnglueCross.v` |
| `CartesianCircle/NbeSemGlueTy.v` | written | C2's `NbeSemGlueTy.v` |
| `CartesianCircle/NbeGlueEval.v` | written | C2's `NbeGlueEval.v` |
| `CartesianCircle/NbeSemUnglue.v` | written | C2's `NbeSemUnglue.v` |
| `CartesianCircle/NbeSemGlue.v` | written | C2's `NbeSemGlue.v` |
| `CartesianCircle/NbeComStage.v` | written | C2's `NbeComStage.v` |
| `CartesianCircle/NbeComRead.v` | written | C2's `NbeComRead.v` |
| `CartesianCircle/NbeComBool.v` | written | C2's `NbeComBool.v` |
| `CartesianCircle/NbeSemComPrem.v` | written | C2's `NbeSemComPrem.v` |
| `CartesianCircle/NbeSemComBool.v` | written | C2's `NbeSemComBool.v` |
| `CartesianCircle/NbeKan.v` | written | C2's `NbeKan.v` |
| `CartesianCircle/NbeKanBool.v` | written | C2's `NbeKanBool.v` |
| `CartesianCircle/NbeKanFill.v` | written | C2's `NbeKanFill.v` |
| `CartesianCircle/NbeKanSigmaLaws.v` | written | C2's `NbeKanSigmaLaws.v` |
| `CartesianCircle/NbeKanSigma.v` | written | C2's `NbeKanSigma.v` |
| `CartesianCircle/NbeKanPiLaws.v` | written | C2's `NbeKanPiLaws.v` |
| `CartesianCircle/NbeKanPiBody.v` | written | C2's `NbeKanPiBody.v` |
| `CartesianCircle/NbeKanPi.v` | written | C2's `NbeKanPi.v` |
| `CartesianCircle/NbeKanPathLaws.v` | written | C2's `NbeKanPathLaws.v` |
| `CartesianCircle/NbeKanPath.v` | written | C2's `NbeKanPath.v` |
| `CartesianCircle/NbeKanLine.v` | written | C2's `NbeKanLine.v` |
| `CartesianCircle/NbeKanLinePi.v` | written | C2's `NbeKanLinePi.v` |
| `CartesianCircle/NbeKanS1Read.v` | written | C3's `NbePerS1.v`, its `cs1`, and `NbeS1Order.v`, its cofinal order at every stage; C3's `NbeComRead.v` |
| `CartesianCircle/NbeKanS1Coh.v` | written | C3's `NbeKanS1Read.v`, its readings of one composition, and `NbeGlueS1.v`, its gluing; moved from `NbeKanS1Read.v` |
| `CartesianCircle/NbeKanS1.v` | written | C3's `NbePerS1.v`, its `cs1`, and `NbeKanS1Coh.v`; C3's `NbeKanBool.v`, its induction on the right side |
| `CartesianCircle/NbeKanGlueOn.v` | written | C2's `NbeKanGlueOn.v` |
| `CartesianCircle/NbeKanFiber.v` | written | C2's `NbeKanFiber.v` |
| `CartesianCircle/NbeKanWglue.v` | written | C2's `NbeKanWglue.v` |
| `CartesianCircle/NbeKanContr.v` | written | C2's `NbeKanContr.v` |
| `CartesianCircle/NbeLineStage.v` | written | C2's `NbeLineStage.v` |
| `CartesianCircle/NbeKanWtube.v` | written | C2's `NbeKanWtube.v` |
| `CartesianCircle/NbeKanWhcom.v` | written | C2's `NbeKanWhcom.v` |
| `CartesianCircle/NbeKanWeak.v` | written | C2's `NbeKanWeak.v` |
| `CartesianCircle/NbeKanGlueUng.v` | written | C2's `NbeKanGlueUng.v` |
| `CartesianCircle/NbeKanIcomPrem.v` | written | C2's `NbeKanIcomPrem.v` |
| `CartesianCircle/NbeLineInstance.v` | written | C2's `NbeLineInstance.v` |
| `CartesianCircle/NbeKanIcomB.v` | written | C2's `NbeKanIcomB.v` |
| `CartesianCircle/NbeKanIcomTube.v` | written | C2's `NbeKanIcomTube.v` |
| `CartesianCircle/NbeKanIcomFib.v` | written | C2's `NbeKanIcomFib.v` |
| `CartesianCircle/NbeKanIcomW.v` | written | C2's `NbeKanIcomW.v` |
| `CartesianCircle/NbeKanIcomX.v` | written | C2's `NbeKanIcomX.v` |
| `CartesianCircle/NbeKanIcom.v` | written | C2's `NbeKanIcom.v` |
| `CartesianCircle/NbeKanIcomAlign.v` | written | C2's `NbeKanIcomAlign.v` |
| `CartesianCircle/NbeKanAlignTube.v` | written | C2's `NbeKanAlignTube.v` |
| `CartesianCircle/NbeKanAlign.v` | written | C2's `NbeKanAlign.v` |
| `CartesianCircle/NbeKanExt.v` | written | C2's `NbeKanExt.v` |
| `CartesianCircle/NbeKanGlue.v` | written | C2's `NbeKanGlue.v`, with C2's `ModelComPath.v`'s `csubst_cshift` |
| `CartesianCircle/NbeFiberEq.v` | written | C2's `NbeFiberEq.v` |
| `CartesianCircle/NbeReach.v` | written | C2's `NbeReach.v` |
| `CartesianCircle/NbeContrEq.v` | written | C2's `NbeContrEq.v` |
| `CartesianCircle/NbeEquivContr.v` | written | C2's `NbeEquivContr.v` |
| `CartesianCircle/NbeKanIcomContr.v` | written | C2's `NbeKanIcomContr.v` |
| `CartesianCircle/NbeKanIcomKan.v` | written | C2's `NbeKanIcomKan.v` |
| `CartesianCircle/NbeKanValid.v` | written | C2's `NbeKanValid.v`, with the circle's case |
| `CartesianCircle/NbeKanValidDsubst.v` | written | C2's `NbeKanValidDsubst.v`, with the circle's case |
| `CartesianCircle/NbeValidSubst.v` | written | C2's `NbeValidSubst.v`, with the circle's case |
| `CartesianCircle/NbeKanLineGlue.v` | written | C2's `NbeKanLineGlue.v`, with the circle's case |
| `CartesianCircle/NbeKanLineGlueOff.v` | written | C2's `NbeKanLineGlueOff.v` |
| `CartesianCircle/NbeKanLineConst.v` | written | C2's `NbeKanLineConst.v` |
| `CartesianCircle/NbeKanLineGlueAll.v` | written | C2's `NbeKanLineGlueAll.v` |
| `CartesianCircle/NbeKanLineAll.v` | written | C2's `NbeKanLineAll.v`, with the circle's case |
| `CartesianCircle/NbeSemEquiv.v` | written | C2's `NbeSemEquiv.v` |
| `CartesianCircle/NbeKanLineEq.v` | written | C2's `NbeKanLineEq.v` |
| `CartesianCircle/NbeSemCom.v` | written | C2's `NbeSemCom.v` |
| `CartesianCircle/NbeSemComTypes.v` | written | C2's `NbeSemComTypes.v` |
| `CartesianCircle/NbeKanLineCong.v` | written | C2's `NbeKanLineCong.v`, with the circle's case |
| `CartesianCircle/NbeSemComGlue.v` | written | C2's `NbeSemComGlue.v` |
| `CartesianCircle/NbeValidForm.v` | written | C2's `NbeValidForm.v`, with the circle's case |
| `CartesianCircle/NbeValidDeep.v` | written | C2's `NbeValidDeep.v`, with the circle's case |
| `CartesianCircle/NbeFundMotive.v` | written | C2's `NbeFundMotive.v`, with the clause `cs1ind_coh` added (2026-10-31) |
| `CartesianCircle/NbeFundTyEq.v` | written | C2's `NbeFundTyEq.v` |
| `CartesianCircle/NbeFundS1.v` | written | C2's `NbeFundGlue.v`'s form; C3's `NbeSemS1.v`, `NbeSemS1ind.v`, `NbeSemS1indCong.v` and `NbeSemS1indComRule.v`; the rules after Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2, p. 4, and Fig. 11, p. 21 |
| `CartesianCircle/NbeFundGlue.v` | written | C2's `NbeFundGlue.v`, with `cv_typing`'s clause `cs1ind_coh` (2026-10-31); Angiuli et al., MSCS 31 (2021), §2.11 (pp. 447–449) |
| `CartesianCircle/NbeFundamental.v` | written | C2's `NbeFundamental.v`, with the cases at the circle's rules from `NbeFundS1.v` (2026-10-31); Hu, Jang and Pientka, JFP 33 (2023), §6.4, Theorem 6.7, p. 29 |
| `CartesianCircle/NbeCompleteness.v` | written | C2's `NbeCompleteness.v`; Hu, Jang and Pientka, JFP 33 (2023), §6.4, Theorem 6.8, p. 29 |
| `CartesianCircle/RowPathInversion.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowKanTyping.v` with C3's satisfaction of cofibrations, equality of path data, `path_eq_inv`, restriction lemmas and substitution of one dimension in the judgments, for `LibCubical/PathInversionRow.v` (`wf_ty_dsubst1` moved to `RowKanTyping.v` on 2026-11-13) |
| `CartesianCircle/RowConsistency.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowTyping.v` with C3's booleans, normalization function, completeness theorem and its computations, for `LibCubical/ConsistencyRow.v` |
| `CartesianCircle/Consistency.v` | written | C2's `Consistency.v`; since 2026-11-13 `LibCubical/ConsistencyRow.v`'s `Make` at C3's row of consistency |
| `CartesianCircle/FaceDecision.v` | written | C2's `FaceDecision.v`; Sterling and Angiuli, LICS 2021, arXiv 2101.11479v2, Remark 48, p. 12; Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); its deciders and theorems are LibCubical's, by the functor of `LibCubical/FaceDecisionRow.v` at `RowFaceDecision.v` since 2026-11-13 |
| `CartesianCircle/Whd.v` | written | C2's `Whd.v`, with the circle's head |
| `CartesianCircle/Inversion.v` | written | C2's `Inversion.v`, with the rules of `base`, `loop` and `s1ind` |
| `CartesianCircle/TypeDecision.v` | written | C2's `TypeDecision.v`, with the circle's head; Huber, arXiv 1607.04156v2, §3, rule Gl-E (p. 7), by `Injectivity.v`'s inversion, differing from it in judging, not forcing, and in Glue types whose cofibrations entail each other, with partial types equal on the cofibration for the Glue types forced equal there |
| `CartesianCircle/NfOf.v` | written | C2's `NfOf.v`, with the circle's normal forms of C3's `NormalForms.v`; Sterling and Angiuli, arXiv 2101.11479v2, Figs. 10 and 11, p. 21, for the stuck composition in the circle |
| `CartesianCircle/NfOfInv.v` | written | C2's `NfOfInv.v`, with the circle's normal forms |
| `CartesianCircle/NfOfCtx.v` | written | C2's `NfOfCtx.v`, with the circle's normal forms |
| `CartesianCircle/SysLaws.v` | written | C2's `Representatives.v`, its section on the unifiers of systems, and `Uniqueness.v`'s lemmas on contexts, lists of equations and families |
| `CartesianCircle/SysFaces.v` | written | C2's `SysFaces.v`; its proofs are LibCubical's, by the functor of `LibCubical/SysFacesRow.v` at `RowSysFaces.v` since 2026-11-13 |
| `CartesianCircle/RowSysFaces.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenTermsGlue.v` with C1a's faces, their disjunction and unifiers, the definition of `sys_ok` and the laws of these definitions, and the rules and lemmas of its judgments, for `LibCubical/SysFacesRow.v` |
| `CartesianCircle/NfOfUnique.v` | written | C2's `NfOfUnique.v`, with the circle's cases |
| `CartesianCircle/GluingS1.v` | written | C2's clause at `bool` in its `Gluing.v`, as an inductive relation at the circle: normal forms other than compositions by `NfOf.v`, and a stuck composition by a composition the term equals, its tube and base glued; Sterling and Angiuli, arXiv 2101.11479v2, Figs. 10 and 11, p. 21, for the stuck composition |
| `CartesianCircle/Gluing.v` | written | C2's `Gluing.v`, its clause at `bool` as revised in C2's (d6b5), with the clause at the circle of `GluingS1.v`; Hu, Jang and Pientka, JFP 33 (2023), §7.2 (from p. 30), through C2's and C1c's, differing from it as C2's does |
| `CartesianCircle/GluingConv.v` | written | C2's `GluingConv.v`, with the case at the circle; Hu, Jang and Pientka, JFP 33 (2023), §7.2 (from p. 30), through C2's and C1c's, a theorem here as the relation takes a type by its head |
| `CartesianCircle/NfOfRen.v` | written | C2's `NfOfRen.v`, with the circle's cases |
| `CartesianCircle/GluingRenaming.v` | written | C2's `GluingRenaming.v`, without its representatives, with the case at the circle by induction on `gs1`; Hu, Jang and Pientka, JFP 33 (2023), §7.3.1 (Lemma 7.1, p. 33), over renamings, not restricted weakenings, through C2's and C1c's |
| `CartesianCircle/GluingTypes.v` | written | C2's `GluingTypes.v`, with the circle glued to the circle and a Glue type's whole equivalence glued, not only its function; Hu, Jang and Pientka, JFP 33 (2023), §7.2 (from p. 30), through C2's and C1c's, a glued type carrying a closure where the paper's carries a semantic type |
| `CartesianCircle/GluingTypeParts.v` | written | C2's `GluingTypeParts.v`, but for its terms and the function read off the whole equivalence's gluing; Hu, Jang and Pientka, JFP 33 (2023), §7.2 (from p. 30), through C2's and C1c's |
| `CartesianCircle/GluingReflectionLaws.v` | written | C2's `GluingReflectionLaws.v`, with the case at the circle and the base of an `unglue` moved from C2's `GluingReflection.v`, stated also at the stages of a property closed under further stages |
| `CartesianCircle/GluingReifyS1.v` | written | C2's `GluingComBool.v`'s `rsys_nfsys`, and the clause at `bool` of C2's `GluingReflection.v`, read at the circle by induction on the fuel; Sterling and Angiuli, arXiv 2101.11479v2, Figs. 10 and 11, p. 21, for the stuck composition |
| `CartesianCircle/GluingReflection.v` | written | C2's `GluingReflection.v`, with the circle's cases; Hu, Jang and Pientka, JFP 33 (2023), §7.3.2 (Theorem 7.2, p. 34), through C2's and C1c's |
| `CartesianCircle/S1indReadings.v` | written | C3's `IfReadings.v` and `Evaluation.v`, its `vs1ind` |
| `CartesianCircle/NbeNeS1ind.v` | written | C3's `NbeNeIf.v` and `Evaluation.v`, its `vs1ind` |
| `CartesianCircle/NbeSemS1indStage.v` | written | C3's `NbeSemIfStage.v`, its case at a constant |
| `CartesianCircle/NbeSemS1indNe.v` | written | C3's `NbeSemIfStage.v`, its case at a neutral |
| `CartesianCircle/NbeSemS1indLoop.v` | written | C3's `NbeSemS1indStage.v`, its case at `base`, `NbeSemS1indNe.v`, its motive under `loop`, and `NbeSemPathLam.v`, its endpoints |
| `CartesianCircle/NbeHcomS1ind.v` | written | C3's `NbeNeS1ind.v` and `Evaluation.v`, its `vs1ind` at `RHcom`, with `Induction.v`'s `tm_dsubst_s1ind_com` at a later stage |
| `CartesianCircle/NbeFillS1.v` | written | C3's `NbeKanFill.v` at the circle, by `NbeKanS1.v`'s `ckan_s1`, with `NbePerS1.v`'s clauses of `cs1` |
| `CartesianCircle/NbeFillS1End.v` | written | C3's `NbeKanS1.v`, its `s1_com_rel`, with the scrutinee's coherence of `NbePerS1.v` |
| `CartesianCircle/NbeS1indLine.v` | written | C3's `NbeFillS1.v` for the filler, `NbeKanLine.v`'s `csub_per_line_wk`, the motive's `csv` and `ckanv` (`NbeKanLineEq.v`); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indVar.v` | written | C3's `S1indReadings.v`'s `s1ind_comt` and `NbeS1indLine.v`'s rests; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indCtx.v` | written | C3's `NbeSemS1indStage.v`, `NbeSemS1indLoop.v` and `NbeSemS1indNe.v` premises at `NbeS1indVar.v`'s instances; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4) |
| `CartesianCircle/NbeS1indSub.v` | written | C3's `NbeS1indVar.v`'s `s1sub` and `s1var_rest_sub`, `NbeS1indCtx.v`'s context, `NbeFillS1.v`'s `s1parts`, `fill_s1_tube` and `fill_s1_tube_base`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeSemS1indNf.v` | written | C3's `NbeSemIf.v`, its congruence by `crefl`'s disjunct, with `NbeSemS1indStage.v`, `NbeSemS1indLoop.v`, `NbeSemS1indNe.v` and `NbeS1indCtx.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21) |
| `CartesianCircle/NbeS1indComTy.v` | written | C3's `NbeS1indLine.v`'s `s1line_rest_sub`, `NbeS1indVar.v`'s instances of `s1var`, `NbeFillS1.v`'s `fill_s1` and `fill_s1_tube`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indCom.v` | written | C3's `NbeS1indLine.v`'s `s1line_kan` and `s1line_teq`, `NbeS1indVar.v`'s instances of `s1var`, `NbeS1indComTy.v`'s types matched to the line's; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indComEnd.v` | written | C3's `NbeS1indCom.v`'s `s1v_com` and `s1v_com_at`, `NbeFillS1End.v`'s `fill_s1_end`, `NbeSemMotive.v`'s `csub_per_wk_l`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indGlue.v` | written | C3's `NbeNeS1ind.v`'s `cper_s1ind_base`, `NbeHcomS1ind.v`'s `rcof_s1ind_hcom`, `NbeReify.v`'s `cglue`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indStuck.v` | written | C3's `NbeS1indCom.v`'s `s1v_com`, `NbeS1indComEnd.v`'s `s1v_com_end`, `NbeFillS1.v`'s `s1parts_stuck` and `s1parts_sim`, `NbeHcomS1ind.v`'s `tm_dsubst_s1ind_comt` and `ceenv_shift_cs1envp`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indRule.v` | written | C3's `NbeSemIf.v`, its congruence by `crefl`'s disjunct stage by stage, `NbeSemS1indNf.v`'s `s1v_stage_nf`, `NbeS1Order.v`'s transfer along `cle1`; Sterling and Angiuli, arXiv 2101.11479v2, Figs. 10 and 11 (p. 21) |
| `CartesianCircle/NbeS1indInst.v` | written | C3's `NbeS1indRule.v`'s `s1v_rule_of` and `s1vrel_cof`, `NbeS1indSub.v`'s substitutions, `NbeFillS1.v`'s `ccof_tube_cs1envp`, `NbeKanValidDsubst.v`'s `csv_dsubst`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indSelf.v` | written | C3's `NbeS1indVar.v`'s instances and `s1line_rest`, `NbeSimClo.v`'s `csim_eval`, `NbeSubst.v`'s `cper_csim_iff`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indSelfSub.v` | written | C3's `NbeS1indSub.v`'s substitutions at the base and along the tube, `NbeS1indSelf.v`'s `s1self`, `NbeSemPathLam.v`'s `csem_path_eta`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indSelfOn.v` | written | C3's `NbeS1indSelf.v`'s `s1self` and `cper_s1self`, `NbeS1indSelfSub.v`'s substitutions, `NbeS1indRule.v`'s `s1v_rule_sim`, `NbePerS1.v`'s `s1coh_diag`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indSelfTube.v` | written | C3's `NbeS1indSelfOn.v`, `NbeS1indInst.v`'s `s1v_inst_src` as a premise, `NbePerS1.v`'s `s1coh_tube`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indStuckInst.v` | written | C3's `NbeS1indInst.v`'s instances, `NbeS1indStuck.v`'s `s1v_parts_stuck` and the premises of `s1v_com_stuck`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indStuckSrc.v` | written | C3's `NbeS1indStuckInst.v`'s premises, `NbeS1indCom.v`'s `s1v_com_tube` and `s1v_com_base`, `NbeS1indInst.v`'s `s1v_inst_src`, `NbeS1indVar.v`'s `s1var_dsubst_seq`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indMove.v` | written | C3's `NbeS1indRule.v`'s `c1sim` and `s1vrel`, `NbeS1Order.v`'s laws along `cle1`, `NbeSimS1.v`'s along `csim`, `NbeKanS1Read.v`'s `cs1_move` |
| `CartesianCircle/NbeS1indSide.v` | written | C3's `NbeS1indGlue.v`'s `cper_s1ind_hcom`, `NbeS1indComEnd.v`'s `s1v_com_on`, `NbeS1indStuck.v`'s `s1v_com_stuck` with the premises of `NbeS1indStuckInst.v` and `NbeS1indStuckSrc.v`, `NbeS1indSelfOn.v` and `NbeS1indSelfTube.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indSides.v` | written | C3's `NbeS1indSide.v`'s `s1v_side`, `NbeS1indCom.v`'s `s1v_com`, `s1v_com_at` and `s1v_com_base_at`, `NbeS1indComEnd.v`'s `s1v_com_end`; Sterling and Angiuli, arXiv 2101.11479v2, Figs. 10 and 11 (p. 21) |
| `CartesianCircle/NbeS1indVarRule.v` | written | C3's `NbeS1indRule.v`'s `s1v_rule`, `NbeS1indSides.v`'s `s1v_sides`; Sterling and Angiuli, arXiv 2101.11479v2, Figs. 10 and 11 (p. 21) |
| `CartesianCircle/NbeSemS1ind.v` | written | C3's `NbeSemIf.v`'s computation rules, `NbeNeIf.v`'s `ccof_if_const`, `NbeSemS1indLoop.v`'s readings at `loop`, `NbeSemPathLam.v`'s `csem_path_beta`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indBeta.v` | written | C3's `NbePlam.v`'s `ccof_papp_plam`, `NbeSubst.v`'s moves along cofinal and similar computations, `EvalSimilar.v`'s `eval_sim`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeSemS1indCong.v` | written | C3's `NbeSemIf.v`'s `csem_if`, `NbeS1indVarRule.v`'s `s1var_rule`, `NbeS1indBeta.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4) |
| `CartesianCircle/NbeS1indTermLine.v` | written | C3's `NbeS1indLine.v`'s `s1line_sub`, `s1line_teq`, `s1line_kan_at`, `NbeKanFill.v`'s `fill_kan`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indTermInst.v` | written | C3's `NbeS1indInst.v`'s `s1v_inst_base`, `s1v_inst_tube` and `s1v_inst_src`, `NbeS1indSub.v`'s `s1v_sub_base`, `s1v_sub_tube` and `s1v_sub_src`, `NbeS1indVarRule.v`'s `s1var_rule`, `NbeS1indBeta.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indTermCom.v` | written | C3's `NbeS1indCom.v`'s `s1v_com_base`, `s1v_com_base_at`, `s1v_com_tube` and `s1v_com_at`, `NbeS1indTermInst.v`, `NbeS1indTermLine.v`'s `s1tline_kan_at`, `NbeS1indComTy.v`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indTermSyntax.v` | written | C3's `NbeS1indTermCom.v`, whence `s1t_fill_eq` and `s1t_com_term` moved, `NbeS1indLine.v`'s `s1line_eq`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeS1indTermStuck.v` | written | C3's `NbeS1indSide.v`'s `s1v_side_stuck`, `NbeS1indTermCom.v`'s `s1t_com_at`, `NbeS1indTermSyntax.v`'s `s1t_com_term`, `NbeS1indComEnd.v`'s `s1v_com_end`, `NbeKanS1Read.v`'s `s1_chcom`, `s1_c1_htube` and `s1_c1_hbase`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/NbeSemFill.v` | written | C3's `FillTyping.v`'s `has_ty_fill`, `fill_base` and `fill_tube`, `NbeSemCom.v`'s `csem_com`, `csem_com_refl` and `csem_com_tube`, `NbeFundMotive.v`'s `ccom_coh` |
| `CartesianCircle/NbeSemS1indRhs.v` | written | C3's `CircleTyping.v`'s `has_ty_s1ind_com`, `NbeSemFill.v`'s `cv_has_fill`, `cv_fill_base` and `cv_fill_tube`, `NbeSemCom.v`'s `csem_com`, `csem_com_refl` and `csem_com_tube`, `NbeSemS1indCong.v`'s `csem_s1ind`; the rule after Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21 |
| `CartesianCircle/NbeSemS1indComRule.v` | written | C3's `NbeS1indSide.v`'s `s1v_side`, `NbeS1indGlue.v`'s `cper_s1ind_hcom`, `NbeS1indTermStuck.v`'s `s1t_stuck`, `NbeSemS1indRhs.v`'s `cv_s1ind_com_refl` and `cv_s1ind_com_tube`; the rule after Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21 |
| `CartesianCircle/GluingEnv.v` | written | C2's `GluingEnv.v`, unchanged but for its imports; Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.4, pp. 35–36), through it |
| `CartesianCircle/GluingSemantic.v` | written | C2's `GluingSemantic.v`, unchanged but for its imports; Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36), through it |
| `CartesianCircle/GluingPiSigma.v` | written | C2's `GluingPiSigma.v`, unchanged but for its imports; Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36), through it |
| `CartesianCircle/GluingPaths.v` | written | C2's `GluingPaths.v`, unchanged but for its imports; Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36), through it |
| `CartesianCircle/GluingCof.v` | written | C2's `GluingCof.v`, unchanged but for its imports; Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36), through it |
| `CartesianCircle/GluingGlue.v` | written | C2's `GluingGlue.v`, with its example's Glue type typed in place; the rules of Glue in `Typing.v` (Angiuli et al., MSCS 2021, §2.11, p. 447, through them); the semantic judgments after Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.5, p. 36) |
| `CartesianCircle/GluingSim.v` | written | C2's `GluingSim.v`, with the clause at the circle under similarity by induction on `gs1`; Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it; the paper has no dimensions, so no similarity of readings |
| `CartesianCircle/GluingComBool.v` | written | C2's `GluingComBool.v`, without its `rsys_nfsys`, which `GluingReifyS1.v` states; Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it |
| `CartesianCircle/GluingS1Rules.v` | written | C2's `GluingComBool.v` and its rules of `bool` in `GluingSemantic.v`, with the stuck composition glued by `gs1_hcom`; the rules after Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2, p. 4, and the stuck composition after their Fig. 10, p. 21 |
| `CartesianCircle/SubstInstances.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); C2's and C1c's `SubstInstances.v`, unchanged over C3's terms; since 2026-11-13 `LibCubical/SubstInstancesRow.v`'s `Make` at C3's row of instances |
| `CartesianCircle/RowSubstInstances.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowContexts.v` with C3's `scons`, C1a's `dcomp` and the laws of substitutions for `LibCubical/SubstInstancesRow.v`; `ty_subst_comp` moved to `RowContexts.v` on 2026-11-13 |
| `CartesianCircle/GluingValid.v` | written | C2's `GluingValid.v`, with the circle valid as `bool` is; Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it; the paper has no Kan operation, so no validity of lines |
| `CartesianCircle/GluingComPath.v` | written | C2's `GluingComPath.v`, unchanged but for its imports; Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it |
| `CartesianCircle/GluingComSigma.v` | written | C2's `GluingComSigma.v`, unchanged but for its imports; Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it |
| `CartesianCircle/GluingComPi.v` | written | C2's `GluingComPi.v`, unchanged but for its imports; Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it |
| `CartesianCircle/GluingFiber.v` | written | C2's `GluingFiber.v`, unchanged but for its imports; Angiuli et al., MSCS 2021, §2.7 (p. 442) and §2.11 (p. 448), through it |
| `CartesianCircle/GluingComGlue.v` | written | C2's `GluingComGlue.v`, unchanged but for its imports; Angiuli et al., MSCS 2021, §2.7 (p. 443) and §2.11 (pp. 448–449), through it |
| `CartesianCircle/GluingComGlueRule.v` | written | C2's `GluingComGlueRule.v`, unchanged but for its imports; Angiuli et al., MSCS 2021, §2.11 (pp. 448–449), through it |
| `CartesianCircle/GluingComGlueValid.v` | written | C2's `GluingComGlueValid.v`, unchanged but for its imports; Angiuli et al., MSCS 2021, §2.11 (pp. 448–449), through it |
| `CartesianCircle/GluingCom.v` | written | C2's `GluingCom.v`, with the case at the circle from `GluingS1Rules.v`; Angiuli et al., MSCS 2021, §2.11 (pp. 448–449); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it |
| `CartesianCircle/GluingGlueType.v` | written | C2's `GluingGlueType.v`, but for its imports and the whole equivalence glued; Angiuli et al., MSCS 2021, §2.11, Glue type formation (p. 447), through it |
| `CartesianCircle/GluingSubst.v` | written | C2's `GluingSubst.v`, unchanged but for its imports; Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36), through it |
| `CartesianCircle/Plain.v` | written | C2's `Plain.v`, with an `s1ind`'s motive free of Glue types, as an `if`'s, and the circle, `base` and `loop` plain |
| `CartesianCircle/GluingReifyTy.v` | written | C2's `GluingReifyTy.v`, with the circle's case |
| `CartesianCircle/GluingIf.v` | written | C2's `GluingIf.v`, with normal forms at `bool` inverted past the circle's, and C3's `nf_of_canon` for its constant case |
| `CartesianCircle/GluingS1indNf.v` | written | C3's `GluingIf.v`, at the circle's normal forms, and C3's `NbeSemS1indNe.v`, its branch at `loop` read back at a fresh dimension |
| `CartesianCircle/GluingComAt.v` | written | C3's `GluingS1Rules.v` and `GluingComBool.v`, their stage lemmas applied at one environment |
| `CartesianCircle/GluingS1indFill.v` | written | C3's `GluingS1Rules.v`, its composition in the circle at the environment of `s1ind_comt`, and C3's `NbeFillS1.v`, the filler in the completeness model |
| `CartesianCircle/SubstOrder.v` | written | C3's `Similarity.v` and `FuelOrder.v`, with closures under a substitution of terms, graded by the fuel; Abel, habilitation thesis, §3.5 (p. 26, footnote 8) |
| `CartesianCircle/SubstOrderLaws.v` | written | C3's `Similarity.v`, its laws restated for `SubstOrder.v`'s order, with environments under a stage by C3's `EvalStage.v` |
| `CartesianCircle/EvalSubstOrder.v` | written | C3's `EvalSimilar.v`, its induction on the fuel restated for `SubstOrder.v`'s order, readback below rather than equal, with regular values |
| `CartesianCircle/GluingSubstOrder.v` | written | C3's `GluingSim.v`, its invariance restated one way for `SubstOrder.v`'s order, from a family of glued readings at growing grades |
| `CartesianCircle/GluingS1indLine.v` | written | C3's `GluingSubstOrder.v` at the substitution of the filler's term and `GluingS1indFill.v`'s filler and motive; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/GluingComAtLine.v` | written | C3's `GluingComAt.v`, its two cases restated as a predicate on a line, the tube at one stage of the line's context |
| `CartesianCircle/GluingComAtPath.v` | written | C3's `GluingComPath.v` and `GluingPaths.v`'s `glued_T_plam`, at the level of values; Angiuli et al., MSCS 31 (2021), §2.10 (pp. 446–447) |
| `CartesianCircle/GluingComAtFill.v` | written | C3's `GluingComSigma.v` (the filler of the first projections), at the level of values, moved out of `GluingComAtSigma.v`; Angiuli et al., MSCS 31 (2021), §2.8 (p. 445) |
| `CartesianCircle/GluingComAtSigma.v` | written | C3's `GluingComSigma.v` and `GluingPiSigma.v`'s `glued_T_pair` and `glued_T_snd`, at the level of values; Angiuli et al., MSCS 31 (2021), §2.8 (p. 445) |
| `CartesianCircle/GluingComAtCoe.v` | written | C3's `GluingComPi.v` (the argument coerced and its filler), at the level of values; `FillTyping.v`'s `kan_ok_coe` and `GluingSubstOrder.v`'s `glued_ty_sub` |
| `CartesianCircle/GluingComAtPi.v` | written | C3's `GluingComPi.v` (`glued_com_pi`, `glued_com_rule_pi`), at the level of values, as `GluingComAtSigma.v`; `ComPiSigmaSteps.v`'s `kan_ok_pi_app` and `com_pi_app`, `GluingRenaming.v`'s `rglued_app` |
| `CartesianCircle/GluingComAtUnglue.v` | written | C3's `GluingComGlue.v` (`glued_icom_glue`, its composition of the `unglue`s in `B`), at the level of values, as `GluingComAtPi.v`; Angiuli et al., MSCS 31 (2021), §2.11 (pp. 448–449) |
| `CartesianCircle/GluingFiberAt.v` | written | C3's `GluingFiber.v` (`glued_glue_to_fiber`, `glued_equiv_contr`), at the level of values, as `GluingComAtPi.v`; Angiuli et al., MSCS 31 (2021), §2.7 (p. 443) and §2.11 (p. 448) |
| `CartesianCircle/GluingContrAt.v` | written | C3's `GluingFiber.v` (`glued_contr_extend`), `GluingEquiv.v` (`gw_hfiber`), at the level of values, as `GluingFiberAt.v`; Angiuli et al., MSCS 31 (2021), §2.7 (pp. 442–443) |
| `CartesianCircle/GluingTypesRen.v` | written | C2-Plain's `GluingTypes.v` (`rglued_ty_ren`, `glued_ty_ren`), at C3's clause of Glue types |
| `CartesianCircle/GluingPartialAt.v` | written | C3's `GluingFiber.v` (`glued_wglue`'s parts), at the level of values, as `GluingReflectionLaws.v`'s `rglued_unglue_at` |
| `CartesianCircle/GluingWglueAt.v` | written | C3's `GluingFiber.v` (`glued_wglue`), at the level of values, as `GluingFiberAt.v`; Angiuli et al., MSCS 31 (2021), §2.11 (p. 448) |
| `CartesianCircle/GluingIcomTubeAt.v` | written | C3's `GluingComGlue.v` (`glued_icom_glue`'s tube at the target), at the level of values, as `GluingComAtPath.v`; Angiuli et al., MSCS 31 (2021), §2.11 (p. 449) |
| `CartesianCircle/GluingIcomFiberAt.v` | written | C3's `GluingComGlue.v` (`glued_icom_glue`'s extension of the fiber), at the level of values, as `GluingWglueAt.v`; Angiuli et al., MSCS 31 (2021), §2.7 (p. 442) and §2.11 (p. 449) |
| `CartesianCircle/GluingIcomAt.v` | written | C3's `GluingComGlue.v` (`glued_icom_glue`), at the level of values, as `GluingWglueAt.v`; Angiuli et al., MSCS 31 (2021), §2.11 (p. 449) |
| `CartesianCircle/GluingGluePartAt.v` | written | C3's `GluingComGlueRule.v` (`glued_com_rule_glue_of`'s reading at `T` where `∀z.α` holds), at the level of values at one stage, as `GluingIcomAt.v`; Angiuli et al., MSCS 31 (2021), §2.11 (pp. 448–449) |
| `CartesianCircle/GluingComGlueAt.v` | written | C3's `GluingComGlue.v` (`glued_com_glue`), at the level of values, as `GluingIcomAt.v`; Angiuli et al., MSCS 31 (2021), §2.11 (pp. 448–449) |
| `CartesianCircle/GluingComAtGlue.v` | written | C3's `GluingComGlueRule.v` (`glued_com_rule_glue_of`), at the level of values, as `GluingComAtPi.v`; Angiuli et al., MSCS 31 (2021), §2.11 (pp. 448–449) |
| `CartesianCircle/GluingComAtAll.v` | written | C3's `GluingCom.v` (`glued_com_rule_all`, its induction on `ty_size`), at the level of values, without its case at Glue types |
| `CartesianCircle/GluingS1indEnv.v` | written | C3's `GluingS1indNf.v` (`rglued_s1ind_nf`) at a glued environment, `GluingS1Rules.v`'s `glued_T_base` and `glued_T_loop`, `GluingS1indFill.v`'s `glued_ty_motive_fill` |
| `CartesianCircle/GluingS1indHcomParts.v` | written | C3's `GluingS1indNf.v` (its `s1ind_branches`), `GluingS1indFill.v`'s `glued_fill_s1` and `CircleTyping.v`'s `has_ty_s1ind_com`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/GluingS1indHcomCase.v` | written | C3's `CircleTyping.v`'s `has_ty_s1ind_com`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/GluingS1indHcom.v` | written | C3's `GluingS1indNf.v` (its `rglued_s1ind_nf`); Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21) |
| `CartesianCircle/GluingS1ind.v` | written | C3's `GluingIf.v` (`glued_T_if`), `GluingS1indHcom.v`'s `rglued_s1ind_env` and `GluingPaths.v`'s `glued_T_plam`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4), Fig. 11 (p. 21) |
| `CartesianCircle/GluingEquiv.v` | written | C2's `GluingEquiv.v`, unchanged but for its terms; Angiuli et al., MSCS 31 (2021), §2.7 (pp. 442–443), through it |
| `CartesianCircle/GluingFundamental.v` | written | C2's `GluingFundamental.v`, with the cases of the circle's formation, `base`, `loop` and `s1ind`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, p. 36) |
| `CartesianCircle/SyntaxDec.v` | written | C2's `SyntaxDec.v`, with the circle's syntax |
| `CartesianCircle/Decision.v` | written | C2's `Decision.v` as of its part (l6a); Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.5, p. 36); Sterling and Angiuli, arXiv 2101.11479v2, Corollary 47 (p. 12) |
| `CartesianCircle/Primes.v` | written | C2's `Primes.v`, its prime faces and pointed hypotheses moved to CartesianInterval's `Pointed.v`; Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23), through `Restriction.v`'s faces, prime lists written here, which the paper does not name; its gluing (`cover_primes`, `prime_not`) moved to CartesianInterval's `Pointed.v` on 2026-11-13, and its proof of `ty_eq_primes` is LibCubical's, by the functor of `LibCubical/PrimesRow.v` at `RowPrimes.v` since 2026-11-13 |
| `CartesianCircle/RowPrimes.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowSysFaces.v` with C1a's prime lists, its gluing over them and its least hypotheses, for `LibCubical/PrimesRow.v` |
| `CartesianCircle/HypInversion.v` | written | C2's `HypInversion.v`, under any hypotheses by `Primes.v`; Huber, arXiv 1607.04156v2, §3, rule Gl-E (p. 7), by `Injectivity.v`, from which it differs as `Injectivity.v` does, under prime hypotheses only |
| `CartesianCircle/CheckerCases.v` | written | C2's `CheckerCases.v` |
| `CartesianCircle/CheckerTypes.v` | written | C2's `CheckerTypes.v`; Angiuli et al., MSCS 31 (2021), published version, §2.11; its deciders are LibCubical's, by the functor of `LibCubical/CheckerTypesRow.v` at `RowCheckerTypes.v` since 2026-11-13 |
| `CartesianCircle/RowCheckerTypes.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowPrimes.v` with C3's types of decisions (`CheckerCases.v`), for `LibCubical/CheckerTypesRow.v` |
| `CartesianCircle/RowNormalTrees.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowPrimes.v` with C1a's order unfolded and normal forms of cofibrations, C3's shapes, normal forms, normalization at an instance and rules of systems, for `LibCubical/NormalTreesRow.v` |
| `CartesianCircle/RowFaceDecision.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowPrimes.v` with C1a's unification, the lemma on the faces it solves and the decision of `Forall` on a list, and C3's judgments from the choices of faces (`Restriction.v`), for `LibCubical/FaceDecisionRow.v` |
| `CartesianCircle/CheckerRules.v` | written | C2's `CheckerRules.v` |
| `CartesianCircle/CheckerIntro.v` | written | C2's `CheckerIntro.v` |
| `CartesianCircle/CheckerGlue.v` | written | C2's `CheckerGlue.v`; Angiuli et al., MSCS 31 (2021), published version, §2.11; Huber, arXiv 1607.04156v2, §3, rule Gl-E (p. 7), through `HypInversion.v`, from which it differs as `Injectivity.v` does, under prime hypotheses only |
| `CartesianCircle/CheckerS1.v` | written | C2's `CheckerCases.v` (its `infer_if`), with `CircleTyping.v`'s inversion; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4) |
| `CartesianCircle/Checker.v` | written | C2's `Checker.v`, with the circle's formation, `base`, `loop` and `s1ind`; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4), and Fig. 11 (p. 21) for the equation it implements on the model's `fhcom`, at `hcom_S1` here |
| `CartesianCircle/CheckerDecision.v` | written | C2's `CheckerDecision.v`, with an example at the circle |
