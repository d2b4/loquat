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
| `CartesianPiSigma/Syntax.v` | written | Angiuli et al., MSCS 2021, §2.4 (p. 440), §2.7 (pp. 442, 444), §§2.8–2.10 (pp. 445–446), §2.13 (p. 451); σ-calculus operations (Abadi et al., JFP 1991, authors' version, §3.1, pp. 10–11); C1b's `Syntax.v` |
| `CartesianPiSigma/Typing.v` | written | Angiuli et al., MSCS 2021, §§2.4–2.7 (pp. 440–442), §2.8 (p. 445), §2.9 (p. 446), §2.10 (pp. 446–447), §2.13 (p. 451); C1b's `Typing.v`; at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it [1] |
| `CartesianPiSigma/Examples.v` | written | Angiuli et al., MSCS 2021, §§2.7–2.10 |
| `CartesianPiSigma/SyntaxLaws.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); C1b's `SyntaxLaws.v`; `inst_inst` moved from `GluingValid.v`; the laws derived from its inductions are `LibCubical/DimSubst.v`'s since 2026-11-02 |
| `CartesianPiSigma/SubstLaws.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); C1b's `SubstLaws.v`; the laws derived from its inductions are `LibCubical/TermSubst.v`'s since 2026-11-02; holds `ty_subst1_shift`, from `LibCubical/TermSubst.v`, since 2026-11-13 |
| `CartesianPiSigma/SubstInstances.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); `scons_ext`, `ty_inst_comp` and `tm_inst_comp` moved from `SubstLaws.v`, earlier from `GluingValid.v`; since 2026-11-13 `LibCubical/SubstInstancesRow.v`'s `Make` at C1c's row of instances |
| `CartesianPiSigma/RowSubstInstances.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowContexts.v` with C1c's `scons`, C1a's `dcomp` and the laws of substitutions for `LibCubical/SubstInstancesRow.v`; `ty_subst_comp` moved to `RowContexts.v` on 2026-11-13 |
| `CartesianPiSigma/RowContexts.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C1c's operations, membership of contexts, computations and laws for `LibCubical/ContextLaws.v`; `ty_subst_comp` moved here from `RowSubstInstances.v` on 2026-11-13 |
| `CartesianPiSigma/RowTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C1a's entailment and order, C1c's judgments, its well-formed contexts and the rules for `LibCubical/KanSystemsRow.v` |
| `CartesianPiSigma/ContextLaws.v` | written | `LibCubical/ContextLaws.v` at C1c's row of contexts, since 2026-11-13; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6, weakening and exchange (p. 441), whose renamings between contexts its laws serve; C1b's `SyntaxDimLaws.v`, the part on contexts |
| `CartesianPiSigma/Induction.v` | written | The judgments of `Typing.v`; Angiuli et al., MSCS 2021, §2.7 (p. 442), §2.8 (p. 445), §2.9 (p. 446), §2.10 (p. 447); C1b's `Induction.v` |
| `CartesianPiSigma/CofStability.v` | written | Angiuli et al., MSCS 2021, §2.4 (p. 439); C1b's `CofStability.v` |
| `CartesianPiSigma/DimStability.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436); C1b's `DimStability.v` |
| `CartesianPiSigma/Renaming.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); C1b's `Renaming.v`; holds `CtxConv.v`'s `in_ctx_wf` since 2026-11-13; holds `OpenSubst.v`'s judgments at an instance (C1b's `Fundamental.v`) since 2026-11-13 |
| `CartesianPiSigma/Substitution.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); C1b's `Substitution.v` |
| `CartesianPiSigma/Reduction.v` | written | Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §2 (pp. 2–4; Π and Σ, p. 3), its path types dependent over the dimension, where Huber's `Path` is not; C1b's `Reduction.v` [2] |
| `CartesianPiSigma/SubjectReduction.v` | written | Huber, arXiv 1607.04156v2, §2 (p. 2); C1b's `SubjectReduction.v` |
| `CartesianPiSigma/ModelReduction.v` | written | Huber, arXiv 1607.04156v2, §2 (pp. 2–4); C1c's `Reduction.v`, without types [3] |
| `CartesianPiSigma/Model.v` | written | Huber, arXiv 1607.04156v2, §3 (pp. 6–8; Pi-E, Si-E and Pa-E, p. 7; Cases Pi-C, Si-C and Pa-C, p. 8), as partial equivalences; C1b's `Computability.v` [3] |
| `CartesianPiSigma/ModelPer.v` | written | Huber, arXiv 1607.04156v2, Lemma 3.8 (1)(b) to (5) (pp. 10–11), Lemma 3.11 (p. 13), for untyped reduction and the relations of `Model.v` |
| `CartesianPiSigma/ModelReducts.v` | written | Angiuli et al., MSCS 2021, §2.9 (p. 446), §2.10 (p. 447) |
| `CartesianPiSigma/ModelCom.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (p. 23), (2) and (3) and a composition from a point to itself, not the reduct of (1); Angiuli et al., MSCS 2021, §§2.8–2.10 |
| `CartesianPiSigma/ModelComPi.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (p. 23); Angiuli et al., MSCS 31, 2021, §2.9 (p. 446) |
| `CartesianPiSigma/ModelComSigma.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (p. 23); Angiuli et al., MSCS 31, 2021, §2.8 (p. 445) |
| `CartesianPiSigma/ModelComPath.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (p. 23); Angiuli et al., MSCS 31, 2021, §2.10 (p. 447) |
| `CartesianPiSigma/ModelComAll.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (p. 23), (2) and (3) and a composition from a point to itself, not the reduct of (1) |
| `CartesianPiSigma/ModelClosing.v` | written | Huber, arXiv 1607.04156v2, Definition 4.1 (p. 16) [3] |
| `CartesianPiSigma/ModelValid.v` | written | Huber, arXiv 1607.04156v2, Definition 4.1 (p. 16) [3] |
| `CartesianPiSigma/ModelRules.v` | written | Huber, arXiv 1607.04156v2, Lemma 4.8 (pp. 17–18), Lemma 4.9 (pp. 18–19), Lemma 4.10 (p. 19) read for booleans with the proof of Theorem 4.3 (pp. 28–29), Lemma 4.13 (1) (p. 20) |
| `CartesianPiSigma/ModelPathRules.v` | written | Huber, arXiv 1607.04156v2, Lemma 4.13 (2) to (6) (p. 20), with paths over a line |
| `CartesianPiSigma/ModelKanRules.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (p. 23), proof of Theorem 4.3 (p. 29) |
| `CartesianPiSigma/ModelSplitRules.v` | written | Huber, arXiv 1607.04156v2, the proof of Theorem 4.3 (p. 29) for systems, from Lemma 4.14 (p. 21), and Lemma 4.15 (p. 21) |
| `CartesianPiSigma/Consistency.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), Corollary 4.22 (p. 29); C1b's `Consistency.v` [3] |
| `CartesianPiSigma/Injectivity.v` | written | Huber, arXiv 1607.04156v2, §3, rules Pi-E, Si-E and Pa-E (p. 7); C1b's `Injectivity.v`, and the case split of C1b's `Restriction.v` |
| `CartesianPiSigma/NormalForms.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 6 (p. 9), Appendix C, Fig. 12 (p. 22), whose `fhcom` holds one family of normal forms on `i = r ∨ φ`, here a normal base and a system as tube; C1b's `NormalForms.v` |
| `CartesianPiSigma/OpenComputability.v` | written | Huber, arXiv 1607.04156v2, §3 (pp. 5–13), Case Pi-C and Case Si-C (p. 7); C1b's `OpenComputability.v` |
| `CartesianPiSigma/OpenTypes.v` | written | Huber, arXiv 1607.04156v2, §3, rules Pi-C and Si-C (p. 6), over open contexts and with judgmental equality of the family's instances; C1b's `OpenComputability.v` |
| `CartesianPiSigma/OpenStability.v` | written | Huber, arXiv 1607.04156v2, Lemma 3.6 (p. 10); C1b's `OpenComputability.v` |
| `CartesianPiSigma/OpenConversion.v` | written | Huber, arXiv 1607.04156v2, Lemmas 3.8 (1) and 3.11 (pp. 10, 13), under judgmental equality of types; C1b's `OpenComputability.v` |
| `CartesianPiSigma/Reflection.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 6 (p. 9), Appendix C, Fig. 12 (p. 22); C1b's `Reflection.v` |
| `CartesianPiSigma/ReflectionTypes.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Appendix C, Fig. 12 (p. 22); C1b's `Reflection.v` |
| `CartesianPiSigma/Functionality.v` | written | Angiuli et al., MSCS 2021, §2.5, the functionality principles (p. 441), for every variable at once, and §2.6 (p. 441); C1b's `Functionality.v` |
| `CartesianPiSigma/OpenSubst.v` | written | Huber, arXiv 1607.04156v2, §4, Definition 4.1 (p. 16), over single substitutions where it takes pairs; C1b's `OpenSubst.v` and `Fundamental.v`; the proofs of its lemmas on `osub` and at an instance and a typed substitution are `LibCubical/OpenSubst.v`'s since 2026-11-02, and since 2026-11-13 `osub` and its lemmas are `LibCubical/OpenSubstRow.v`'s `Make` at C1c's row of computable substitutions |
| `CartesianPiSigma/RowOpenSubst.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPiSigmaSteps.v` (since 2026-11-13; of `RowComPathTyping.v`, `RowComPiSigmaTyping.v`, and of `RowFillTyping.v` before) with C1c's computability of open types and terms, its renamings, and the computations, laws, rules and lemmas, for `LibCubical/OpenSubstRow.v`; `RowOpenIntro.v` extends it; `ren_ok`, `ren_ok_shift`, `ty_subst_ext` and `C_cons` moved to `RowComPiSigmaTyping.v` on 2026-11-13 |
| `CartesianPiSigma/OpenIf.v` | written | Huber, arXiv 1607.04156v2, Lemma 4.10 (p. 19); C1b's `OpenIf.v` |
| `CartesianPiSigma/DimConv.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4, equality reflection (pp. 439–440); Huber, arXiv 1607.04156v2, the observation before Remark 4.18 (p. 23); C1b's `DimConv.v` |
| `CartesianPiSigma/CtxConv.v` | written | `LibCubical/CtxConvRow.v`'s `Make` at C1c's row of the instances of judgments by a unifier, since 2026-11-13, whose lemmas are `LibCubical/UnifierInst.v`'s; its lemma `in_ctx_wf` moved to `Renaming.v`; C1b's `CtxConv.v`; Angiuli et al., MSCS 2021, §2.4 (p. 439) |
| `CartesianPiSigma/RowCtxConv.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): C1a's entailed unifiers and least cofibrations, C1c's substitutions of term variables, and the rules and lemmas for `LibCubical/CtxConvRow.v` |
| `CartesianPiSigma/NormalSystems.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Appendix C, Fig. 12 (p. 22); Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); C1b's `NormalSystems.v` |
| `CartesianPiSigma/KanSystems.v` | written | `LibCubical/KanSystemsRow.v` at C1c's row of typing, since 2026-11-13, whose lemmas are `LibCubical/KanSystems.v`'s; Angiuli et al., MSCS 2021, §2.10 (p. 447); C1b's `KanSystems.v`; at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it |
| `CartesianPiSigma/KanTyping.v` | written | `LibCubical/KanTypingRow.v` at C1c's row of the typing of compositions, since 2026-11-13, whose lemmas are `LibCubical/KanTyping.v`'s; Angiuli et al., MSCS 2021, §2.10 (p. 447); C1b's `KanTyping.v`; its proofs are `LibCubical/KanTyping.v`'s since 2026-11-02; the paper's convention (§2.5, p. 441) types both sides of the equation, `Typing.v`'s rule its left side only |
| `CartesianPiSigma/RowKanTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowCtxConv.v` with C1a's substitutions of cofibrations and entailed unifiers, C1c's substitutions of dimensions, and the rules and lemmas for `LibCubical/KanTypingRow.v` |
| `CartesianPiSigma/ComPathTyping.v` | written | Angiuli et al., MSCS 2021, §2.10 (p. 447); C1b's `ComPathTyping.v`; its proofs are LibCubical's, by the functor of `LibCubical/ComPathTypingRow.v` at `RowComPathTyping.v` since 2026-11-13 (`LibCubical/ComPathTyping.v`'s from 2026-11-02) |
| `CartesianPiSigma/FillTyping.v` | written | `LibCubical/FillTypingRow.v`'s `Make` at C1c's row of filling and coercion, since 2026-11-13, whose proofs were `LibCubical/FillTyping.v`'s from 2026-11-02; Angiuli et al., MSCS 2021, §2.7 (pp. 442, 444) |
| `CartesianPiSigma/RowFillTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowKanTyping.v` with C1a's shift of a dimension, C1c's filling, coercion and premises of `com`, and the rules and lemmas for `LibCubical/FillTypingRow.v` |
| `CartesianPiSigma/RowComPiSigmaTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowFillTyping.v` with C1c's computations of substitution of one dimension at Π and Σ types and their terms, the definitions of `com_sigma` and `com_pi`, and the laws, rules and lemmas of C1c's judgments, for `LibCubical/ComPiSigmaTypingRow.v`; `RowOpenSubst.v` extends it |
| `CartesianPiSigma/RowComPathTyping.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPiSigmaTyping.v` with C1c's `com_path` and its parts, their definitions and computations under substitution of dimensions, and the laws, rules and lemmas of C1c's judgments, for `LibCubical/ComPathTypingRow.v`; `RowComPiSigmaSteps.v` extends it; `plam` moved from `RowOpenIntro.v`, and `com_path`, its parts and their computations from `RowOpenKanPath.v` |
| `CartesianPiSigma/RowComPiSigmaSteps.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowComPathTyping.v` with C1c's computations of substitution of terms through `com`, application, variables and `abort`, and the laws, rules and lemmas of its syntax and judgments, for `LibCubical/ComPiSigmaStepsRow.v`; `tm_subst_ext` moved from `RowOpenInstances.v`, `E_fst_beta` and `E_snd_beta` moved from `RowOpenIntro.v`, `ren_ok_dshift` and `ty_dsubst1_subst1` moved from `RowOpenKanPi.v`, `RowOpenSubst.v` extends it |
| `CartesianPiSigma/ComPiSigmaTyping.v` | written | Angiuli et al., MSCS 2021, §2.7 (p. 442), §2.8 (p. 445), §2.9 (p. 446); its proofs are LibCubical's, by the functor of `LibCubical/ComPiSigmaTypingRow.v` at `RowComPiSigmaTyping.v` since 2026-11-13 (`LibCubical/ComPiSigmaTyping.v`'s from 2026-11-02) |
| `CartesianPiSigma/ComPiSigmaSteps.v` | written | Angiuli et al., MSCS 2021, §2.8 (p. 445), §2.9 (p. 446); its proofs are LibCubical's, by the functor of `LibCubical/ComPiSigmaStepsRow.v` at `RowComPiSigmaSteps.v` since 2026-11-13 |
| `CartesianPiSigma/OpenKan.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), its first conclusion only, from any `r` to any `r'`; Sterling and Angiuli, arXiv 2101.11479v2, Appendix C, Fig. 12 (p. 22); C1b's `OpenKan.v` |
| `CartesianPiSigma/OpenKanPath.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), case Pa-C (p. 26), its first conclusion only, from any `r` to any `r'`; C1b's `OpenKan.v`; the proofs of its lemmas but `dctx_ins1` are `LibCubical/OpenKanPath.v`'s since 2026-11-02, and since 2026-11-13 the lemmas, `dctx_ins1` with them, are `LibCubical/OpenKanPathRow.v`'s `Make` at C1c's row of the Kan operation at path types |
| `CartesianPiSigma/RowOpenKanPath.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenIntro.v` with C1c's `com_path` and its parts, sizes of types, `ocomp_on` and `kan_comp`, C1a's laws of `KanPathSubst.v`, and the lemmas of C1c's judgments and computability, for `LibCubical/OpenKanPathRow.v`; `com_path`, its parts and the laws they need moved to `RowComPathTyping.v` on 2026-11-13 |
| `CartesianPiSigma/OpenKanSigma.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1), filling, (14) (pp. 23–24), and case Si-C (pp. 25–26), its first conclusion only, from any `r` to any `r'`; filling here a composition to a fresh dimension, not along a connection; Angiuli et al., MSCS 2021, §2.8 (p. 445) |
| `CartesianPiSigma/OpenKanPi.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1), case Pi-C (p. 25), its first conclusion only, from any `r` to any `r'`; Angiuli et al., MSCS 2021, §2.9 (p. 446); C1b's `OpenKan.v`; the proofs of its lemmas but `ocomp_com` are `LibCubical/OpenKanPi.v`'s since 2026-11-02, and since 2026-11-13 its lemmas but `ocomp_com` are `LibCubical/OpenKanPiRow.v`'s `Make` at C1c's row of the Kan operation at Π types |
| `CartesianPiSigma/RowOpenKanPi.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenKanPath.v` with C1c's `com_pi`, its computations of size, substitution and renaming at Π types and application, and the laws, rules and lemmas of C1c's judgments and computability, for `LibCubical/OpenKanPiRow.v`; `app`, `com_pi`, `ty_ren_dsubst1` and `T_app`, and `kan_ok_coe` in its general form, moved to `RowComPiSigmaTyping.v` on 2026-11-13; `ren_ok_dshift` and `ty_dsubst1_subst1` moved to `RowComPiSigmaSteps.v` on 2026-11-13 |
| `CartesianPiSigma/TypingInversion.v` | written | Angiuli et al., MSCS 2021, §§2.1–2.10 and 2.13 (pp. 435–451), equality reflection for dimensions §2.4 (p. 439); C1c's `DimConv.v` and `CtxConv.v` |
| `CartesianPiSigma/Presupposition.v` | written | Angiuli et al., MSCS 2021, §§2.1–2.10 and 2.13 (pp. 435–451) |
| `CartesianPiSigma/OpenTypeConv.v` | written | Huber, arXiv 1607.04156v2, Lemma 3.8 (1)(a) (p. 10), beside it: computable types carried along judgmental equality, with no counterpart in the paper; C1c's `OpenConversion.v` |
| `CartesianPiSigma/OpenInstances.v` | written | Huber, arXiv 1607.04156v2, Remark 4.2 (5) (p. 17); C1b's `OpenFundamental.v`; the proofs of its lemmas but `ocompty_bool_wf` are `LibCubical/OpenInstances.v`'s since 2026-11-02, and since 2026-11-13 `ofund_ty` and those lemmas are `LibCubical/OpenInstancesRow.v`'s `Make` at C1c's row of instances and computable substitutions under binders |
| `CartesianPiSigma/RowOpenInstances.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowOpenSubst.v` with C1c's computable substitutions and families, its computations through `var` and Π types, and the laws, rules and lemmas, for `LibCubical/OpenInstancesRow.v`; `RowOpenIntro.v` extends it; `ty_subst1`, `TPi`, `ty_ren_pi`, `wf_pi_inv`, `wf_ctx_dshift_cofs`, `wf_ctx_cof_weaken`, `wf_ty_ren` and `ty_eq_subst1_arg` moved to `RowComPiSigmaTyping.v` on 2026-11-13; `tm_subst_ext` moved to `RowComPiSigmaSteps.v` on 2026-11-13 |
| `CartesianPiSigma/OpenIntro.v` | written | Huber, arXiv 1607.04156v2, §3, Case Si-C (p. 7) and Case Pa-C (p. 8); C1b's `OpenFundamental.v`; the proofs of its theorems were `LibCubical/OpenIntro.v`'s from 2026-11-02; since 2026-11-13 `LibCubical/OpenIntroRow.v`'s `Make` at C1c's row of the computability of introductions |
| `CartesianPiSigma/RowOpenIntro.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowFillTyping.v` with C1c's computability of open terms and the laws, rules and lemmas for `LibCubical/OpenIntroRow.v`; `TSigma`, `pair`, `fst`, `snd`, `ty_dsubst_subst1`, `T_pair` and `wf_sigma_inv` moved to `RowComPiSigmaTyping.v` on 2026-11-13; `plam` moved to `RowComPathTyping.v` on 2026-11-13; `E_fst_beta` and `E_snd_beta` moved to `RowComPiSigmaSteps.v` on 2026-11-13 |
| `CartesianPiSigma/OpenFundamental.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17) and Remark 4.2 (5) (p. 17), unary where Definition 4.1 (p. 16) takes pairs of substitutions; C1b's `OpenFundamental.v` |
| `CartesianPiSigma/Normalization.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Theorems 41 and 42, Construction 39 (p. 12), the existence of an equal normal form only; C1b's `Normalization.v` |
| `CartesianPiSigma/NormalTrees.v` | written | Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); C1b's `NormalTrees.v` |
| `CartesianPiSigma/ClosedComputability.v` | written | Huber, arXiv 1607.04156v2, §3 (pp. 7–8), Lemma 3.6 (p. 10), with `bool` for N read by its constants and Σ at every substitution; C1b's `Computability.v`; C1c's `OpenComputability.v` and `OpenStability.v` |
| `CartesianPiSigma/ClosedTypes.v` | written | Huber, arXiv 1607.04156v2, §3 (p. 6), Lemma 3.6 (1) (p. 10), with families compared at judgmentally equal arguments and paths over a line; C1c's `OpenTypes.v` and `OpenStability.v`; moved from `ClosedComputability.v` |
| `CartesianPiSigma/ClosedConversion.v` | written | Huber, arXiv 1607.04156v2, Lemma 3.8 (1)(a) (p. 10), Lemma 3.11 (p. 13), under judgmental equality of types; C1c's `OpenConversion.v` and `OpenTypeConv.v` |
| `CartesianPiSigma/Restriction.v` | written | Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); C1b's `Restriction.v`, with its lemmas for types |
| `CartesianPiSigma/ClosedKan.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), its first conclusion only, at `bool` and from any `r` to any `r'`, §3 (p. 6); C1b's `KanComputability.v` |
| `CartesianPiSigma/ClosedKanPath.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), case Pa-C (p. 26), its first conclusion only, from any `r` to any `r'`; Angiuli et al., MSCS 2021, §2.10 (p. 447); C1b's `KanComputability.v`; C1c's `OpenKanPath.v`; moved from `ClosedKan.v` |
| `CartesianPiSigma/ClosedKanSigma.v` | written | Angiuli et al., MSCS 2021, §2.8 (p. 445); Huber, arXiv 1607.04156v2, Theorem 4.19 (1), filling, (14) (pp. 23–24), and case Si-C (pp. 25–26), its first conclusion only, from any `r` to any `r'`; filling here a composition to a fresh dimension, not along a connection; C1c's `OpenKanSigma.v` |
| `CartesianPiSigma/ClosedKanPi.v` | written | Angiuli et al., MSCS 2021, §2.9 (p. 446); Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), case Pi-C (p. 25), its first conclusion only, from any `r` to any `r'`; C1c's `OpenKanPi.v` |
| `CartesianPiSigma/ClosedSubst.v` | written | Huber, arXiv 1607.04156v2, Definition 4.1 (p. 16), with single substitutions of terms for its pairs, Remark 4.2 (5) (p. 17); C1c's `OpenSubst.v` and `OpenInstances.v` |
| `CartesianPiSigma/ClosedIntro.v` | written | Huber, arXiv 1607.04156v2, Lemma 4.10 (p. 19), rules Si-C and Pa-C (§3, pp. 7–8); C1b's `Fundamental.v`; C1c's `OpenIntro.v` |
| `CartesianPiSigma/ClosedFundamental.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17) and Remark 4.2 (5) (p. 17), unary where Definition 4.1 (p. 16) takes pairs of substitutions; C1b's `Fundamental.v`; C1c's `OpenFundamental.v` |
| `CartesianPiSigma/Canonicity.v` | written | Huber, arXiv 1607.04156v2, Corollary 4.21 and the proof of Corollary 4.22 (p. 29); C1b's `Canonicity.v` |
| `CartesianPiSigma/Domain.v` | written | Abel, Normalization by Evaluation: Dependent Types and Impredicativity, habilitation thesis, LMU München, §3.2 (p. 21), §3.7 (p. 32; Fig. 3.6, p. 33); C1b's `Domain.v` and `Evaluation.v` |
| `CartesianPiSigma/Evaluation.v` | written | Abel, habilitation thesis, §3.2 (p. 21), §3.7 (p. 32; Fig. 3.6, p. 33); C1b's `Evaluation.v`; the equations of `com` in C1c's `Typing.v` |
| `CartesianPiSigma/FuelOrder.v` | written | Abel, habilitation thesis, §3.2 (p. 21); C1c's `Domain.v` |
| `CartesianPiSigma/Fuel.v` | written | Abel, habilitation thesis, §3.2 (p. 21); C1c's `Evaluation.v` |
| `CartesianPiSigma/ReadingLaws.v` | written | C1b's `ReadingLaws.v`; C1c's `Fuel.v` |
| `CartesianPiSigma/EvalRen.v` | written | C1b's `EvalRen.v`; Abel, habilitation thesis, §3.2 (p. 21), which renames nothing; C1c's `Fuel.v` |
| `CartesianPiSigma/RenLaws.v` | written | C1b's `RenLaws.v`; Abel, habilitation thesis, §3.2 (p. 21), which renames nothing; split from C1c's `EvalRen.v` |
| `CartesianPiSigma/StageLaws.v` | written | C1b's `StageLaws.v`; C1c's `ReadingLaws.v` and `EvalRen.v`; `erel_venv_id` moved from `GluingComBool.v` |
| `CartesianPiSigma/EvalStageExt.v` | written | C1b's `EvalLaws.v`; C1c's `Evaluation.v` and `Fuel.v` |
| `CartesianPiSigma/EvalStage.v` | written | C1b's `EvalLaws.v` and `EvalStage.v`; C1c's `EvalStageExt.v` |
| `CartesianPiSigma/Similarity.v` | written | C1b's `EvalSubst.v`; Abel, habilitation thesis, §3.5 (pp. 25–26, footnote 8); C1c's `FuelOrder.v` |
| `CartesianPiSigma/EvalSimilar.v` | written | C1b's `EvalSubst.v`; C1c's `EvalRen.v` and `Similarity.v` |
| `CartesianPiSigma/Computations.v` | written | Abel, habilitation thesis, §3.2 (p. 21); C1c's `Fuel.v` |
| `CartesianPiSigma/NbePer.v` | written | Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianPiSigma/NbePerLaws.v` | written | Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianPiSigma/NbeCtx.v` | written | Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianPiSigma/NbeRegular.v` | written | C1c's `Fuel.v` and `EvalStageExt.v` |
| `CartesianPiSigma/NbeBoolLaws.v` | written | C1c's `StageLaws.v`; moved out of `NbeRegular.v` |
| `CartesianPiSigma/NbePerExt.v` | written | Abel, habilitation thesis, §4.4 (p. 46); C1c's `NbeSim.v` |
| `CartesianPiSigma/NbePerShift.v` | written | Abel, habilitation thesis, §4.4 (p. 46); C1c's `NbePerExt.v` and `EvalStage.v` |
| `CartesianPiSigma/NbePerRen.v` | written | C1c's `NbePerShift.v` and `EvalRen.v` |
| `CartesianPiSigma/NbeCofinal.v` | written | C1c's `NbeSim.v` and `Computations.v` |
| `CartesianPiSigma/NbeGlue.v` | written | Abel, habilitation thesis, §4.5 (p. 47) |
| `CartesianPiSigma/NbeGlueBool.v` | written | Abel, habilitation thesis, §4.5 (p. 47) |
| `CartesianPiSigma/NbeNePair.v` | written | Abel, habilitation thesis, §4.5 (p. 47); C1c's `Domain.v` |
| `CartesianPiSigma/NbeGlueSigma.v` | written | Abel, habilitation thesis, §4.5 (pp. 47–48) |
| `CartesianPiSigma/NbeNeApp.v` | written | Abel, habilitation thesis, §4.5 (p. 47); C1c's `Evaluation.v` |
| `CartesianPiSigma/NbeGluePi.v` | written | Abel, habilitation thesis, §4.5 (pp. 47–48) |
| `CartesianPiSigma/NbeNePath.v` | written | Abel, habilitation thesis, §4.5 (p. 47); C1c's `Evaluation.v` |
| `CartesianPiSigma/NbeGluePath.v` | written | Abel, habilitation thesis, §4.5 (pp. 47–48) |
| `CartesianPiSigma/NbeReify.v` | written | Abel, habilitation thesis, §4.5 (pp. 47–48) |
| `CartesianPiSigma/NbeSemJudg.v` | written | Abel, habilitation thesis, §4.4 (p. 46), §4.5 (p. 48) |
| `CartesianPiSigma/NbeSemForm.v` | written | Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianPiSigma/NbeSimClo.v` | written | C1c's `Similarity.v` |
| `CartesianPiSigma/NbeSim.v` | written | C1c's `NbeCofinal.v`; Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianPiSigma/NbeSemVar.v` | written | Abel, habilitation thesis, §4.4 (pp. 46–47) |
| `CartesianPiSigma/NbeSubst.v` | written | LogRel-Coq's `Validity/Validity.v` at the pinned commit (`eqSubst`); Abel, habilitation thesis, §4.4 (p. 46) |
| `CartesianPiSigma/NbeNeIf.v` | written | Abel, habilitation thesis, §3.7 (p. 32), §4.5 (p. 47); C1c's `Evaluation.v` |
| `CartesianPiSigma/IfReadings.v` | written | C1c's `Evaluation.v` (`vif`); C1b's `ReadingLaws.v` (`rif_cases`); split from C1c's `NbeNeIf.v` and `GluingIf.v` |
| `CartesianPiSigma/NbeSemMotive.v` | written | Abel, habilitation thesis, §4.4 (p. 46); C1c's `NbeSubst.v` |
| `CartesianPiSigma/NbeSemIfStage.v` | written | Abel, habilitation thesis, §3.7 (p. 32), §4.5 (p. 47) |
| `CartesianPiSigma/NbeSemIf.v` | written | Abel, habilitation thesis, §3.7 (p. 32), §4.5 (p. 47) |
| `CartesianPiSigma/NbeBeta.v` | written | Abel, habilitation thesis, §3.2 (p. 21); C1c's `EvalStage.v` |
| `CartesianPiSigma/NbeSemPi.v` | written | Abel, habilitation thesis, end of §4.4 (p. 47) |
| `CartesianPiSigma/NbeSemSigma.v` | written | Abel, habilitation thesis, end of §4.4 (p. 47) |
| `CartesianPiSigma/NbeSemPath.v` | written | Abel, habilitation thesis, end of §4.4 (p. 47) |
| `CartesianPiSigma/NbePlam.v` | written | C1c's `NbeBeta.v` |
| `CartesianPiSigma/NbeSemPathLam.v` | written | Abel, habilitation thesis, end of §4.4 (p. 47) |
| `CartesianPiSigma/NbeSplit.v` | written | C1c's `NbeNeIf.v` and `NbeGlue.v` |
| `CartesianPiSigma/NbeSemSplit.v` | written | Abel, habilitation thesis, end of §4.4 (p. 47); C1b's `NbeSemCof.v` |
| `CartesianPiSigma/NbeComStage.v` | written | C1b's `NbeComNatural.v` and `VcomNatural.v`; Huber, arXiv 1607.04156v2, p. 23 (faces, before Remark 4.18) |
| `CartesianPiSigma/NbeComRead.v` | written | C1b's `VcomNatural.v` |
| `CartesianPiSigma/NbeComBool.v` | written | C1b's `NbeComNatural.v` |
| `CartesianPiSigma/NbeSemComPrem.v` | written | C1b's `NbeSemCom.v` (`sem_com_premises`) and `NbeComEq.v` (`vcom_cof`) |
| `CartesianPiSigma/NbeSemComBool.v` | written | C1b's `NbeSemCom.v` |
| `CartesianPiSigma/NbeSemCom.v` | written | C1b's `NbeSemCom.v`, at every line; Huber, arXiv 1607.04156v2, Theorem 4.19, p. 23: (1)'s first conclusion, (2) and (3), in the completeness model, from any `r` to any `r'`; `E_com_refl` not in the paper |
| `CartesianPiSigma/NbeSemComTypes.v` | written | Angiuli et al., MSCS 2021, §2.8 (p. 445), §2.9 (p. 446), §2.10 (pp. 446–447) |
| `CartesianPiSigma/NbeKan.v` | written | C1c's `OpenKan.v` (`kan_comp`) |
| `CartesianPiSigma/NbeKanPathLaws.v` | written | for `NbeKanPath.v`, which follows C1c's `OpenKanPath.v` (`kan_comp_path`) |
| `CartesianPiSigma/NbeKanPath.v` | written | C1c's `OpenKanPath.v` (`kan_comp_path`); Huber, arXiv 1607.04156v2, Theorem 4.19, p. 23, case Pa-C, p. 26: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianPiSigma/NbeKanLine.v` | written | C1c's `OpenKan.v` (`kan_comp`), by induction on the type; Huber, arXiv 1607.04156v2, Theorem 4.19, p. 23: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianPiSigma/NbeKanLinePi.v` | written | C1c's `OpenKan.v` (`kan_comp`), its case at Π; Huber, arXiv 1607.04156v2, Theorem 4.19, p. 23, case Pi-C, p. 25: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianPiSigma/NbeKanLineAll.v` | written | C1c's `OpenKan.v` (`kan_comp`), by induction on the size of the type; Huber, arXiv 1607.04156v2, Theorem 4.19, p. 23: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianPiSigma/NbeKanFill.v` | written | C1c's `OpenKanSigma.v` (`ocomp_fill`); Huber, arXiv 1607.04156v2, Theorem 4.19 (1), filling, (14) (pp. 23–24), in the completeness model; filling here a composition to a fresh dimension, not along a connection |
| `CartesianPiSigma/NbeKanSigmaLaws.v` | written | for `NbeKanSigma.v`, which follows C1c's `OpenKanSigma.v` (`kan_comp_sigma`) |
| `CartesianPiSigma/NbeKanSigma.v` | written | C1c's `OpenKanSigma.v` (`kan_comp_sigma`); Huber, arXiv 1607.04156v2, Theorem 4.19, case Si-C, pp. 25–26: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianPiSigma/NbeKanPiLaws.v` | written | for the case of Π of the Kan predicate, after C1c's `OpenKanPi.v` (`kan_comp_pi`); Huber, arXiv 1607.04156v2, Theorem 4.19, case Pi-C, p. 25: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianPiSigma/NbeKanPiBody.v` | written | C1c's `OpenKanPi.v` (`kan_comp_pi`), the body of `com_pi`; Huber, arXiv 1607.04156v2, Theorem 4.19, case Pi-C, p. 25: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianPiSigma/NbeKanPi.v` | written | C1c's `OpenKanPi.v` (`kan_comp_pi`); Huber, arXiv 1607.04156v2, Theorem 4.19, case Pi-C, p. 25: its (2), (3) and (1)'s first conclusion, in the completeness model, from any `r` to any `r'` |
| `CartesianPiSigma/NbeValidSubst.v` | written | the validity of substitutions of LogRel-Coq's logical relation (Adjedj et al., CPP 2024), as C1c's `NbeSubst.v` reads it |
| `CartesianPiSigma/NbeValid.v` | written | C1c's `NbeSemForm.v`, its rules lifted to every substitution of dimensions as `DimStability.v`'s `judg_dsubst` lifts the typing rules |
| `CartesianPiSigma/NbeFundMotive.v` | written | C1c's motives of the fundamental lemma, after C1b's `NbeFundamental.v` (`split_coh`, `com_coh`); Hu, Jang and Pientka, JFP 2023, §6.4, Theorem 6.7, p. 29, published version |
| `CartesianPiSigma/NbeFundamental.v` | written | C1b's `NbeFundamental.v` (`nbe_fundamental`); Hu, Jang and Pientka, JFP 2023, §6.4, Theorem 6.7, p. 29, published version |
| `CartesianPiSigma/NbeCompleteness.v` | written | C1b's `NbeCompleteness.v` (`nbe_complete`, `nbe_complete_ty`); Hu, Jang and Pientka, JFP 2023, §6.4, Theorem 6.8, p. 29, published version |
| `CartesianPiSigma/RowConsistency.v` | written | The reuse pilot's rows (`docs/experiments/cubical-reuse.md`, "Variant (b)"): the row of `RowTyping.v` with C1c's booleans, normalization function, completeness theorem and its computations, for `LibCubical/ConsistencyRow.v` |
| `CartesianPiSigma/ConsistencyNbe.v` | written | for the experiment "Consistency from Dec, on C1c" (`docs/experiments/consistency-from-dec.md`), from C1c's `NbeCompleteness.v` (`nbe_complete`); since 2026-11-13 its proof is `LibCubical/ConsistencyRow.v`'s `Make` at C1c's row of consistency |
| `CartesianPiSigma/Gluing.v` | written | C1b's `Gluing.v` (`glue`, `glue_dsubst`), with the clauses at Π and Σ of `OpenComputability.v`; Hu, Jang and Pientka, JFP 2023, §7.1–7.2, from p. 30, published version; differing from the paper's model in being partial over a fuel, by recursion on shapes, with a type taken by its head where the paper asks it judgmentally equal to a type former, and Kripke over renamings and, at an argument, substitutions of dimensions, where the paper's is over restricted weakenings |
| `CartesianPiSigma/GluingConv.v` | written | C1b's `Gluing.v` (`glue_tm_eq`, `glue_conv`), as `OpenConversion.v` extends C1b's; Hu, Jang and Pientka, JFP 2023, §7.2, from p. 30, published version |
| `CartesianPiSigma/GluingRenaming.v` | written | C1b's `GluingRenaming.v` (`rglue_ren`, `glue_ren`); Hu, Jang and Pientka, JFP 2023, §7.3.1, p. 33, published version |
| `CartesianPiSigma/GluingTypes.v` | written | C1b's `GluingReflection.v` (`rglue_ty`, `glue_ty`, `glue_ty_dsubst`), with closures of semantic types; Hu, Jang and Pientka, JFP 2023, §7.2, from p. 30, published version |
| `CartesianPiSigma/GluingReflection.v` | written | C1b's `GluingReflection.v` (`rglue_reflect`, `glue_reflect`, `glue_reify`), and the reification of types (`glue_reify_ty`), as C1b's `glue_ty_reify`; Hu, Jang and Pientka, JFP 2023, §7.3.2, Theorem 7.2, p. 34, published version |
| `CartesianPiSigma/GluingEnv.v` | written | C1b's `GluingSemantic.v` (`glue_env`); Hu, Jang and Pientka, JFP 2023, §7.4, Definition 7.4, pp. 35–36, published version; environments regular, not in NbE's model; split from C1c's `GluingSemantic.v` |
| `CartesianPiSigma/GluingSemantic.v` | written | C1b's `GluingSemantic.v` (`glued_wf_ty`, `glued_has_ty`, the rules of variables, booleans and conversion); Hu, Jang and Pientka, JFP 2023, §7.4, Definition 7.5, p. 36, published version |
| `CartesianPiSigma/GluingPiSigma.v` | written | the rules of Π and Σ in `GluingSemantic.v`'s judgments; Hu, Jang and Pientka, JFP 2023, §7.4, Definition 7.5, p. 36, published version, with `Gluing.v`'s clauses at Π and Σ |
| `CartesianPiSigma/GluingPaths.v` | written | C1b's `GluingPaths.v` (`glued_W_path`, `glued_T_plam`, `glued_T_papp`); Hu, Jang and Pientka, JFP 2023, §7.4, Definition 7.5, p. 36, published version |
| `CartesianPiSigma/GluingCof.v` | written | C1b's `GluingCof.v` (`glued_T_abort`, `glued_T_split`); Hu, Jang and Pientka, JFP 2023, §7.4, Definition 7.5, p. 36, published version; only the branch decided at the identity stage is read |
| `CartesianPiSigma/GluingIf.v` | written | C1b's `GluingIf.v` (`glued_T_if`); Hu, Jang and Pientka, JFP 2023, §7.4, Definition 7.5, p. 36, published version; the scrutinee's reading is normal by the gluing at `bool` |
| `CartesianPiSigma/ComFaces.v` | written | C1b's `GluingComBool.v` (`tm_eq_faces`, `tm_eq_rsys`, now in C1b's `ComFaces.v`), the lemmas that mention no gluing, with `rsys` partial |
| `CartesianPiSigma/GluingComBool.v` | written | C1b's `GluingComBool.v` (`tube_face`, `rglue_com_bool`) and `GluingSemCom.v` (`glued_T_com`, at the line `bool`); Hu, Jang and Pientka, JFP 2023, §7.5, Theorem 7.4, p. 36, published version; the stuck `com` may be out of fuel |
| `CartesianPiSigma/GluingSim.v` | written | the gluing under `Similarity.v`'s `rsim`, and the glued judgments of terms under substitution of dimensions and renaming, by `EvalSimilar.v`'s `eval_dsubst_sim` and `eval_ren_sim`; Hu, Jang and Pientka, JFP 2023, §7.5, Theorem 7.4, p. 36, published version |
| `CartesianPiSigma/GluingValid.v` | written | C1c's `NbeKanLine.v` (`ckv`), stated for the glued judgments at syntactic substitutions, with `OpenComputability.v`'s Kripke quantification; Hu, Jang and Pientka, JFP 2023, §7.5, Theorem 7.4, p. 36, published version |
| `CartesianPiSigma/GluingComPath.v` | written | C1b's `GluingCom.v` (`rglue_com`, its case at path types), stated on the glued judgments with the rule at the inner line as a premise; Hu, Jang and Pientka, JFP 2023, §7.5, Theorem 7.4, p. 36, published version |
| `CartesianPiSigma/GluingComSigma.v` | written | C1c's `NbeKanSigma.v` (the case of Σ types), stated on the glued judgments with the rules at the first line, the filler's line and the second line's instances as premises; Hu, Jang and Pientka, JFP 2023, §7.5, Theorem 7.4, p. 36, published version |
| `CartesianPiSigma/GluingComPi.v` | written | C1c's `NbeKanPi.v` (the case of Π types), stated on the glued judgments with the rules at the weakened domain, the coercion filler's line and the family's instances as premises; Hu, Jang and Pientka, JFP 2023, §7.5, Theorem 7.4, p. 36, published version |
| `CartesianPiSigma/GluingCom.v` | written | C1b's `GluingCom.v` (`rglue_com`, by induction on the line) and C1c's `NbeKanLineAll.v` (induction on the size of the line), stated on the glued judgments at every valid line; Hu, Jang and Pientka, JFP 2023, §7.5, Theorem 7.4, p. 36, published version |
| `CartesianPiSigma/GluingSubst.v` | written | C1c's `OpenSubst.v` (`osub`, computable substitutions), stated for the glued judgments with substitutions of dimensions; Hu, Jang and Pientka, JFP 2023, §7.5, Theorem 7.4, p. 36, published version |
| `CartesianPiSigma/GluingFundamental.v` | written | C1b's `GluingFundamental.v` (`glue_fundamental`) and C1c's `OpenFundamental.v` (motives at every computable substitution), with the type's validity (`gkv`) in the motive; Hu, Jang and Pientka, JFP 2023, §7.5, Theorem 7.4, p. 36, published version |
| `CartesianPiSigma/SyntaxDec.v` | written | C1b's `SyntaxDec.v` |
| `CartesianPiSigma/Decision.v` | written | C1b's `Decision.v` and `GluingFundamental.v` (`glue_env_env`), with a search for a sufficient fuel; Hu, Jang and Pientka, JFP 2023, §7.5, Theorem 7.5, p. 36, published version; Sterling and Angiuli, LICS 2021, arXiv 2101.11479v2, Corollary 47, p. 12 |
| `CartesianPiSigma/FaceDecision.v` | written | C1b's `FaceDecision.v`, each face tested by equality at its instance; Sterling and Angiuli, LICS 2021, arXiv 2101.11479v2, Remark 48, p. 12; Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23) |
| `CartesianPiSigma/Inversion.v` | written | C1b's `Inversion.v`, with the rules of Π and Σ; the families of equal Π and Σ types under the binder, from C1c's `Injectivity.v`; Angiuli et al., MSCS 2021, §§2.4–2.10 and 2.13 |
| `CartesianPiSigma/CheckerCases.v` | written | C1b's `Checker.v`, `CheckerSound.v` and `CheckerComplete.v`, as a decider carrying its typings; Angiuli et al., MSCS 2021, §§2.4–2.10 and 2.13 |
| `CartesianPiSigma/CheckerRules.v` | written | C1b's `Checker.v`, `CheckerSound.v` and `CheckerComplete.v`, as a decider carrying its typings; Angiuli et al., MSCS 2021, §§2.4–2.10 and 2.13 |
| `CartesianPiSigma/Checker.v` | written | C1b's `Checker.v`, `CheckerSound.v` and `CheckerComplete.v`, as a decider carrying its typings; Angiuli et al., MSCS 2021, §§2.4–2.10 and 2.13 |
| `CartesianPiSigma/CheckerDecision.v` | written | C1b's `CheckerDecision.v`; Angiuli et al., MSCS 2021, §§2.4–2.10 and 2.13 |

1. C1b's departures; and a rule with a premise in a context extended
   by `A` also asks that `A` be a type, and pairing that the family of
   the Σ type be one, as LogRel-Coq's rules do, which the paper
   presupposes.
2. C1b's departures from Huber's reduction, and a β-rule of the second
   projection that also takes the typing of its redex.
3. A model for consistency: closed terms, related by an untyped
   reduction at the points 0 and 1 only, where every cofibration holds
   or fails and `com` in `bool` is its base; Σ relates second
   projections at every term equal to the first projection of the
   left side.
   Validity follows Huber's Definition 4.1 over valuations into the
   two points and pairs of related closing substitutions; a typed
   `com` or system also records the agreement of its parts, as C1b's
   `Consistency.v` does.
