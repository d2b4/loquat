# Source ledger: CartesianPaths

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## CartesianPaths

C1b, C1a with path types and Kan composition over booleans, the second
sub-row of C1 in map section 7. Written here, following Angiuli,
Brunerie, Coquand, Harper, Hou (Favonia) and Licata, "Syntax and
models of Cartesian cubical type theory" (MSCS 31, 2021, published
version), and for its reduction Huber, "Canonicity for Cubical Type
Theory" (arXiv 1607.04156v2). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `CartesianPaths/Syntax.v` | written | Angiuli et al., MSCS 2021, §2.4 (p. 440), §2.7 (pp. 442, 444), §2.10 (p. 446), §2.13 (p. 451); σ-calculus operations (Abadi et al., JFP 1991, authors' version, §3.1, pp. 10–11) |
| `CartesianPaths/Typing.v` | written | Angiuli et al., MSCS 2021, §§2.4–2.7 (pp. 440–442), §2.10 (pp. 446–447), §2.13 (p. 451); at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it [1] |
| `CartesianPaths/Examples.v` | written | Angiuli et al., MSCS 2021, §§2.4–2.7, 2.10 and 2.13 |
| `CartesianPaths/SyntaxLaws.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there); the laws derived from its inductions are `LibCubical/DimSubst.v`'s since 2026-11-02 |
| `CartesianPaths/SyntaxDimLaws.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6, weakening and exchange (p. 441), whose renamings between contexts its laws serve; the laws C1b and C1b-SNe each stated, and `Checker.v`'s lookup of variables; σ-calculus |
| `CartesianPaths/SubstLaws.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus (Abadi et al., JFP 1991, authors' version: rule Clos, §3.1, p. 11; rule Id, §3.2, p. 17; derived laws, pp. 17–18; the file's two-sort and pointwise laws have no counterpart there) |
| `CartesianPaths/Induction.v` | written | The judgments of `Typing.v`; Angiuli et al., MSCS 2021, §2.10 (p. 447) |
| `CartesianPaths/CofStability.v` | written | Angiuli et al., MSCS 2021, §2.4 (p. 439) |
| `CartesianPaths/DimStability.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `CartesianPaths/Renaming.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441) |
| `CartesianPaths/Substitution.v` | written | Angiuli et al., MSCS 2021, §2.6 (p. 441) |
| `CartesianPaths/Reduction.v` | written | Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §2 (pp. 2–4), its path types dependent over the dimension, where Huber's `Path` is not |
| `CartesianPaths/SubjectReduction.v` | written | Huber, arXiv 1607.04156v2, §2 (p. 2) |
| `CartesianPaths/Model.v` | written | The rules of `Typing.v`; C1a's `Semantics.v` |
| `CartesianPaths/ModelLaws.v` | written | `Model.v`; rule Clos of the σ-calculus (Abadi et al., JFP 1991, authors' version, §3.1, p. 11) read in the model; the file's two-sort and pointwise laws have no counterpart there |
| `CartesianPaths/ModelFacts.v` | written | `Model.v`; C1a's `Semantics.v` |
| `CartesianPaths/Consistency.v` | written | The rules of `Typing.v`; C1a's `Semantics.v` |
| `CartesianPaths/DimConv.v` | written | Angiuli et al., MSCS 2021, §2.3 (pp. 436–437), §2.4 (pp. 439–440); Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23) |
| `CartesianPaths/Restriction.v` | written | Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23); C1a's `Decision.v`, `Normal.v`, `Unify.v` |
| `CartesianPaths/Injectivity.v` | written | Huber, arXiv 1607.04156v2, §3, rule Pa-E (p. 7), with its lines compared under the dimension where the paper's `Path` has one type; the rules of `Typing.v` |
| `CartesianPaths/Computability.v` | written | Huber, arXiv 1607.04156v2, §3 (pp. 5–13), Lemmas 3.6 (3), 3.8 (1)(a) and 3.11 (pp. 10, 13), with paths over a line and no typing or endpoints asked at a path type; forced equality as judgmental equality |
| `CartesianPaths/KanSystems.v` | written | Angiuli et al., MSCS 2021, §2.10 (p. 447); the rules of `Typing.v`; its proofs are `LibCubical/KanSystems.v`'s since 2026-11-02; at p. 447 the paper's faces `_.a0` and `_.a1` bind `z` here, as `a0` and `a1` may depend on it |
| `CartesianPaths/KanTyping.v` | written | Angiuli et al., MSCS 2021, §2.10 (p. 447); its proofs are `LibCubical/KanTyping.v`'s since 2026-11-02; the paper's convention (§2.5, p. 441) types both sides of the equation, `Typing.v`'s rule its left side only |
| `CartesianPaths/ComPathTyping.v` | written | Angiuli et al., MSCS 2021, §2.10 (p. 447); the parts of `com_path` at a dimension moved from `GluingCom.v`; the proofs of its two theorems are `LibCubical/ComPathTyping.v`'s since 2026-11-02 |
| `CartesianPaths/KanComputability.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), its first conclusion only, from any `r` to any `r'`, §3 (p. 6) |
| `CartesianPaths/Functionality.v` | written | Angiuli et al., MSCS 2021, §2.5, the functionality principles (p. 441), for every variable at once, and §2.6 (p. 441); Huber, arXiv 1607.04156v2, Lemma 4.10 (p. 19) |
| `CartesianPaths/Fundamental.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), Lemma 4.10 (p. 19), Theorem 4.19 (1) (p. 23), §3 (pp. 6 and 8) |
| `CartesianPaths/Canonicity.v` | written | Huber, arXiv 1607.04156v2, Corollaries 4.21 and 4.22 (p. 29), with `bool` for `N` |
| `CartesianPaths/NormalForms.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 6 (p. 9), Appendix C, Fig. 12 (p. 22), whose `fhcom` holds one family of normal forms on `i = r ∨ φ`, here a normal base and a system as tube; CartesianPaths_SNe's NormalForms.v |
| `CartesianPaths/DimLaws.v` | written | Angiuli et al., MSCS 2021, §2.3 (p. 436); CartesianPaths_SNe's Stability.v |
| `CartesianPaths/OpenComputability.v` | written | Huber, arXiv 1607.04156v2, §3 (pp. 5–13), Lemmas 3.8 (1)(a) and 3.11 (pp. 10, 13), under judgmental equality of types; CartesianPaths_SNe's Computability.v |
| `CartesianPaths/Reflection.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Fig. 6 (p. 9), Construction 39 (p. 12); CartesianPaths_SNe's Reflection.v |
| `CartesianPaths/CtxConv.v` | written | Angiuli et al., MSCS 2021, §2.4, equality reflection (p. 439); its proofs are `LibCubical/UnifierInst.v`'s since 2026-11-02 |
| `CartesianPaths/NormalSystems.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Appendix C, Fig. 12 (p. 22); Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23) |
| `CartesianPaths/OpenKan.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23), its first conclusion only, from any `r` to any `r'`; Sterling and Angiuli, arXiv 2101.11479v2, Appendix C, Fig. 12 (p. 22) |
| `CartesianPaths/OpenSubst.v` | written | Huber, arXiv 1607.04156v2, §4, Definition 4.1 (p. 16), over single substitutions where it takes pairs |
| `CartesianPaths/OpenIf.v` | written | Huber, arXiv 1607.04156v2, Lemma 4.10 (p. 19); CartesianPaths_SNe's Normalization.v |
| `CartesianPaths/OpenFundamental.v` | written | Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), unary where Definition 4.1 (p. 16) takes pairs of substitutions, §3 (pp. 6 and 8) |
| `CartesianPaths/Normalization.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, §V, Theorems 41 and 42, Construction 39 (p. 12), the existence of an equal normal form only; CartesianPaths_SNe's Normalization.v |
| `CartesianPaths/NormalTrees.v` | written | Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23) |
| `CartesianPaths/Domain.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §5; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 6 (p. 9); first written in CartesianPaths_SNe's Evaluation.v, and shared with it |
| `CartesianPaths/Evaluation.v` | written | CartesianPaths_SNe's Evaluation.v; Kan composition at path types by `com_path` (Angiuli et al., MSCS 2021, §2.10, p. 447) |
| `CartesianPaths/ReadingLaws.v` | written | The domain of `Domain.v`, first written in CartesianPaths_SNe, and shared with it: equality of readings |
| `CartesianPaths/StageLaws.v` | written | The domain of `Domain.v`, first written in CartesianPaths_SNe, and shared with it, with the laws of stages of both systems' EvalLaws.v: values at equal stages, split from `ReadingLaws.v`; the laws of stages alone moved to C1a's `Stages.v` |
| `CartesianPaths/VcomLaws.v` | written | The Kan composition of `Evaluation.v` |
| `CartesianPaths/EvalLaws.v` | written | CartesianPaths_SNe's EvalLaws.v; Hu, Jang and Pientka, JFP 33 (2023), §5.3 (p. 21) |
| `CartesianPaths/EvalSubst.v` | written | CartesianPaths_SNe's EvalLaws.v |
| `CartesianPaths/RenLaws.v` | written | The domain of `Domain.v`, written here |
| `CartesianPaths/EvalRen.v` | written | Written here, for `EvalTmSubst.v` |
| `CartesianPaths/EvalTmSubst.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §5.3 (p. 21), evaluation of explicit substitutions |
| `CartesianPaths/EvalStage.v` | written | CartesianPaths_SNe's Model.v, its lemmas of evaluation at a stage |
| `CartesianPaths/TypedReadings.v` | written | CartesianPaths_SNe's Model.v (Hu, Jang and Pientka, JFP 33 (2023), §6.1, pp. 23–25, and §6.2.5, Theorem 6.6, p. 27), its well-typed readings, extended with renaming, and shared with it |
| `CartesianPaths/NbeModel.v` | written | CartesianPaths_SNe's Model.v (Hu, Jang and Pientka, JFP 33 (2023), §6.1, pp. 23–25, and §6.2.5, Theorem 6.6, p. 27), with values typed at the stages that satisfy the cofibration hypotheses |
| `CartesianPaths/NbeRules.v` | written | CartesianPaths_SNe's ModelRules.v (Hu, Jang and Pientka, JFP 33 (2023), §6.4, Definition 6.3, p. 28), at the stages that satisfy the hypotheses; splits read by C1a's decision of entailment |
| `CartesianPaths/NbeNatural.v` | written | NbeModel.v and NbeRules.v, extended by the naturality of values that the dependent `if` needs; no source |
| `CartesianPaths/NbeTypeNatural.v` | written | NbeNatural.v, extended to the readings of types, reflected neutrals and the dependent `if`; no source |
| `CartesianPaths/VcomTyping.v` | written | for Evaluation.v's `vcom`: typing, tube, trivial direction, canonical booleans and the tube at a path type, on readings; no source |
| `CartesianPaths/NbeCom.v` | written | NbeRules.v, extended to Kan composition: its typing rule and its equations but congruence and the one for path types; no source |
| `CartesianPaths/NbeComEq.v` | written | NbeCom.v, extended to congruence of composition and its equation at path types; no source |
| `CartesianPaths/VcomNatural.v` | written | VcomTyping.v and NbeTypeNatural.v, extended to naturality of `vcom` on readings; no source |
| `CartesianPaths/NbeComNatural.v` | written | NbeCom.v and VcomNatural.v, extended to naturality of composition in the model; no source |
| `CartesianPaths/NbeEnv.v` | written | NbeModel.v and NbeNatural.v, extended to environments under a further cofibration, a further variable and the stage of a composition's direction; no source |
| `CartesianPaths/NbeSemantic.v` | written | CartesianPaths_SNe's Completeness.v (Hu, Jang and Pientka, JFP 33 (2023), §6.4, Theorem 6.7, p. 29): the semantic judgments under cofibration hypotheses, with values and types natural, and the rules for variables, booleans, conversion and equivalence |
| `CartesianPaths/NbeSemCof.v` | written | NbeSemantic.v, extended to the rules for absurd hypotheses and splits; no source |
| `CartesianPaths/NbeSemPaths.v` | written | CartesianPaths_SNe's Completeness.v (as NbeSemantic.v), its cases for path types, under cofibration hypotheses |
| `CartesianPaths/NbeSemIf.v` | written | CartesianPaths_SNe's Completeness.v (as NbeSemantic.v), its cases for `if`, with the motive read at a variable |
| `CartesianPaths/NbeSemCom.v` | written | NbeCom.v, NbeComEq.v and NbeComNatural.v, read as the rules for composition in the semantic judgments of NbeSemantic.v; no source |
| `CartesianPaths/NbeFundamental.v` | written | CartesianPaths_SNe's Completeness.v (Hu, Jang and Pientka, JFP 33 (2023), §6.4, Theorem 6.7, p. 29): the fundamental lemma, over C1b's rules |
| `CartesianPaths/NbeCompleteness.v` | written | CartesianPaths_SNe's Completeness.v (Hu, Jang and Pientka, JFP 33 (2023), §6.4, Theorem 6.8, p. 29): the environment of reflected variables and completeness |
| `CartesianPaths/Gluing.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.2 (p. 30) and §7.3.2 (Theorem 7.2, p. 34): a Kripke gluing relation over substitutions of dimensions, in the shape of OpenComputability.v, with reification |
| `CartesianPaths/GluingReflection.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.3.2 (Theorem 7.2, its first two items, p. 34): the gluing relation read stage by stage, glued types, reflection of typed terms and reification of types |
| `CartesianPaths/GluingRenaming.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.3.1 (Lemma 7.1, monotonicity, p. 33), in the form of `OpenComputability.v`'s weakening: glued terms and types under renaming of term variables |
| `CartesianPaths/GluingSemantic.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.4 (Definition 7.4, gluing of substitutions and environments, pp. 35–36; Definition 7.5, semantic judgments, p. 36), with the instances of `OpenFundamental.v`: glued substitutions and the semantic judgments of soundness, with the rules for variables, booleans and conversion |
| `CartesianPaths/GluingPaths.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, the fundamental theorem, p. 36), with the cases of `OpenFundamental.v`: the gluing rules of path formation, abstraction and application |
| `CartesianPaths/GluingIf.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, the fundamental theorem, p. 36), with the case analysis of `OpenIf.v`: the gluing rule of `if`, by its scrutinee's value at each stage |
| `CartesianPaths/GluingCof.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, the fundamental theorem, p. 36), with the case analysis of `NbeSemCof.v`: the gluing rules of `abort` and of a split, by the side that holds at the stage |
| `CartesianPaths/ComFaces.v` | written | moved from `GluingComBool.v` (`tm_eq_faces`, `tm_eq_rsys`), which mention no gluing |
| `CartesianPaths/GluingComBool.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, the fundamental theorem, p. 36), with the case analysis of `OpenKan.v`'s `com_bool_nf` and the induction over faces of `NormalSystems.v`'s `sys_build`: the gluing of `com` at `bool`, with a stuck `com`'s tube the system of its readings at the unifiers of its faces |
| `CartesianPaths/GluingCom.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, the fundamental theorem, p. 36), with the case of path types of `OpenKan.v`'s `ocomp_com` and the cases of the tube of its `com_path_tube_ocomp`: the gluing of `com` at every shape, at one stage, by induction on the shape |
| `CartesianPaths/GluingSemCom.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, the fundamental theorem, p. 36), with the premises of `NbeSemCom.v`'s `fund_T_com`: the gluing rule of `com`, from `GluingCom.v`'s `rglue_com` at each stage under the direction of composition |
| `CartesianPaths/GluingFundamental.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.4, the fundamental theorem, p. 36), as `NbeFundamental.v` |
| `CartesianPaths/Decision.v` | written | Hu, Jang and Pientka, JFP 33 (2023), §7.5 (Theorem 7.5, soundness, p. 36); Sterling and Angiuli, arXiv 2101.11479v2, Corollary 47 (p. 12) |
| `CartesianPaths/FaceDecision.v` | written | Sterling and Angiuli, arXiv 2101.11479v2, Remark 48 (p. 12); Huber, arXiv 1607.04156v2, Remark 4.18 (p. 23) |
| `CartesianPaths/Inversion.v` | written | the rules of `Typing.v`, which follow Angiuli et al., MSCS 31 (2021), §§2.4–2.7, 2.10 and 2.13 |
| `CartesianPaths/TypeSplit.v` | written | Angiuli et al., MSCS 31 (2021), §2.4 (systems, p. 440) |
| `CartesianPaths/SplitCheck.v` | written | Angiuli et al., MSCS 31 (2021), §2.4 (systems, p. 440); for `Checker.v` |
| `CartesianPaths/Checker.v` | written | the rules of `Typing.v`, which follow Angiuli et al., MSCS 31 (2021), §§2.4–2.7, 2.10 and 2.13 |
| `CartesianPaths/CheckerSound.v` | written | the rules of `Typing.v`, which follow Angiuli et al., MSCS 31 (2021), §§2.4–2.7, 2.10 and 2.13 |
| `CartesianPaths/CheckerComplete.v` | written | the rules of `Typing.v`, which follow Angiuli et al., MSCS 31 (2021), §§2.4–2.7, 2.10 and 2.13 |
| `CartesianPaths/CheckerDecision.v` | written | the rules of `Typing.v`, which follow Angiuli et al., MSCS 31 (2021), §§2.4–2.7, 2.10 and 2.13 |
| `CartesianPaths/SyntaxDec.v` | written | moved from `CartesianPaths_SNe/Decision.v`; `dim_dec` and `cof_dec` moved to CartesianInterval's `SyntaxDec.v` |

1. Booleans take the paper's second option in §2.13, after Cohen,
   Coquand, Huber and Mörtberg, so that judgmental equality can be
   decidable; types have no systems and no `abort`.
