# Source ledger: LibCubical

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## LibCubical

The shared cubical library (owner request of 2026-10-22): what the
cubical rows of map section 7 restate from each other, made generic
over the terms. Each lemma takes a row's operations and the
laws its inductions prove as arguments, and a row takes it at its own
operations, so that it keeps the row's statement. Written here; the
laws and their proofs are those the rows had written, following Angiuli,
Brunerie, Coquand, Harper, Hou (Favonia) and Licata, "Syntax and models
of Cartesian cubical type theory" (MSCS 31, 2021, published version).
No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `LibCubical/TermSubst.v` | written | The laws of term substitution derived from the inductions of C1c's to C4's `SubstLaws.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.6 (p. 441); σ-calculus of Abadi et al. |
| `LibCubical/DimSubst.v` | written | The laws of dimension substitution and renaming derived from the inductions of C1c's to C4's `SyntaxLaws.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.3 (p. 436); σ-calculus of Abadi et al. |
| `LibCubical/Contexts.v` | written | The laws of C1c's to C4's `ContextLaws.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.6 (p. 441) |
| `LibCubical/UnifierInst.v` | written | The judgments at an instance by a unifier of C1c's to C4's `CtxConv.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.5 (pp. 440–441); `ty_eq_unifier_le` and `tm_eq_unifier_le`, written here for C4's `InjectivityGlue.v`, take them to equalities under hypotheses |
| `LibCubical/KanSystems.v` | written | The typing of systems that join a path to its endpoints of C1b's to C4's `KanSystems.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.10 (p. 447) |
| `LibCubical/KanTyping.v` | written | The premises of the Kan operation and the typing of the tube of the Kan equation of path types of C1b's to C4's `KanTyping.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.10 (p. 447) |
| `LibCubical/KanConv.v` | written | The premises of the Kan operation along an equal line, of C3's `GluingComAtGlue.v` and C4's `GluingKan.v`, moved from them on 2026-11-06; Angiuli et al., MSCS 2021, §2.10 (p. 447) |
| `LibCubical/FillTyping.v` | written | Filling and coercion of C1c's to C4's `FillTyping.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.7 (pp. 442 and 444) |
| `LibCubical/ComPathTyping.v` | written | The typing of the right side of the Kan equation of path types of C1c's to C4's `ComPathTyping.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.10 (p. 447) |
| `LibCubical/ComPiSigmaTyping.v` | written | The typing of the right sides of the Kan equations of Σ and Π types of C1c's to C4's `ComPiSigmaTyping.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.7 (p. 442), §2.8 (p. 445), §2.9 (p. 446) |
| `LibCubical/EquivTyping.v` | written | The equal types of equivalences of C2's to C4's `EquivTyping.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443) |
| `LibCubical/FiberTyping.v` | written | The typing of the parts of the Kan equation of Glue types that do not compose in a Glue type, of C2's to C4's `FiberTyping.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443), §2.11 (p. 448), which type `contr_extend_partial` and `glue_to_fiber` without a derivation |
| `LibCubical/IdentitySquare.v` | written | The typing of the square of the contraction of the fibers of the identity of any type, of C4's and C5's `IdentitySquare.v`, moved from them on 2026-11-08; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443); C3's `IdentityFibers.v` |
| `LibCubical/IdentityTyping.v` | written | The typing of the centre and contraction of each homotopy fiber of the identity, of C4's and C5's `IdentityTyping.v`, moved from them on 2026-11-08; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443); C3's `IdentityFibers.v` |
| `LibCubical/IdentityEquivTyping.v` | written | The typing of the identity equivalence of any type, of C4's and C5's `IdentityEquivTyping.v`, moved from them on 2026-11-08; Angiuli et al., MSCS 2021, §2.7 (pp. 442–443); C3's `IdentityEquiv.v` |
| `LibCubical/IsEquivTyping.v` | written | The typing of `is_equiv` of C4's and C5's `IsEquivTyping.v`, moved from them on 2026-11-08; Angiuli et al., MSCS 2021, §2.7 (p. 443) |
| `LibCubical/CircleTyping.v` | written | The right sides of the circle's equations of C3's, C4's and C5's `CircleTyping.v`, moved from them on 2026-11-08; Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2 (p. 4), Fig. 11 (p. 21), the model's equation on `fhcom`; C2's `ComPiSigmaTyping.v` |
| `LibCubical/ComUTyping.v` | written | The typing of `com_u` of C4's and C5's `ComUTyping.v`, moved from them on 2026-11-08; Angiuli et al., MSCS 2021, §2.12 (p. 450) |
| `LibCubical/GlueTyping.v` | written | The typing of the function of an equivalence and of Glue on an equivalent cofibration, of C2's to C4's `GlueTyping.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.11, the rules of Glue types (p. 447) |
| `LibCubical/WeakGlueTyping.v` | written | The typing of weak glue, of C2's to C4's `WeakGlueTyping.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.11 (p. 448) |
| `LibCubical/ComGlueTyping.v` | written | The typing of the right side of the Kan equation of Glue types, of C2's to C4's `ComGlueTyping.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.7 (p. 443), §2.11 (pp. 448–449), which derive no typing of the equation's right side |
| `LibCubical/OpenSubst.v` | written | The computable substitutions of C1c's to C3's `OpenSubst.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, §4, before Theorem 4.3 (pp. 16–17) |
| `LibCubical/OpenInstances.v` | written | Instances and computable substitutions under binders, the premises of `com` at an instance and computable families, of C1c's to C3's `OpenInstances.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, Remark 4.2 (5) (p. 17) |
| `LibCubical/OpenIntro.v` | written | The computability of pairs and of abstractions of a dimension of C1c's to C3's `OpenIntro.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, §3, Case Si-C (p. 7) and Case Pa-C (p. 8) |
| `LibCubical/OpenTypeEq.v` | written | The formation of Π and Σ types and their equality in the fundamental lemma of open terms, of C2's and C3's `OpenTypeEq.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17) and its proof (p. 28) |
| `LibCubical/OpenTypeEqPath.v` | written | The formation of path types and their equality in the fundamental lemma of open terms, of C2's and C3's `OpenTypeEqGlue.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17) and its proof (p. 28), Remark 4.2 (5) (p. 17) |
| `LibCubical/OpenTypeEqGlue.v` | written | The formation of Glue types and their equality in the fundamental lemma of open terms, of C2's and C3's `OpenTypeEqGlue.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17) and its proof (p. 28), Remark 4.2 (5) (p. 17) |
| `LibCubical/OpenGlue.v` | written | The laws of open computability at Glue types and of the annotations of `unglue`, of C2's and C3's `OpenGlue.v`, moved from them on 2026-11-04; Huber, arXiv 1607.04156v2, §3, Case Gl-C (p. 8), rule Gl-E (p. 7), differing in annotations of `unglue` judgmentally equal with cofibrations entailing each other, where Case Gl-C's are forced equal at one, and in equalities of Glue types with two cofibrations and partial types equal, where Gl-E has one and asks the Glue types equal |
| `LibCubical/OpenGlueRules.v` | written | The computability of `unglue` and `glue` for open terms, of C2's and C3's `OpenGlueRules.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, Lemma 4.16 (3) and (5) (pp. 21–22) |
| `LibCubical/OpenKanPath.v` | written | The computability of the Kan operation at path types for open terms, given it at smaller types, of C1c's to C3's `OpenKanPath.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, Theorem 4.19 (1) (p. 23) |
| `LibCubical/OpenKanSigma.v` | written | The computability of filling and of the Kan operation at Σ types for open terms, given it at the types no larger than either component, of C2's and C3's `OpenKanSigma.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.8 (p. 445); Huber, arXiv 1607.04156v2, Theorem 4.19 (1), filling (p. 23) and case Si-C (pp. 25–26) |
| `LibCubical/OpenKanPi.v` | written | The computability of coercion and of the Kan operation at Π types for open terms, given it at smaller types, of C1c's to C3's `OpenKanPi.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.9 (p. 446); Huber, arXiv 1607.04156v2, Theorem 4.19 (1), case Pi-C (p. 25) |
| `LibCubical/OpenTerms.v` | written | The term clause of the fundamental lemma of open terms for the formation of path types, variables, conversion, equality of terms and systems, of C2's and C3's `OpenTerms.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17) and Remark 4.2 (5) (p. 17), unary where Definition 4.1 (p. 16) takes pairs of substitutions |
| `LibCubical/OpenTermsBool.v` | written | The term clause of the fundamental lemma of open terms for booleans and `if`, of C2's and C3's `OpenTerms.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17) and Remark 4.2 (5) (p. 17), unary where Definition 4.1 (p. 16) takes pairs of substitutions |
| `LibCubical/OpenTermsPiSigma.v` | written | The term clause of the fundamental lemma of open terms for λ, application, pairs and the projections, of C2's and C3's `OpenTermsPiSigma.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), unary where Definition 4.1 (p. 16) takes pairs of substitutions |
| `LibCubical/OpenTermsPathCom.v` | written | The term clause of the fundamental lemma of open terms for abstractions of a dimension, their application and `com`, of C2's and C3's `OpenTermsPiSigma.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17), unary where Definition 4.1 (p. 16) takes pairs of substitutions |
| `LibCubical/OpenTermsGlue.v` | written | The term clause of the fundamental lemma of open terms for the rules of Glue types, of C2's and C3's `OpenTermsGlue.v`, moved from them on 2026-11-02; Huber, arXiv 1607.04156v2, Theorem 4.3 (p. 17) |
| `LibCubical/OpenFiber.v` | written | The computability of the fiber type, of `com` in it and of `glue_to_fiber`, of C2's and C3's `OpenFiber.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.7 (p. 443), §2.11 (p. 448); Huber, arXiv 1607.04156v2, §3 (pp. 7–8) |
| `LibCubical/OpenContr.v` | written | The computability of systems, contractions, an equivalence's contraction and `contr_extend`, of C2's and C3's `OpenFiber.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.7 (p. 442); Huber, arXiv 1607.04156v2, §3 (pp. 7–8) |
| `LibCubical/OpenWeakGlue.v` | written | The computability of `unglue` and of paths on a weakened line and of `wglue`, of C2's and C3's `OpenWeakGlue.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.11 (p. 448); Huber, arXiv 1607.04156v2, §3 |
| `LibCubical/OpenIcomGlue.v` | written | The computability of the incoherent composition `icom_glue`, of C2's and C3's `OpenWeakGlue.v`, moved from them on 2026-11-02; Angiuli et al., MSCS 2021, §2.11 (p. 449); Huber, arXiv 1607.04156v2, §3 |
| `LibCubical/OpenKanGlue.v` | written | The computability of the Kan operation at Glue types for open terms, of C2's and C3's `OpenKanGlue.v` but `ocomp_com`, moved from them on 2026-11-04; Angiuli et al., MSCS 31 (2021), §2.7 (p. 443), §2.11 (p. 449); Huber, arXiv 1607.04156v2, §3 |
