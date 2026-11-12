# Citation sweep: verdicts

One row per file swept by the citation sweep
([`../plans/citation-sweep.md`](../plans/citation-sweep.md), which
gives the method and the verdicts' meanings): the file, the source and
the version read, the locator, the date, and the verdict.

| File | Source read | Locator | Date | Verdict |
| --- | --- | --- | --- | --- |
| `CartesianGlue/Injectivity.v` | Huber, arXiv 1607.04156v2 | §3, rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: forcing at one cofibration against judgmental equality at two that entail each other, and the premise that the Glue types are forced equal on the cofibration against equal partial types there, now named |
| `CartesianCircle/Injectivity.v` | Huber, arXiv 1607.04156v2 | §3, rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: as C2's |
| `CartesianGlue_Plain/Injectivity.v` | Huber, arXiv 1607.04156v2 | §3, rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: as C2's; it said it read the work "through" C2's file, and its ledger row named no rule |
| `CartesianGlue/TypeDecision.v` | Huber, arXiv 1607.04156v2 | §3, rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: the work was "read through" `Injectivity.v`; the comparison of cofibrations up to mutual entailment now named |
| `CartesianCircle/TypeDecision.v` | Huber, arXiv 1607.04156v2 | §3, rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: as C2's |
| `CartesianGlue/CheckerGlue.v` | Huber, arXiv 1607.04156v2 | §3, rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: the inversion it uses holds under prime hypotheses only, now named, with a pointer to `Injectivity.v`'s differences |
| `CartesianCircle/CheckerGlue.v` | Huber, arXiv 1607.04156v2 | §3, rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: as C2's |
| `CartesianGlue/HypInversion.v` | Huber, arXiv 1607.04156v2 | §3, rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: cited by its ledger row only, "read through" `Injectivity.v`; the row now names the differences and the prime hypotheses |
| `CartesianCircle/HypInversion.v` | Huber, arXiv 1607.04156v2 | §3, rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: as C2's |
| `CartesianGlue/OpenTypes.v` | Huber, arXiv 1607.04156v2 | §3, rule Gl-C (p. 7) | 2026-11-11 | differs, says so: `ocompty_glue` asks [T] computable on the cofibration where Gl-C asks the type of equivalences, and no [φ ≠ 1], both named; Gl-C's premise that the Glue type is forced on [φ] is [T]'s computability there, since a Glue type on its cofibration is [T] |
| `CartesianGlue/Model.v` | Huber, arXiv 1607.04156v2 | §2 (p. 3); §3, rules Gl-C and Gl-E (p. 7), cases Gl-C (p. 8) | 2026-11-11 | differs, reworded: said its equality of Glue types was "as Huber's rule Gl-E asks"; Gl-E's one cofibration, bases equal after every substitution and Glue types equal on the cofibration, against two cofibrations holding together, bases equal at the instance and partial types equal there, now named; the element clause named only the `unglue`s, and now names the cases' terms related on the cofibration and, for one term, the quantification over equivalences; the reduction of §2 matches |
| `CartesianGlue/ModelUnfold.v` | Huber, arXiv 1607.04156v2 | §3, rules Gl-C and Gl-E (p. 7), cases Gl-C (p. 8) | 2026-11-11 | differs, reworded: cited the work "through" `Model.v` with its departures by pointer only, and the case of elements where its relation is also the case of equality; the main departures now named in its header, its row pointing to `Model.v`'s |
| `CartesianGlue/OpenGlue.v` | Huber, arXiv 1607.04156v2 | §3, case Gl-C of elements (p. 8), rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: annotations of `unglue` judgmentally equal with cofibrations entailing each other, against Case Gl-C's equivalences forced equal at one cofibration, and `glue_eq`'s departures from Gl-E, now named |
| `CartesianCircle/OpenGlue.v` | Huber, arXiv 1607.04156v2 | §3, case Gl-C of elements (p. 8), rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: as C2's; it cited the work "through" C2's file |
| `LibCubical/OpenGlue.v` | Huber, arXiv 1607.04156v2 | §3, case Gl-C of elements (p. 8), rule Gl-E (p. 7) | 2026-11-11 | differs, reworded: as C2's |
| `CartesianPiSigma/Gluing.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.1, §7.2, Definition 7.2 (pp. 30–33) | 2026-11-11 | differs, reworded: the type taken by its head where the paper asks it judgmentally equal to a type former, and the argument glued after every substitution of dimensions, now named |
| `CartesianPiSigma/GluingCof.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.5 (p. 36) | 2026-11-11 | differs, says so: through C1b's file, with its departures named |
| `CartesianPiSigma/GluingIf.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.5 (p. 36) | 2026-11-11 | differs, says so: through C1b's file, with its departures named |
| `CartesianPiSigma/GluingPaths.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.5 (p. 36) | 2026-11-11 | differs, says so: through C1b's file, with its departures named |
| `CartesianPiSigma/GluingSemantic.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.5 (p. 36) | 2026-11-11 | differs, says so: through C1b's file, with its departures named |
| `CartesianPiSigma/GluingComPath.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36) | 2026-11-11 | differs, says so: the paper has no Kan operation |
| `CartesianPiSigma/GluingEnv.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.4 (pp. 35–36) | 2026-11-11 | wrong locator, fixed: p. 35 for a definition ending on p. 36; departures named |
| `CartesianGlue/Gluing.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.2, Definition 7.2 (pp. 30–33) | 2026-11-11 | differs, reworded: C1c's departures were by pointer ("stay"), now named |
| `CartesianGlue/GluingComBool.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36) | 2026-11-11 | differs, says so: the paper has no Kan operation |
| `CartesianGlue/GluingComPath.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36) | 2026-11-11 | differs, says so: the paper has no Kan operation |
| `CartesianGlue/GluingComPi.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36) | 2026-11-11 | differs, says so: the paper has no Kan operation |
| `CartesianGlue/GluingComSigma.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36) | 2026-11-11 | differs, says so: the paper has no Kan operation |
| `CartesianGlue/GluingSim.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36); §7.3.1, Lemma 7.1 (p. 33) | 2026-11-11 | differs, reworded: the paper has no dimensions or similarity, now named |
| `CartesianGlue/GluingSubst.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36) | 2026-11-11 | differs, says so: glued substitutions where the paper glues environments |
| `CartesianGlue/GluingValid.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36) | 2026-11-11 | differs, reworded: the paper has no Kan operation and no validity of lines, now named |
| `CartesianGlue/GluingEnv.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.4 (pp. 35–36) | 2026-11-11 | wrong locator, fixed: as C1c's |
| `CartesianGlue_Plain/Gluing.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.2, Definition 7.2 (pp. 30–33) | 2026-11-11 | differs, reworded: through C2's and C1c's, naming only its own departure; C2's now named, and its ledger row cites the paper |
| `CartesianGlue_Plain/GluingEnv.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.4 (pp. 35–36) | 2026-11-11 | wrong locator, fixed: as C1c's; seen in passing, not cited through another file |
| `CartesianCircle/Gluing.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.2, Definition 7.2 (pp. 30–33) | 2026-11-11 | differs, reworded: C2's departures were by pointer ("stay"), now named |
| `CartesianCircle/GluingConv.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.2 (from p. 30) | 2026-11-11 | differs, reworded: as for Gluing.v |
| `CartesianCircle/GluingTypes.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.2, Definition 7.2 (pp. 30–33) | 2026-11-11 | differs, reworded: C1c's departure, a glued type carrying a closure, now named |
| `CartesianCircle/GluingTypeParts.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.2, Definition 7.2 (pp. 30–33) | 2026-11-11 | differs, reworded: what the parts follow in the paper, and the closure, now named |
| `CartesianCircle/GluingCof.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.5 (p. 36) | 2026-11-11 | differs, says so: C1c's departures named |
| `CartesianCircle/GluingPaths.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.5 (p. 36) | 2026-11-11 | differs, says so: C1c's departures named |
| `CartesianCircle/GluingPiSigma.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.5 (p. 36) | 2026-11-11 | differs, says so: C1c's departures named |
| `CartesianCircle/GluingSemantic.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.5 (p. 36) | 2026-11-11 | differs, says so: C1c's departures named |
| `CartesianCircle/GluingComBool.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36) | 2026-11-11 | differs, says so: the paper has no Kan operation |
| `CartesianCircle/GluingComPi.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36) | 2026-11-11 | differs, says so: the paper has no Kan operation |
| `CartesianCircle/GluingEnv.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.4, Definition 7.4 (pp. 35–36) | 2026-11-11 | wrong locator, fixed: as C1c's; departures named |
| `CartesianCircle/GluingReflection.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.3.2, Theorem 7.2 (p. 34) | 2026-11-11 | differs, says so: C2's departures named |
| `CartesianCircle/GluingRenaming.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.3.1, Lemma 7.1 (p. 33) | 2026-11-11 | differs, reworded: renamings where the lemma has restricted weakenings, now named, with the lemma's number |
| `CartesianCircle/GluingSim.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36); §7.3.1, Lemma 7.1 (p. 33) | 2026-11-11 | differs, reworded: as C2's |
| `CartesianCircle/GluingSubst.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36) | 2026-11-11 | differs, says so: as C2's |
| `CartesianCircle/GluingValid.v` | Hu, Jang and Pientka, JFP 33 (2023), published version | §7.5, Theorem 7.4 (p. 36) | 2026-11-11 | differs, reworded: as C2's |
