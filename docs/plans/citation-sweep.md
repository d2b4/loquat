# Plan: the citation sweep

The sweep of the files under `theories/` that cite a numbered result
or a named rule of a paper, book or development, with the citation
check of [`../process/review-checklist.md`](../process/review-checklist.md)
(owner request of 2026-11-07, decisions.md; scheduled by the decision
of 2026-11-11 there). Delete this file in the batch that sweeps the
last part. Each part leaves `make verify` green.

Method, for each file: read the cited statement in the source at the
version the file names (the library's copy where it has one), from a
rendered page, not extracted text; read the file's statement; give one
verdict in [`../sources/citation-sweep.md`](../sources/citation-sweep.md):
matches; differs, says so; differs, reworded (the differences were not
all named, and now are, in the file's own header or docstring and its
ledger row, a note on a sibling file not counting); overstated,
reworded (the file claimed more than it proves); wrong locator, fixed;
or source unread, with a backlog line. Each row names the source's
version, the locator read and the date. Where a file proves part of a
cited result and a map cell claims the whole, the cell's note is
corrected; nearby results seen in passing are not added here.

Inventory: on 2026-11-11, `git grep -lP` for
`\b(Theorem|Lemma|Proposition|Corollary|Definition|Fig\.|Figure|Example|Exercise|Remark|Equation)\s+\d+(\.\d+)*\b`
over `theories/*.v` gives 442 files, and with `§ N` and `Section N`
1,113; 157 cite Huber, arXiv 1607.04156v2. The 2026-11-07 count, 264,
was by another pattern. Each part takes a group of files citing one
locator, so that one reading serves the group.

Open parts, high-risk first:

- (5) The rest of the files citing Huber, arXiv 1607.04156v2, by
  locator. Split on 2026-11-11, by the files left unswept that day:
  - (5d) §2 (pp. 2–5), §3's predicates, the lemmas of §3 and §4, and
    the files that (5b) missed. Split on 2026-11-11 into five, by the
    71 files left that day, counted by source and locator; the parts
    left:
    - (5d2) Remark 4.18 (p. 23), missed by (5b): the `DimConv.v` files
      of C1c to C5, the `NormalSystems.v` files of C1b to C3, and
      `CartesianInterval_Conj/Faces.v`: 10 files.
    - (5d3) §3, the predicates and their cases (pp. 6–8), in files
      citing no numbered result: the `Injectivity.v` files of C1b and
      C1c, C1c's `Model.v`, `OpenTypes.v` and `OpenIntro.v`, C2's
      `ModelKripke.v`, `OpenComputability.v` and `OpenIntro.v`, the
      `OpenFiber.v` and `OpenWeakGlue.v` files of C2, C3 and
      `LibCubical`, C3's `OpenKanGlue.v`, and `LibCubical`'s
      `OpenIcomGlue.v`, `OpenContr.v` and `OpenIntro.v`: 18 files.
    - (5d4) Lemmas 3.6, 3.8 and 3.11 (pp. 10–13), and Corollary 4.21
      where cited beside them: C1b's `Computability.v` and
      `OpenComputability.v`, C1b-SNe's `Computability.v`, and C1c's
      `ClosedConversion.v`, `ClosedTypes.v`, `ModelPer.v`,
      `OpenStability.v` and `OpenTypeConv.v`: 8 files.
    - (5d5) §4: Definition 4.1, Remark 4.2, Theorem 4.3 and Lemmas
      4.10, 4.13, 4.15 and 4.16 (pp. 16–22): C1b's `Functionality.v`
      and `OpenIf.v`, C1b-SNe's `Normalization.v`, C1c's
      `ClosedFundamental.v`, `ClosedIntro.v`, `ClosedSubst.v`,
      `ModelClosing.v`, `ModelPathRules.v`, `ModelSplitRules.v`,
      `ModelValid.v` and `ModelRules.v`, the `OpenGlueRules.v` files of
      C2, C3 and `LibCubical`, and `LibCubical`'s `OpenInstances.v`:
      15 files.
- (6) The other cubical sources: Angiuli et al., MSCS 31 (2021);
  Sterling and Angiuli, arXiv 2101.11479v2; Abel's habilitation
  thesis; and the rest, by source.
- (7) Sections 1 to 6 and `NumFuzz`, `Session`, `AARA` and `Cost`, by
  source.
