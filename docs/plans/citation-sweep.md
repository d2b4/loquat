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

- (7) Sections 1 to 6 and `NumFuzz`, `Session`, `AARA` and `Cost`, by
  source. On 2026-11-12, a case-insensitive pattern adding `chapter`,
  `section`, `rule`, `table`, `p.` and `pp.` to the inventory's finds
  about 100 files outside section 7; the dependent ladder's files cite
  LogRel-Coq by file, which part (3) swept.
  - (7h) The files of sections 1 to 6 naming a source and having no
    row, after the parts above (pitfalls, 2026-11-12): 63 files on
    2026-11-12, split by source.
    - (7h3) `graded-type-theory` (ICFP 2023), Atkey (LICS 2018),
      Orchard, Liepelt and Eades (ICFP 2019) and McBride (2016): the
      files of `Graded`, `LibGrades` and `Fuzz/SensInference.v`.
    - (7h4) Tait (JSL 1967) and Software Foundations volume 2: the
      `Normalization.v` and `Determinism.v` files and
      `LibSteps/Steps.v`.
    - (7h5) McTT at commit 2643df3: the 6 files of D3 and D5 citing it.
    - (7h6) The rest: `STLC_NbE/Conversion.v` and `Semantics.v`, the
      `Substitution.v` files citing PCUIC, `Linear/Normalization.v`,
      and the files of `Certificates`, `LibCert` and `NumFuzz` whose
      comments carry a numbered locator.
    - (7h7) Abadi, Cardelli, Curien and Lévy, JFP 1991, in section 7:
      the 23 files of the `Cartesian*` directories and `LibCubical`
      citing it, which no part of (6) took (2026-11-12). The authors'
      version of 31 May 1991 is on Curien's page.
