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

- (4) Files behind present cells that cite a headline result of their
  source (canonicity, normalization, soundness, consistency): the
  `Canonicity.v`, `Consistency.v`, `Normalization.v` and
  `*Fundamental.v` files of sections 4 to 7. Split on 2026-11-11 by
  source; those already swept are left out:
  - (4b) Hu, Jang and Pientka, JFP 33 (2023), Theorems 6.7 and 7.4:
    the `NbeFundamental.v` and `GluingFundamental.v` files of C1b, C1c,
    C2, C2-Plain, C3 and C4.
  - (4c) The `Consistency.v` files of C2, C2-Plain, C3 and C4, and
    C4-SNe's `Canonicity.v`, `Fundamental.v` and `CompFundamental.v`.
  - (4d) Section 6: the `Fundamental.v`, `Canonicity.v` and
    `Consistency.v` files of the MLTT rows, after LogRel-Coq.
  - (4e) Sections 4 and 5: `Cost/Canonicity.v`,
    `Cost/Normalization.v` and `Session/Normalization.v`.
- (5) The rest of the files citing Huber, arXiv 1607.04156v2, by
  locator: Theorem 4.3 (p. 17), Theorem 4.19 (p. 23) and its cases
  (pp. 23–26), Remark 4.18 (p. 23), §2 (pp. 2–4), the lemmas of §3 and
  §4.
- (6) The other cubical sources: Angiuli et al., MSCS 31 (2021);
  Sterling and Angiuli, arXiv 2101.11479v2; Abel's habilitation
  thesis; and the rest, by source.
- (7) Sections 1 to 6 and `NumFuzz`, `Session`, `AARA` and `Cost`, by
  source.
