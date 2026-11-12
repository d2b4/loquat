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

- (6) The other cubical sources: Angiuli et al., MSCS 31 (2021);
  Sterling and Angiuli, arXiv 2101.11479v2; Abel's habilitation
  thesis; and the rest, by source. Split on 2026-11-12, by the files
  with no row for the source and locator that day, counted as
  `pitfalls.md` says; the parts left:
  - (6b) Sterling and Angiuli, arXiv 2101.11479v2, Figs. 6, 7 and 12
    (pp. 9 and 22), split on 2026-11-12:
    - (6b2) Fig. 7 (p. 9): about 22 files.
    - (6b3) Figs. 6 (p. 9) and 12 (p. 22): about 14 files.
  - (6c) Sterling and Angiuli, Figs. 10 and 11 (p. 21): about 69
    files.
  - (6d) Angiuli et al., MSCS 31 (2021), §2 by subsection, the rules
    of the theory: about 460 files cite it, most by subsection, so this
    part is split again when it starts, by subsection.
  - (6e) Abel's habilitation thesis, and the rest, by source.
- (7) Sections 1 to 6 and `NumFuzz`, `Session`, `AARA` and `Cost`, by
  source.
