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
  - (5c) Theorem 4.19 (p. 23) and its cases (pp. 23–26), 62 files
    left on 2026-11-11 (a file swept for another source counted when
    its row did not read 4.19), split by case that day:
    - (5c2) cases Si-C and Pa-C (pp. 25–26): the NbeKanSigma.v and
      NbeKanPath.v files of C1c to C4, the OpenKanSigma.v files of
      C1c, C2, C3 and LibCubical, the OpenKanPath.v files of C1c, C2
      and LibCubical, C1c's ClosedKanSigma.v, ClosedKanPath.v,
      ModelComSigma.v and ModelComPath.v, and C2's ModelComPath.v (20
      files).
    - (5c3) the theorem as a whole and filling, (14) (pp. 23–24): the
      NbeKanFill.v, NbeKanLine.v and NbeSemCom.v files of C1c to C4,
      C1c's NbeKanLineAll.v, ModelCom.v, ModelComAll.v and
      ModelKanRules.v, the OpenKan.v files of C1b, C1c and C2, and
      C1b's KanComputability.v (20 files).
  - (5d) §2 (pp. 2–4), the lemmas of §3 and §4, and Corollaries 4.21
    and 4.22: about 25 files.
- (6) The other cubical sources: Angiuli et al., MSCS 31 (2021);
  Sterling and Angiuli, arXiv 2101.11479v2; Abel's habilitation
  thesis; and the rest, by source.
- (7) Sections 1 to 6 and `NumFuzz`, `Session`, `AARA` and `Cost`, by
  source.
