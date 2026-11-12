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
  - (6d) Angiuli et al., MSCS 31 (2021), §2 by subsection, the rules
    of the theory. Split on 2026-11-12 by the files citing each
    subsection with no row for the source and that subsection, counted
    as for (6); a file citing several subsections is swept for each in
    the part that takes it, the counts after (6d1), the parts left:
    - (6d7) §2.11, Glue types. Split on 2026-11-12 by the files citing
      it with no row for it, counted as for (6d), 171 files; the parts
      left:
      - (6d7c) the 96 files of C2's, C3's and C4's normalization by
        evaluation (`Nbe*.v`) citing it by number. Split on 2026-11-12
        by the page each cites; the parts left:
        - (6d7c2) the 33 files citing `icom` or p. 449 alone.
        - (6d7c3) the 23 files citing the aligned composition (p. 449),
          pp. 448–449 or pp. 447–449.
      - (6d7d) the 18 files citing it only in a range: the checkers,
        presupposition and inversion files of C2 to C5.
    - (6d8) §§2.12 to 2.16, universes, booleans, natural numbers and
      identity types: 22, 12, 4 and 20 files.
  - (6e) Abel's habilitation thesis, and the rest, by source.
- (7) Sections 1 to 6 and `NumFuzz`, `Session`, `AARA` and `Cost`, by
  source.
