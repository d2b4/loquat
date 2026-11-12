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

- (3) Files whose header or ledger row says a work was read "through"
  another file or "through it", which the sweep of 2026-11-11 and a
  sibling repository's found overstated more often than others:
  `git grep -n 'through it\|read through' -- theories docs/sources`.
  On 2026-11-11, 208 files' headers cite a work so within 30 words
  after the phrase, split by that work:
  - (3e) Angiuli et al., MSCS 31 (2021), published version: 54 files
    citing it as "Angiuli, Brunerie" or "Angiuli et al." within the
    window (the earlier count of about 80 took Sterling and Angiuli's
    in too), split by row:
    - (3e4) C5's (`CartesianTarget`) files: 12 files. Its
      `ComGlueTyping.v`, `FiberTyping.v` and `GlueTyping.v` carry the
      claims reworded in C4's in (3e3).
  - (3f) The rest, and the ledger rows saying so.
- (4) Files behind present cells that cite a headline result of their
  source (canonicity, normalization, soundness, consistency): the
  `Canonicity.v`, `Consistency.v`, `Normalization.v` and
  `*Fundamental.v` files of sections 4 to 7.
- (5) The rest of the files citing Huber, arXiv 1607.04156v2, by
  locator: Theorem 4.3 (p. 17), Theorem 4.19 (p. 23) and its cases
  (pp. 23–26), Remark 4.18 (p. 23), §2 (pp. 2–4), the lemmas of §3 and
  §4.
- (6) The other cubical sources: Angiuli et al., MSCS 31 (2021);
  Sterling and Angiuli, arXiv 2101.11479v2; Abel's habilitation
  thesis; and the rest, by source.
- (7) Sections 1 to 6 and `NumFuzz`, `Session`, `AARA` and `Cost`, by
  source.
