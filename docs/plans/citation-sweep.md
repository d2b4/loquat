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
  - (7b) `Session`: Wadler, "Propositions as sessions", JFP 24(2-3),
    2014, and Caires and Pfenning, CONCUR 2010, author's version; 9
    files, 2 with a row for Wadler.
  - (7c) `AARA`: Hoffmann, Aehlig and Hofmann, "Multivariate amortized
    resource analysis", POPL 2011, preprint of 2010-11-08; 8 files.
  - (7d) `Cost`: Moggi, I&C 93(1), 1991; Danielsson, POPL 2008;
    Katsumata, POPL 2014; Lindley and Stark, TLCA 2005; 8 files, 2
    with a row.
  - (7e) The HoTT book (2013), §§3.5 and 4.4: 8 files of `LibLogRel`,
    `MLTTTarget` and `MLTTUnivalence`.
  - (7f) Abel's habilitation thesis (2013), chapter 2 (3 files of
    `STLC_NbE`), and Girard, Lafont and Taylor, Proofs and Types
    (1989), chapter 14 (3 files of `SystemF`).
  - (7g) Pierce, Types and Programming Languages (2002) and Advanced
    Topics (2005), and Harper, Practical Foundations (2nd ed., 2016):
    about 40 files of section 1, `SystemF`, `Linear`, `Graded`, `Fuzz`
    and `Cost`.
  - (7h) The files of sections 1 to 6 naming a source and having no
    row, after the parts above (pitfalls, 2026-11-12).
