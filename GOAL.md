# Goal

This file holds the standing `/goal` for this repository, so that any
contributor or agent can start a session on it. To start one, run the
session from the repository root, paste the block under "Standing goal"
after `/goal`, and replace `N` with a turn budget. The section after
the block, "Current batch", is the goal's working state: the batch in
progress, or `(none)`. Change it only as a cycle of the goal directs.

Each landed batch is recorded in its commit message, which carries the
batch's plan; `git log --format='%h %ad %s' --date=short` lists them.
Until 2026-10-18 this file also kept a batch log, which grew with every
batch and was read in full at the start of every session;
`git show 01462f3:GOAL.md` has its last version.

## Standing goal

```
In this repository, repeatedly fill gaps in docs/system-map.md until no gap can be started. One cycle is: (1) Plan. Take the first item in the list in docs/process/selecting-work.md that can be started. Read any adapted source from a read-only checkout outside the repository; a new source first passes the license gate in docs/standards/licensing.md, and the system's file under docs/sources/ledger/ (indexed by docs/sources/ledger.md) records its license and commit. Before building, write the plan into GOAL.md under "Current batch": the system and properties, their current states, the files under theories/ it adds or changes, the sources with pinned commits, and one line on why. (2) Build. Follow docs/process/writing-workflow.md and docs/standards/, and check the batch against docs/process/review-checklist.md. At most one file per batch has Admitted; it keeps the TODO: stuck marker and a backlog line naming what was tried, and its theorem stays out of the audit. Never kill Rocq processes by pattern; stop only processes this session started, by PID. (3) Land. make verify exits 0; update the cells in docs/system-map.md, changing a note only when what it says about a cell changed and adding no lemma or file lists; clear "Current batch" to (none); commit the batch on main as one commit with the plan in the commit message, and push. Then start the next cycle. Stop only when the working tree is clean, main is pushed, and either (a) planning finds no gap that can be started, in which case record the reason as a dated line in docs/process/backlog.md, or (b) N turns have elapsed, in which case commit any partial batch with stuck markers and leave its state in "Current batch".
```

## Current batch

The deduplication of the ladder: D4's and D5's axiom files stated once,
in `LibLogRel`, generic over the terms (backlog line of 2026-10-20 on
the review of D4; decision of 2026-11-02 in decisions.md). Split:

- (a1), landed 2026-11-04: the formers and their laws.
  `LibLogRel/TermFormers.v` gained `HasSort`;
  `LibLogRel/Syntax/FormerLaws.v` and `LibLogRel/UnivalenceAxioms.v`
  state the laws and the axioms; D4's and D5's `Axioms.v` abbreviate
  the library's definitions and prove their lemmas by it.
- (a2), landed 2026-11-04: the axioms as variables.
  `LibLogRel/UnivalenceAxiomsWeakening.v` states them; D4's
  `Weakening.v` and D5's `AxiomsWeakening.v` prove theirs by it.
- (a3), next: D4's and D5's `AxiomsTyping.v` from a library file, with the
  formation rules of the universes and decodings split from D3's and
  D5's level classes into a library class.

Sources: none; the rows' own files (HoTT book, 2013, sections 3.5, 4.4
and 5.8, as they cite it). Why: every cell not present is blocked on
the owner, no review is due (seven commits since the empty review
5e914cd, interval ten), no defect or experiment is open, the shared
cubical library has landed, and this is the deduplication's step the
review of D4 recorded.
