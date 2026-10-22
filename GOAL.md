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

C1c (CartesianPiSigma), Dec in progress, Spec to Cons present; states
unchanged. Selecting-work item 4, part r9c-6c of the backlog's plan for
C1c's Dec: `NbeKanLine.v` gains `ckan_line_sigma`, `ckan_line` at Σ
from it at the first component, at the first component with a
dimension inserted (`dup dshift`), and at the family, with the
family's instance by `csem_motive` from the family's validity on each
side. Sources: none new (Huber, arXiv 1607.04156v2, Theorem 4.19 (1),
p. 23). Why: the next part of r9c-6, which every rule of composition
at a type other than `bool` waits on.
