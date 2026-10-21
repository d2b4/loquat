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

Owner request of 2026-10-20, item 5 of five (backlog line; relayed by
another session working for the owner): every `Defined.` carries a
comment on its line saying why the proof stays transparent, as
`Defined. (* computes: the checker's Dec reduces through it *)`.
No cell changes; no sources. Not started.

- The cleanup: each of the 395 `Defined.` in 157 files under
  `theories/` (counted 2026-10-20: MLTT 111, MLTTSigmaId 73,
  MLTTSigmaId_WeakJ 73, LibLogRel 64, MLTTUniverses 30, the other
  systems 44) becomes `Qed.` or gets its comment, with the examples
  that compute and the evaluated checkers still passing.
- Then the rule in `docs/standards/proofs.md`, beside "`Defined` for
  data, `Qed` for propositions", and a check in
  `scripts/check_standards.sh` that fails on a `Defined.` with no
  comment after it on its line; the cleanup lands first, as item 3's
  did, so that `make verify` passes at each commit.
- Why: the owner asked for it after item 3 and before item 4; items 1
  to 4 landed first, since item 5 did not fit the session that landed
  them.
