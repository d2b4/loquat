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

C1c (`CartesianPiSigma/`), Dec (absent): the redesign of the
completeness relations, by owner decision of 2026-10-21 (relayed by
another session), in parts landed one per batch. (r1) has landed:
`NbePer.v` defines `cper` and `cteq` as one fixpoint, with the clause
at Σ on neutral readings (`cne_env`) and `cteq` at Σ Kripke in
renamings and stages; `NbePerLaws.v` proves their laws together
(`cteq_laws_hold`). Next:

- (r2) restore `NbePerExt.v`, `NbePerRen.v` and `NbeCofinal.v` from
  8a060ba (`git show 8a060ba:<path>`), with their ledger rows and their
  lines in `audit/Cubical.v`, each carrying the clause at Σ and the
  Kripke conjuncts of `cteq` at Σ: laws of `cne_env` under `comp_eq`,
  shifting, renaming and the cofinal order (it is regular when its
  computation is: `rrel` on neutrals relates their environments), and
  `cteq_ext`, `cteq_ren` and a `cteq` law for the cofinal order, each
  proved with its `cper` law in one induction on the type. If one
  batch cannot hold all three, restore them one per batch, in that
  order.
- (r3) one induction on the type for reflection with the gluing law,
  readback and type readback; then C1c's Dec.

Sources: none adapted; written here, following Abel's habilitation
thesis (§4.4, p. 46), as the files' headers say. Why: the owner
unblocked C1c's Dec along the route of the backlog line of
2026-10-21; the gluing law of (r3) fails at Σ without the new clause.
