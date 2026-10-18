# Goal

The standing `/goal` for this repository, kept in the tree so any
contributor or agent can start a session on it. Run the session from
the repository root, replace `N` with a turn budget, and paste the block
under "Standing goal" after `/goal`. The sections below it are working
state the goal maintains: the batch in progress and the log of batches
landed. Edit them only through a cycle of the goal.

## Standing goal

```
In this repository, repeatedly fill gaps in docs/system-map.md until no gap can be started. One cycle is: (1) Plan. Following docs/process/selecting-work.md, take the highest item that can be started: a coherence defect listed in the map, then a missing lower-layer property of a started system, then the next property of the first unfinished row, then the first row of the next section. Read any adapted source from a read-only checkout outside the repository; a new source first passes the license gate in docs/standards/licensing.md and has its license and commit recorded in docs/sources/ledger.md. Write the plan into GOAL.md under "Current batch" before building: the system and properties, their current states, the files under theories/ it adds or changes, the sources with pinned commits, and one line on why. (2) Build. Follow docs/process/writing-workflow.md and docs/standards/: header with Source, System, Layer, Dependencies and License; _CoqProject line; ledger row; an Example for each new judgment; headline theorems added to audit/Assumptions.v. At most one file per batch has Admitted; it keeps the TODO: stuck marker, a backlog line naming what was tried, and its theorem stays out of the audit. Remove any backlog line the batch resolves. Never kill Rocq processes by pattern; stop only processes this session started, by PID. (3) Land. make clean && make verify exits 0; update the cells in docs/system-map.md; commit the batch on main with the plan in the commit message; push; move the plan from "Current batch" to one line in "Batch log". Then start the next cycle. Stopping is allowed only when the working tree is clean, main is pushed, and either (a) planning finds no gap that can be started, in which case the reason is recorded as a dated line in docs/process/backlog.md, or (b) N turns have elapsed, in which case any partial batch is committed with stuck markers and its state left in "Current batch".
```

## Current batch

- System: SystemT (new directory), STLC with natural numbers and
  Gödel's recursor, products and sums. Properties: Spec, Stab, Safe,
  all now `absent`.
- Files: adds `theories/SystemT/Syntax.v`, `Typing.v`,
  `Substitution.v`, `Safety.v`; changes `_CoqProject`,
  `audit/Assumptions.v`, `docs/sources/ledger.md`, `docs/system-map.md`,
  `docs/standards/systems-and-layers.md`, `scripts/check_standards.sh`
  (import-table row).
- Sources: none adapted; follows Gödel 1958 and Harper, Practical
  Foundations for Programming Languages, 2nd ed., 2016, chapters 9, 10
  and 11.
- Why: the STLC row is finished; System T is the next row of section 1,
  and Spec, Stab and Safe are its three lowest-layer properties.

## Batch log

One line per landed batch: date, system, properties, files, commit.

- 2026-10-18: bring-up. Repository scaffold, standards, process and
  map; STLC with booleans: specification, stability, type safety,
  determinism, and normalization by Tait's method, all closed.
  Commit `7580d1f`.
- 2026-10-18: STLC, Cons (canonicity for booleans).
  `STLC/Canonicity.v`; `canonicity`, `canonicity_arr`. Commit `fb20b7c`.
- 2026-10-18: STLC, Dec (synthesis and checking, sound and complete).
  `STLC/Checker.v`; `infer_sound`, `infer_complete`, `check_correct`,
  `has_type_dec`. Commit `e205d24`.
