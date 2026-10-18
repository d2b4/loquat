# Goal

This file holds the standing `/goal` for this repository, so that any
contributor or agent can start a session on it. To start one, run the
session from the repository root, paste the block under "Standing goal"
after `/goal`, and replace `N` with a turn budget. The two sections
after the block are the goal's working state: the batch in progress and
the log of landed batches. Change them only as a cycle of the goal
directs.

## Standing goal

```
In this repository, repeatedly fill gaps in docs/system-map.md until no gap can be started. One cycle is: (1) Plan. Take the first item in the list in docs/process/selecting-work.md that can be started. Read any adapted source from a read-only checkout outside the repository; a new source first passes the license gate in docs/standards/licensing.md, and docs/sources/ledger.md records its license and commit. Before building, write the plan into GOAL.md under "Current batch": the system and properties, their current states, the files under theories/ it adds or changes, the sources with pinned commits, and one line on why. (2) Build. Follow docs/process/writing-workflow.md and docs/standards/, and check the batch against docs/process/review-checklist.md. At most one file per batch has Admitted; it keeps the TODO: stuck marker and a backlog line naming what was tried, and its theorem stays out of the audit. Never kill Rocq processes by pattern; stop only processes this session started, by PID. (3) Land. make clean && make verify exits 0; update the cells in docs/system-map.md; commit the batch on main with the plan in the commit message, and push. Then, in a second commit, move the plan from "Current batch" to one line in "Batch log" with the batch commit's hash, and push. Then start the next cycle. Stop only when the working tree is clean, main is pushed, and either (a) planning finds no gap that can be started, in which case record the reason as a dated line in docs/process/backlog.md, or (b) N turns have elapsed, in which case commit any partial batch with stuck markers and leave its state in "Current batch".
```

## Current batch

- System: Graded (new), the simply typed λ-calculus with graded
  functions and a graded box modality, over a preordered semiring of
  grades taken as a parameter. Properties: Spec, Stab, Safe, all
  `absent` to `present`.
- Files: adds `Graded/Semiring.v` (the semiring record, grade vectors,
  and the linear, affine and counting instances), `Graded/Syntax.v`,
  `Graded/Typing.v` (typing, values, call-by-value reduction),
  `Graded/Usage.v` (the usage judgment and examples),
  `Graded/Substitution.v` (typing stable under renaming and
  substitution) and `Graded/Safety.v` (preservation, progress, type
  safety).
- Sources: Atkey, Syntax and Semantics of Quantitative Type Theory,
  LICS 2018; McBride, I Got Plenty o' Nuttin', 2016; Orchard, Liepelt
  and Eades, Quantitative Program Reasoning with Graded Modal Types,
  ICFP 2019; the separate usage judgment of `graded-type-theory`
  (Abel, Danielsson and Eriksson, ICFP 2023), followed and not
  adapted. No pinned commits.
- Why: Linear is finished, so the graded calculus is the next row of
  section 3. New techniques for the collection: a structure taken as a
  parameter, a usage judgment separate from typing, and grade vectors
  as functions from indices, so that no vector has a length.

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
- 2026-10-18: SystemT (new), Spec, Stab, Safe. `SystemT/Syntax.v`,
  `Typing.v`, `Substitution.v`, `Safety.v`; `typing_subst`,
  `preservation`, `progress`, `type_safety`. Commit `e60e854`.
- 2026-10-18: SystemT, Norm (weak, CBV, Tait). `SystemT/Determinism.v`,
  `Sigma.v`, `Normalization.v`; `step_deterministic`, `normalization`.
  Commit `d934b9d`.
- 2026-10-18: SystemT, Cons (canonicity for natural numbers).
  `SystemT/Canonicity.v`; `canonicity`, `canonicity_unique`. Commit
  `6482167`.
- 2026-10-18: SystemT, Dec (synthesis and checking, sound and
  complete). `SystemT/Checker.v`; `infer_sound`, `infer_complete`,
  `check_correct`, `has_type_dec`. Commit `3d86e16`.
- 2026-10-18: STLC_Intrinsic (new), Spec, Stab, Safe.
  `STLC_Intrinsic/Syntax.v`, `Safety.v`; `ren`, `subst`, `progress`,
  `type_safety`. Commit `b045e59`.
- 2026-10-18: STLC_Intrinsic, Norm (weak, CBV, Tait) and Cons
  (canonicity). `STLC_Intrinsic/Sigma.v`, `Determinism.v`,
  `Normalization.v`, `Canonicity.v`; `step_deterministic`,
  `normalization`, `canonicity`, `canonicity_arr`. Commit `91c4700`.
- 2026-10-18: STLC_Intrinsic, Dec (elaboration), and the intrinsic
  typing experiment note. `STLC_Intrinsic/Checker.v`,
  `docs/experiments/intrinsic-typing.md`; `elab_sound`,
  `elab_complete`, `check_correct`, `typable_dec`. Commit `02b9b79`.
- 2026-10-18: SystemF (new), Spec, Stab, Safe. `SystemF/Syntax.v`,
  `TypeSigma.v`, `Typing.v`, `Substitution.v`, `Safety.v`;
  `typing_subst_ty`, `typing_subst`, `preservation`, `progress`,
  `type_safety`. Commit `d7eac5c`.
- 2026-10-18: SystemF, Norm (weak, CBV, Girard's candidates).
  `SystemF/TermSigma.v`, `LogicalRelation.v`, `Normalization.v`;
  `normalization`. Commit `0e23cd9`.
- 2026-10-18: SystemF, Cons (consistency, canonicity for Church
  booleans). `SystemF/Consistency.v`; `consistency`, `canonicity_bool`.
  Commit `353ff46`.
- 2026-10-18: SystemF, Dec (synthesis and checking, sound and complete).
  `SystemF/Checker.v`; `infer_sound`, `infer_complete`, `check_correct`,
  `has_type_dec`. Commit `c1e50a9`.
- 2026-10-18: Linear (new), Spec, Stab, Safe. `Linear/Syntax.v`,
  `Sigma.v`, `Typing.v`, `Contexts.v`, `Substitution.v`, `Safety.v`;
  `typing_weaken_at`, `typing_strengthen`, `typing_subst`,
  `preservation`, `progress`, `type_safety`. Commit `20015a7`.
- 2026-10-18: Linear, Bound (usage, step bound) and Norm (CBV, size
  decrease). `Linear/Bound.v`, `Normalization.v`; `usage`, `step_size`,
  `steps_bound`, `normalization`. Commit `d750d6b`.
- 2026-10-18: Linear, Dec (input/output checker, sound and complete).
  `Linear/Checker.v`; `infer_sound`, `infer_complete`, `check_correct`,
  `has_type_dec`. Commit `79e48fa`.
