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

- System: Fuzz (new). Properties: Spec, Stab, Safe, each `absent` to
  `present`.
- Files: adds `Fuzz/Grade.v` (sensitivities: nonnegative rationals with
  infinity, their laws, sensitivity vectors), `Fuzz/Syntax.v` (num, ⊸,
  ⊗ and !s, real constants and addition, renaming, substitution),
  `Fuzz/Typing.v` (typing, values, call-by-value reduction),
  `Fuzz/Sensitivity.v` (the sensitivity judgment over vectors, its
  generation lemmas), `Fuzz/Substitution.v` (`typing_subst`) and
  `Fuzz/Safety.v` (`preservation`, `progress`, `type_safety`).
- Sources: Reed and Pierce, Distance Makes the Types Grow Stronger,
  ICFP 2010, the terminating core without recursive types or sums,
  followed from the paper; no code adapted, no pinned commits. Typing
  is kept apart from sensitivity as in `Graded/`.
- Why: Graded is finished, so Fuzz is the first unfinished row.
  Sensitivities are canonical rationals (`Qc`, axiom-free, unlike the
  standard library's reals), so grades have Leibniz equality.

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
- 2026-10-18: Graded (new), Spec, Stab, Safe. `Graded/Semiring.v`,
  `Syntax.v`, `Typing.v`, `Usage.v`, `Substitution.v`, `Safety.v`;
  instances `linear`, `affine`, `counting`; `typing_subst`,
  `preservation`, `progress`, `type_safety`. Commit `b38b97d`.
- 2026-10-18: Graded, Norm (weak, CBV, Tait). `Graded/Sigma.v`,
  `Determinism.v`, `Normalization.v`; `step_deterministic`,
  `normalization`. Commit `529709f`.
- 2026-10-18: Graded, Bound (usage preserved by reduction).
  `Graded/UsageSubst.v`, `Bound.v`; `usage_weaken_at`,
  `usage_subst_at`, `usage_preservation`, `usage_steps`. Commit
  `2fdc417`.
- 2026-10-18: Graded, Dec (usage inference, typing and usage decided
  together). `Graded/UsageInference.v`, `Checker.v`; `usage_inference`,
  `infer_sound`, `infer_complete`, `check_correct`, `check_dec`. Commit
  `7d75d45`.
