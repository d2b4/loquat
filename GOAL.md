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

NumFuzz (`NumFuzz/`), Dec (absent): a checker for the annotated typing
decided with strict lower bounds (owner decision, backlog,
2026-10-21), in parts landed one per batch, each leaving `make verify`
green:

- (n1) has landed: `NumFuzz/Bounds.v` holds lower bounds on
  sensitivities, attained (`ge`) or strict (`gt`), their satisfaction
  `sat` and its decider, and sums and maxima, each exact (`sat_badd`,
  `sat_bmax`); `NumFuzz/ScaledBounds.v` the product of a scale bound
  with a bound (`sat_bmul`), the bound `bdiv` on the scales [t] for
  which [t * s] meets a bound, the common scale of finitely many
  coordinates (`common_scale`, with `scaled_below` for the
  coordinates of [s * u + d]) and finite choice (`fin_choice`).
- (n2) has landed: `NumFuzz/Annotated.v` holds annotated terms `atm`
  (injections carry the other summand; `aletpair`, `acase`, `aletbox`,
  `aletbind` and `aletin` the types they bind), `erase`, and the
  annotated typing `atyped`, with `atyped_erase` and `typed_annotate`
  relating it to `has_type`. Next:
- (n3) `NumFuzz/Checker.v`: one synthesis for every annotated term,
  returning a bounded type and a list of bounds, one per variable of
  the context; checking at a type is synthesis and a membership test.
  A bounded type is a type whose monad grades are bounds where `T_sub`
  may raise them, with a leaf for an exact type (a variable's or an
  annotation's); a case meets its branches' bounded types. With every
  bound variable's type annotated, the grades a term may take form a
  product: each rule that scales picks its scale by `common_scale`
  over the vector's coordinates and the monad grade together, so a
  synthesized bounded type and vector hold together. Soundness: every
  type in the bounded type, at every vector meeting the bounds.
- (n4) its completeness, and `check_dec` deciding the annotated typing
  at a given vector; the map's cell to present.

Sources: none adapted; written here, following the paper's bottom-up
algorithm (arXiv 2405.04612v2, §6.1, Fig. 10, p. 26) and its
algorithmic soundness (Theorem 6.3, p. 27). Why: NumFuzz is the first
unfinished row in map order, and the owner unblocked its Dec on
2026-10-21.
