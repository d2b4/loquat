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

C3 (`CartesianCircle/`), Dec absent, in progress: part (d4c3d3b2) of
`docs/plans/c3-dec.md`, split into (d4c3d3b2a) and (d4c3d3b2b). This
batch lands (d4c3d3b2a): at a stage where both scrutinees read stuck
compositions, the evaluations of `s1ind_comt` related at the line's end
by `s1line_kan`'s `ckan_at`, from the `s1ind`s of the bases, of the
tubes and of the tube at the source and the base related at their
substitutions, the line's types matched to the types of `s1var` by the
motive's `csv` at the filler's relations (`NbeFillS1.v`). New file
`theories/CartesianCircle/NbeS1indCom.v`; ledger row, plan file,
backlog line. (d4c3d3b2b), left: the end of the line transported to
the motive at the scrutinee by `NbeFillS1End.v`. Sources: written
here, after Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11 (p. 21).
Why: selecting-work item 4, the next part of the first unfinished
row's Dec, not depending on plainness.

State (2026-10-24, session stopped early at the owner's request;
nothing of the part is committed). The draft's statement, in a section
like `NbeS1indSub.v`'s `Base` with `X X' wb wb' wl wl'` abstract,
hypotheses `HC : csv`, `KC : ckanv` of the motive and three on `s1var`
(`NbeS1indVar.v`): `HB`, its terms under `s1sub (var 0) d tau` and
`tau'` related in `env`/`env'` at `dvar`; `HT`, those under
`s1sub (papp (var 1) (dvar 0)) zeta` at every stage where `a` holds;
`HTB`, the tube's at the source against `s1sub (var 0) zeta tau` on one
side. Conclusion: the two `ceval (s1ind_comt ...)` related at the line
at `dscons (dsubst dvar r') dvar`. Proof found so far: `unfold
s1ind_comt, Typing.s1ind_com; rewrite !s1var_base, !s1var_tube`, then
`proj1` of `s1line_kan ... KC r r r' r' a a'` with `eq_refl` twice,
the cofibrations by `cs1_hcom_inv2`, the lines by `s1line_teq`. Left:
the three premises at the base, the tube and the tube at the source,
each by `cper_teq` through the other side's type, the cteqs from
`proj2 (HC zeta)` at substitutions `scons F rest` against `scons (var
0) rest'` (or the tube), heads from `fill_s1`, rests from
`s1line_rest_sub`, `cenv_shift dvar` removed by `csub_per_ext` with
`ceenv_shift_id` or `cteq_line_dvar`; the types of `s1var` rewritten
by `ty_subst_ren` to `ty_subst (scons x (s1line_rest z tau)) (ty_dsubst
z C)`, and for `HTB`'s right side `tm_dsubst dshift` of the base's term
with `eval_dsubst_sim`.
