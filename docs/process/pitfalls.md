# Pitfalls

Dated lines for traps met while writing proofs or running tools, so
that a later session avoids them. They are grouped by tool or subject.
A pitfall goes here, not in [backlog.md](backlog.md), which holds work,
blocked items, decisions and defects in scripts or tools (owner
decision of 2026-10-21). A pitfall that holds for the whole repository
also goes into its standards.

## Rocq tactics

- 2026-10-21, in C1c's `Fuel.v`. `erewrite (L _ _ E)` whose
  placeholders are proofs leaves them shelved, and the bullets after
  it then miscount; write `unshelve erewrite`, whose shelved goals
  come first. And `apply L, H` fails when `L`'s premise is a
  definition that unfolds to a `forall` (`seq`, `env_le`): Rocq tries
  to unify `H`'s conclusion with the unfolded body; write
  `apply L; exact H`.
- 2026-10-21, in C1c's `EvalSimilar.v` and `Computations.v`. `simpl`
  unfolds a relation defined by `Fixpoint` on its first reading
  (`rsim`, `rle`) once that reading is a constructor, so
  `apply rsim_refl` then fails on the equation left; a local
  `first [apply rsim_refl | reflexivity]` covers both. In
  `t1; t2; [a | b]` the selector counts every goal that `t1; t2`
  leaves, not those of `t2` on one goal; parenthesize `(t2; [a | b])`.
  And `ltac:(lia)` as an argument runs before the placeholders around
  it are unified, so give the bound it proves explicitly.
- 2026-10-21, in C1c's `NbePer.v`. `apply H, P` where `H` concludes a
  conjunction (as `claws`, an iff and two laws) tries each conjunct in
  turn and may take one whose conclusion unifies but whose premise is
  not `P`; the error then names the later step. Name the conjunct:
  `apply (proj1 (H x)), P`.
- 2026-10-21, in C1c's `NbeSemForm.v`. `apply IH` fails to unify a
  goal `cenv_per Γ δ (ctl (cenv_shift τ ρ)) …` with the conclusion
  `cenv_per Γ δ (cenv_shift τ (ctl ρ)) …`, though the two are
  convertible through the `Fixpoint`; `exact (IH _ _ G H)` succeeds.
- 2026-10-21, in C1c's `NbeSemIfStage.v`. `repeat split` on a goal
  with `cereg` conjuncts splits them down to `cmono` goals; split
  explicitly.

- 2026-10-21, in NumFuzz's `Bounds.v`. Importing `Qcanon` opens
  `Qc_scope`, so `x < n` on naturals and literals such as `2` in a
  rational expression are read in `Qc`; open `nat_scope` for the
  natural-number part and write rational expressions as `(...)%Q`.
  `lra` and `nra` do not see through `Qc`: unfold `Qcle` and `Qclt`,
  rewrite `this (x + y)` and `this (x * y)` by `Qred_correct`, and
  name a quotient with its product as a hypothesis, since `nra` treats
  `/ x` as an atom (the `to_q` tactic there does this).
- 2026-10-21, in NumFuzz's `BoundedTypes.v`. A `Fixpoint` over two
  inductive arguments whose body matches on the second picks the first
  as its structural argument when both are guarded, and then a branch
  that ignores the first (`bin T (bexact A)`) does not reduce, so
  `apply` and `exact` of its unfolding fail. Give `{struct B}`, and
  check the choice with `Print`.
- 2026-10-21. `destruct (dec _ _)` does not find the arguments in the
  goal; match `context [dec ?a ?b]` and destruct that.
- 2026-10-21, in C1c's `NbeKanPath.v`. A `refine` term with many
  placeholders and an argument `ltac:(cregs)` (or any `ltac:` that
  searches) can loop in elaboration until the build is killed for
  memory; prove the side facts first with `assert ... by cregs` and
  pass their names, and refine with placeholders for the goals that
  remain.
- 2026-10-21, in C1c's `NbeKanPath.v`. `apply (L _ ...) in H` with
  `L` an iff whose two sides differ only by a type transform
  (`cper_swap`: `ty_dsubst dswap Y` against `Y`) may match `H` with
  the other side, taking `Y` to be `H`'s type, and rewrite in the
  wrong direction; give `Y` explicitly.

## Exports and shadowing

- 2026-10-21, in NumFuzz's `BoundVectors.v`. `NumFuzz.Syntax` names term
  constructors `fst`, `snd`, `inl` and `inr`, which shadow the pair
  projections and sum injections of `Datatypes`; write
  `Datatypes.fst` where a pair is meant.

- 2026-10-21. A C1a file that C1b's or C1c's files export
  (`Instances.v`, `Unifiers.v`) must `Import`, not `Export`, C1a's
  `Stability`, `Decision` or `Semantics`, and be exported after the
  system's own modules: re-exported, C1a's `Entailment.E_refl` shadows
  the system's `E_refl`, and `Semantics.sat` the satisfaction of
  `Instances.sat`, and every later proof that names them breaks.

## Grep and tooling

- 2026-10-21. On this machine the shell's `grep` wraps ugrep, and
  `grep -rn NAME --include=*.v .` run from `theories/` missed three of
  six files using a lemma about to be deleted; the build found them.
  Before deleting or renaming a declaration, list its uses with
  `git grep -lw NAME -- theories audit`.
- 2026-10-21, in C1c's `NbeSemForm.v`. A lemma name already used in
  another file of the system (`sat_cbot`, in `ModelReduction.v`)
  fails `make verify`'s standards check; grep the system's directory
  before naming.

- 2026-10-23, writing C2's `NbeKanIcom.v`. A Rocq conjunction `/\`
  at the end of a line, written through an unquoted shell heredoc
  (`<<EOF`) or a Python string that is not raw, loses its backslash
  and the newline, so the file reads `/  (` and fails with "Unknown
  interpretation for notation _ / _"; quote the heredoc (`<<'EOF'`)
  and use raw strings (`r'''...'''`).

## C1c's evaluation model

- 2026-10-21, in C1c's `NbeNeIf.v` and `NbeSemIfStage.v`.
  `vshift τ v σ` is `v (dcomp σ τ)`, so an eliminator evaluated at the
  stage `σ` reads its scrutinee at `dcomp dvar σ`, not at `σ`; compare
  readings at pointwise equal stages by `rrel_req` on a regular
  computation, not by `rle`.
- 2026-10-21, in C1c's `NbeKanFill.v` and `NbeKanPiLaws.v`. The
  tactic `cregs` (`NbePerShift.v`) repeats `apply cereg_shift` and its
  kin, so `ltac:(cregs)` given as an argument whose type still holds
  an evar (`cereg ?rho`, from an `_` before it) loops until the memory
  cap kills the build. State each regularity fact with `assert ... by
  cregs` and pass its name; likewise give a seq proof by `ltac:` only
  once both its stages are fixed.
- 2026-10-22, in C2's stability files. An `identical` line of
  `scripts/duplicate-exceptions.txt` names the two files in path
  order (`CartesianGlue/` before `CartesianPiSigma/`); the other order
  fails as an unlisted duplicate and a stale line at once. Copied
  proofs that list the typing rules (`[> eapply ... ]`) need the new
  constructors inserted in `Typing.v`'s order, and a slot such as
  `idtac` for `T_var` in `Substitution.v` kept.
- 2026-10-22, in C2's `IdentityEquiv.v`. `cbn [... id_bool]` leaves
  a definition like `id_bool := lam (var 0)` folded as an argument, so
  a `match goal` on `app (lam (var 0)) _` misses it; match the
  constant itself, or `unfold` it first.
- 2026-10-22, in `Certificates/DecDependent.v`. A judgment notation of
  `LibLogRel` as the argument of a function, `inhabited [Γ |-[de] A]`,
  is a syntax error in D3's files; write `inhabited ([Γ |-[de] A])`, as
  D3's own statements do.
