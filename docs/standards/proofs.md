# Proofs

**Closed headline theorems.** The audit files, `audit/Assumptions.v`
for sections 1 to 5 of the system map, `audit/Dependent.v` and
`audit/DependentDec.v` for section 6, and `audit/Cubical.v` for
section 7, list each system's headline theorems with `Print
Assumptions`. `scripts/check_assumptions.sh` loads them (through dune, `audit/dune`) and fails unless every one prints "Closed under the global
context". A theorem that needs an assumption (an axiom, a decidability
oracle, a model) takes it as a hypothesis or a section variable, so the
assumption is part of its statement.

**No `Axiom`, `Parameter` or `Conjecture` in `theories/`.** The script
rejects each, singular or plural, with one exception (owner decision
of 2026-11-13, route (b) of
[`../plans/cubical-reuse.md`](../plans/cubical-reuse.md)): a
`Parameter Inline` inside a `Module Type` under `theories/LibCubical/`.
It is a field of an interface that a rung's `Row.v` instantiates, so
no theorem a rung includes depends on it, and the audit checks that
after instantiation. `Axiom` stays rejected there, and a bare
`Parameter` too.

**`Admitted` reaches `main` only as a marked stub,** with the comment
`(* TODO: stuck — <what was tried> *)` and a line in
`docs/process/backlog.md`. The script checks for the marker. The
stubbed theorem stays out of the audit until its proof is finished.

**Prove interactively, then write it down.** Step through goals with
coq-lsp. Keep scripts short; a proof over about twenty tactics gets a
helper lemma.

**`Defined` for data, `Qed` for propositions.** Every `Defined.`
carries a comment on its line saying why the proof stays transparent,
as `Defined. (* computes: a decider, run by reduction *)` or
`Defined. (* data: a witness in Type; matches and projections on it
reduce *)`; a proof of a proposition that nothing reduces through
closes with `Qed`. `scripts/check_standards.py` fails on a `Defined.`
with no comment after it on its line (owner request of 2026-10-20).
Inside such a definition, take the parts of a proposition proved by
`Qed` with projections (`proj1 H`), not by `destruct` or an
intro pattern: a match on an opaque proof that wraps the data stops
its reduction (found 2026-10-22 in C1c's checker).

**Test the specification.** Every new judgment or reduction relation gets
an `Example` deriving a concrete instance, before the metatheory about
it. A specification error found by an example is cheaper than one found
by a failed proof. A computation rule that takes the typing of an
introduction form as its premise, where the reduct needs that form's
own premises, is a common such error: a conversion can give the form a
type whose annotations the premises never related, as C2's β rule of
`unglue` showed (backlog, 2026-10-22). Take the introduction rule's
premises instead.

**Write cases out when automation is brittle.** If a proof by `eauto`
or `inversion` breaks when a rule is added, replace it with explicit
cases rather than patching the automation.

**Watch for shelved goals from the generic interface.** In a file of
the dependent ladder that imports no instance of the generic typing
properties for its tag, `eapply` of a generic lemma such as
`convty_wk` or `ty_var0` succeeds and shelves the instance arguments,
and the proof fails only at `Qed`, with "Attempt to save an incomplete
proof"; `Unshelve.` before `Qed` shows them. Use the declarative lemma
there (`typing_wk`, the variable rule) or import the instance
(2026-10-20).

**Name a term before an `ltac:(...)` argument that rewrites.** In
`apply (IH _ ltac:(rewrite ...; lia))`, the tactic runs before the hole
`_` is unified, and a rewrite on a size of the evar keeps instantiating
it: the build hangs until it runs out of memory, and coq-lsp, which
checks the whole file, does too. Give the argument explicitly, or prove
the side condition as a later goal (`apply (IH A); [lia | ...]`). Hit
twice in C1c, in `OpenStability.v` and `OpenKanPath.v` (2026-10-21).

**Give a library lemma's predicate before an `ltac:(...)` argument.** A
`LibLogRel` lemma generic over the weak-head normal forms, such as
`redtywf_whnf`, takes `whnf` as an implicit argument fixed only by
instance resolution, so in `redtywf_whnf h ltac:(constructor)` the
tactic meets an evar and fails with "Not an inductive definition"; a
`try ...; fail` around it hides the failure until the goal count is
wrong. Write `redtywf_whnf (whnf := whnf) h ltac:(constructor)`. Hit
when D3 and D5 took `LibLogRel/GenericDeterminism.v` (2026-10-22).
