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
rejects each, singular or plural, with one exception, which route (b)
of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md) needs: a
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
helper lemma. Twenty is a guideline for the author and the reviewer,
not a check.

**`Defined` for data, `Qed` for propositions.** Every `Defined.`
carries a comment on its line saying why the proof stays transparent,
as `Defined. (* computes: a decider, run by reduction *)` or
`Defined. (* data: a witness in Type; matches and projections on it
reduce *)`; a proof of a proposition that nothing reduces through
closes with `Qed`. `scripts/check_standards.py` fails on a `Defined.`
with no comment after it on its line, so that a reader can tell a
decider that runs from a proof left transparent by habit (owner,
2026-10-20). Inside such
a definition, take the parts of a proposition proved by
`Qed` with projections (`proj1 H`), not by `destruct` or an
intro pattern: a match on an opaque proof that wraps the data stops
its reduction.

**Test the specification.** Every new judgment or reduction relation gets
an `Example` deriving a concrete instance, before the metatheory about
it. A specification error found by an example is cheaper than one found
by a failed proof. A computation rule that takes the typing of an
introduction form as its premise, where the reduct needs that form's
own premises, is a common such error: a conversion can give the form a
type whose annotations the premises never related, as C2's β rule of
`unglue` showed. Take the introduction rule's
premises instead.

**Write cases out when automation is brittle.** If a proof by `eauto`
or `inversion` breaks when a rule is added, replace it with explicit
cases rather than patching the automation.

**When a tactic misbehaves, search the pitfalls.**
[`../process/pitfalls.md`](../process/pitfalls.md) holds the traps met
so far, one per line, found by their error text. Two bite in almost
every system. An `ltac:(...)` argument runs before the holes around it
are unified, so a tactic that searches or rewrites there can hang the
build: name the term, or prove the side condition as a later goal. A
lemma generic over the terms can leave an implicit instance
unresolved, so that `eapply` succeeds, shelves it, and the proof fails
only at `Qed`: give the instance inside the application.
