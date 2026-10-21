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
rejects each, singular or plural.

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

**Test the specification.** Every new judgment or reduction relation gets
an `Example` deriving a concrete instance, before the metatheory about
it. A specification error found by an example is cheaper than one found
by a failed proof.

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
