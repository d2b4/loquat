# Proofs

**Closed headline theorems.** `audit/Assumptions.v` lists each system's
headline theorems with `Print Assumptions`. `scripts/check_assumptions.sh`
compiles it and fails unless every one prints "Closed under the global
context". A theorem that needs an assumption (an axiom, a decidability
oracle, a model) takes it as a hypothesis or a section variable, so the
assumption is part of its statement.

**No `Axiom` or `Parameter` in `theories/`.** The script rejects both.

**`Admitted`** ships on `main` only with the comment
`(* TODO: stuck — <what was tried> *)` and a line in
`docs/process/backlog.md`. A file with a stub keeps its theorem out of
the audit until the stub is gone.

**Prove interactively, then write it down.** Step through goals with
coq-lsp. Keep scripts short; a proof over about twenty tactics gets a
helper lemma.

**`Defined` for data, `Qed` for propositions.**

**Test the specification.** Every new judgment or reduction relation gets
an `Example` deriving a concrete instance, before the metatheory about
it. A specification error found by an example is cheaper than one found
by a failed proof.

**Do not fight automation silently.** If `eauto` or `inversion` produce
a proof that breaks when a rule is added, write the cases out.
