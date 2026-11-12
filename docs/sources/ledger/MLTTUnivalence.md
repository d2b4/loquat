# Source ledger: MLTTUnivalence

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## MLTTUnivalence

D4, D3 with univalence and propositional resizing assumed as variables
in the context. Its terms and judgments are D3's, imported from
`MLTTUniverses`; the axioms are written here, following the HoTT book
(Univalent Foundations Program, 2013). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTUnivalence/Axioms.v` | written | HoTT book sections 3.5 and 4.4 and Theorem 5.8.4 (resizing as the paragraph after Axiom 3.5.5 states it, the onto half of the axiom; univalence as (v) of Theorem 5.8.4, equivalent to Axiom 2.10.3 by it; Tarski universes) [1] |
| `MLTTUnivalence/AxiomsTyping.v` | written | The same statements, well formed at every instance of D3's generic typing interface; since 2026-11-02 `ty_wk1` and `ty_var1` are `LibLogRel/SigIdGenericDerived.v`'s; since 2026-11-04 the proofs are `LibLogRel/UnivalenceAxiomsTyping.v`'s |
| `MLTTUnivalence/Weakening.v` | written | Where the axioms sit in `axioms n`, and that they are variables of their types in every well-formed context of D4; since 2026-11-04 `LibLogRel/UnivalenceAxiomsWeakening.v`'s statements, proved by it |
| `MLTTUnivalence/Examples.v` | written | The same statements, at the declarative instance, and under weakening |
| `MLTTUnivalence/Metatheory.v` | written | D3's substitution, subject reduction and weak-head normalization, applied in a context of D4 at the declarative instance |
| `MLTTUnivalence/Decidability.v` | written | D3's decision procedures for contexts, types, typing and conversion, applied in a context of D4 at the declarative instance |

Notes, continuing the Follows cell of the row marked with their number:

1. `MLTTUnivalence/Axioms.v`: contractibility, propositions, fibres, equivalences, univalence as contractibility of the type of equivalences, resizing, and the context `axioms n`; since 2026-11-04 the definitions are abbreviations of `LibLogRel/UnivalenceAxioms.v`'s and the lemmas are proved by it, with the instance of `LibLogRel/Syntax/FormerLaws.v` at D3's terms. Since 2026-11-04 that instance is in `MLTTUniverses/AutoSubst/Extra.v`.
