# Univalence in C5

In progress: batch 1 of 2 done on 2026-11-19. Item 3 of the owner's
decision of 2026-11-18 (`../process/decisions.md`): two batches under
the rules for experiments, trying to type `ua` in C5
(`CartesianTarget/`) to price the least-known step of the consistency
route, with the outcome and its estimated cost recorded here.

## Question

D4's and D5's Cons under univalence go by translating them into C5
(owner decisions of 2026-11-16 and 2026-11-18). The translation must
send D5's univalence assumption, at each level `l`,
`Π (A : U l), isContr (Σ (B : U l), El A ≃ El B)`
(`LibLogRel/UnivalenceAxioms.v`), to a closed C5 term of its image.
No step of the route is less known than that one: C5 has Glue types,
equivalences and their codes, but no proof that its universe is
univalent. How much does it cost in C5?

Outcomes: if `ua` and the contractibility above are typed in C5 from
its present rules, the translation's univalence step costs only C5
terms and their typing, priced here in batches; if they need a rule C5
lacks, the note names the rule, and the route's plan adds it to C5
before the translation.

Left out: the translation itself (D5's other formers, its Id types into
C5's Swan identity types), the computation of transport along `ua`,
and resizing, which no constructive cubical model is known to validate
(the map's notes on C5). Budget: two batches.

## Batch 1: `ua` typed

`CartesianTarget/UaTyping.v` (165 lines) types Cohen, Coquand, Huber
and Mörtberg's path of an equivalence (arXiv 1611.02108v1, Example 8,
p. 14): for codes `a`, `b` of `U l` and `e : equiv (El a) (El b)`, the
line `i ↦ Glue [(i = 0) ↦ (a, e), (i = 1) ↦ (b, id)] b` is a code under
`i`, and `ua a b e := plam` of it is a path in `U l` from `a` to `b`
(`ua_typed`, closed under the global context). C5's Glue code
(`cglue`) takes one cofibration, so the paper's two faces are their
disjunction, with the code and the equivalence split over it
(`tsplit`); the identity equivalence is C5's `id_equiv`. No rule was
added.

Effort: one batch, about ten compiles of a scratch file. The proof is
plumbing: weakening by cofibrations (`judg_cof_le`), the two faces'
inconsistency by C1a-Conj's decision of entailment, conversion of the
equivalence's type by `equiv_eq`, and at each end the instance of the
line by `judg_dsubst`, `E_cglue_face` and `E_split_l`/`E_split_r`.
What surprised: nothing in C5 resisted; the only friction was
C1a-Conj's `conj` shadowing the Stdlib's (`docs/process/pitfalls.md`).

## Batch 2: the contractibility, priced

To do. The step left is the paper's Corollary 10 (p. 16): for `A : U`,
`(X : U) × Equiv X A` is contractible, from its Theorem 9 (`unglue` is
an equivalence, by its Lemma 7, an equivalence's fibres extended along
a cofibration) and its Lemma 5 (a type is contractible when each
partial element extends to a total one up to a path). D5's form puts
`A` on the left, `Σ (B : U l), El A ≃ El B`; the batch says whether the
same proof gives it or an inverse equivalence is needed, attempts the
typing of Theorem 9's term in C5 on scratch files, and records which
rules and lemmas each step needs and the batches the whole would take,
including the passage from C5's paths to its identity types, in which
D5's `isContr` and `≃` are stated.
