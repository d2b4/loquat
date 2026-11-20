# Plan: D5's excluded middle implies resizing

The lemma `LEM l -> Resize l` in D5 (owner request of 2026-11-16 on
the lemma, item 2 (a) of the owner's decision of 2026-11-18, both in
`docs/process/decisions.md`), which takes the features slot of
`selecting-work.md` before parts (l1) to (l4) of `d5-levels.md`. The
type `LEM l` and the context `lem_axioms n`, assuming univalence and
excluded middle without resizing, are `theories/MLTTTarget/ExcludedMiddle.v`.
`Resize l` resizes the propositions of the universe of level `l + 1`
to that of level `l`, so the lemma takes excluded middle at `l + 1`:
a closed term of `LEM (S l) → Resize l` (entry of 2026-11-19 in
`decisions.md` on its form). Its route: for a code `A` of `U (S l)`
with `El A` a proposition, case on excluded middle at `A`; at an
element, `A` is equivalent to the code of unit at `l`; at a refutation,
to the code of the empty type at `l`. The equivalences go from the
small code to `El A`, as `Resize` states them. Delete this file in the
batch that lands its last part; `git log -- docs/plans/d5-lem.md`
lists the batches that took parts from it.

- (m4) The lemma: a closed term of `LEM (S l) → Resize l`, by the sum's
  eliminator on excluded middle at `A` into
  `Σ (B : U l), Equiv (El B) (El A)`, with `(m2)` and `(m3)` in the
  branches; its typing in every well-formed context, at the declarative
  instance as (m3)'s files are (the generic interface has no reflexivity
  of term conversion), and resizing at
  each level below the bound of a context extending `lem_axioms n`
  as a term of that context. The map's features table names the file.
