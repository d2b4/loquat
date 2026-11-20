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

- (m2) From the code of the empty type: for a type `X` with a
  refutation `X → Empty`, a term of `Equiv (El (cEmpty l)) X`, the map
  out of the empty type by its eliminator, each fibre's
  contractibility at an element of `X` by the refutation and the
  eliminator. Its typing in every well-formed context, in a new file
  beside `ExcludedMiddle.v`.
- (m3) From the code of unit: for a proposition `X` with an element
  `x`, a term of `Equiv (El (cUnit l)) X`, the constant map at `x`;
  each fibre over `y` is `Σ (_ : Unit), Id X x y`, contractible since
  an identity type of a proposition is (HoTT book, first edition,
  Lemma 3.11.10, through Lemma 3.3.4: a proposition is a set), which
  needs the paths of `isProp` composed and inverted by `J`. Split if it
  outgrows one batch: the identity types of a proposition first.
- (m4) The lemma: a closed term of `LEM (S l) → Resize l`, by the sum's
  eliminator on excluded middle at `A` into
  `Σ (B : U l), Equiv (El B) (El A)`, with `(m2)` and `(m3)` in the
  branches; its typing in every well-formed context, and resizing at
  each level below the bound of a context extending `lem_axioms n`
  as a term of that context. The map's features table names the file.
