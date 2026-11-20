# Plan: D4's and D5's Cons under univalence, through C5

D4's Cons, the first open cell of the map in map order, and the part
of D5's under the axioms, go by the route of the owner's decisions of
2026-11-16 and 2026-11-18 (`docs/process/decisions.md`): translate D4
and D5 into C5 and use C5's consistency, with univalence inhabited in
C5; resizing rests on D5's lemma `LEM l -> Resize l`
(present, `MLTTTarget/ExcludedMiddleResize.v`) and on a model on paper. The
univalence step is priced by the experiment
`docs/experiments/univalence-c5.md` at about nine to ten batches of C5
terms and their typing, with no new rule; its parts follow that
experiment's list, in Cohen, Coquand, Huber and Mörtberg's numbering
(arXiv 1611.02108v1). The translation is planned when the univalence
parts land, since what it needs of them is known only then. Delete
this file in the batch that lands its last part; `git log --
docs/plans/d4-d5-cons.md` lists the batches that took parts from it.

- (u4) `A` on the left: the contractibility of
  `Σ (X : U l), Equiv (El b) (El X)`, D5's form, by the route of the
  decision of 2026-11-20 (`docs/process/decisions.md`): `ua`'s line
  (`CartesianTarget/UaTyping.v`) paired with a line of equivalences
  from the identity to the given one. Split:
  - (u4b) The line of equivalences: under `i`, the function
    `x ↦ glue [(i = 0) ↦ x, (i = 1) ↦ e x] (e x)` into `ua`'s line,
    its proof of `is_equiv` the coercion from `i = 0` of the
    identity's, corrected at `(i = 0) ∨ (i = 1)` by
    `CartesianTarget/UaContrProp.v`'s `is_equiv_ext`; typed, and
    equal to `id_equiv` at `i = 0` and to `e` at `i = 1`.
  - (u4c) The contractibility: centre `(b, id_equiv)`, contraction to
    `y` the line of pairs of `ua b (fst y) (snd y)`'s code and (u4b)'s
    equivalence, its ends by Σ's, Π's and the path's η.
- (u5) From C5's paths to its Swan identity types, in which D5's
  `isContr` and `Equiv` are translated: a path `p` is `idpair ⊥ p`, the
  converse through `idJ`; then the image of D5's `UA l` as a closed C5
  term. Two batches.
- (t) The translation of D4 and D5 into C5, its preservation of typing
  and the transfer of C5's `Consistent` to D4's and D5's contexts
  assuming univalence: planned when (u5) lands. The map's notes then
  say which part is mechanized (univalence, through C5), which rests
  on the lemma and which on the paper model (owner decision of
  2026-11-16, item 2).
